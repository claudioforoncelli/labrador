/*
  zk_common.c -- implementation of the shared toolbox (see zk_common.h).

  A FEW C FACTS USED EVERYWHERE IN THIS LIBRARY
  ---------------------------------------------
  - Types like `statement`, `witness`, `polz`, `polxvec`, `sparsecnst` are
    declared as arrays of ONE struct (e.g. `typedef struct {...} statement[1];`).
    So passing a `statement` to a function passes a pointer to it: the
    function can fill it in. That is why we write `st->r`, not `st.r`.
    (Trap: a `polz` function parameter must be written `const polz *x`,
     and called with `&array[k]`.)
  - `const` in a parameter means "this function only reads it".
  - `size_t` is an unsigned integer used for sizes and indices.
  - `_aligned_alloc(64, bytes)` allocates memory aligned for the AVX-512
    instructions the library uses; it is freed with `free`.
  - The three polynomial formats (see the walkthrough, B2):
      poly    small integers          -> the secret (witness)
      polx    mod q, fast to compute  -> evaluating equations, commitments
      polz    mod q, coefficient form -> what is sent and hashed
    Most lines below are conversions between them.
*/

#include <math.h>
#include <stdio.h>
#include <string.h>
#include "zk_common.h"
#include "comkey.h"
#include "malloc.h"

/* ========================================================================
   4. Extending a statement / witness with one new vector
   ======================================================================== */

size_t zk_statement_extend(statement ost, const statement ist,
                           const zk_ext *e){
  size_t i, pos, ns, nc, nzs, nsig, nint;

  // --- Witness vectors: the old ones, then the new one at index ist->r ---
  statement_init(ost, ist->r + 1, ist->r + 1);   // room for r+1 vectors
  pos = 0;
  for(i=0;i<ist->r;i++){                          // copy the old vectors' data
    ost->n[i] = ist->n[i];                        //   length
    ost->normsq[i] = ist->normsq[i];              //   norm bound
    ost->normsq_req[i] = ist->normsq_req[i];
    ost->normty[i] = ist->normty[i];              //   kind of norm check
    pos += ist->n[i];                             // new vector starts after all old ones
  }
  ost->n[ist->r] = e->len;                        // the new vector
  ost->normsq[ist->r] = e->normsq;
  ost->normsq_req[ist->r] = 0;
  ost->normty[ist->r] = e->normty;

  // --- Full equations F and commitments: room for old + new, copy the old ---
  ns = ist->rqcnst->nsparse;                      // number of old full equations
  nc = ist->rqcnst->ncom;                         // number of old commitments
  rqcnstset_free(ost->rqcnst);                    // statement_init made an empty set
  rqcnstset_init(ost->rqcnst, ns + e->add_rqsparse, nc + e->add_rqcom);
  for(i=0;i<ns;i++){
    sparsecnst_copy(ost->rqcnst->sparse[i], ist->rqcnst->sparse[i]);
  }
  for(i=0;i<nc;i++){
    comcnst_copy(ost->rqcnst->com[i], ist->rqcnst->com[i]);
  }
  // The counts say how many slots are FILLED. The module appends its new
  // equations by writing into the next slot and increasing the count.
  ost->rqcnst->nsparse = ns;
  ost->rqcnst->ncom = nc;
  ost->rqcnst->sparse_nchal = ist->rqcnst->sparse_nchal;
  ost->rqcnst->com_nchal = ist->rqcnst->com_nchal;

  // --- Constant-term equations F': copied, or dropped (zk-agg' consumes them) ---
  // F' has three kinds: normal ones (sparse), and two special kinds the
  // library uses (sigmam1, intc). We copy all of them, or none.
  zqcnstset_free(ost->zqcnst);
  if(e->drop_zq){
    nzs = nsig = nint = 0;
  }
  else{
    nzs = ist->zqcnst->nsparse;
    nsig = ist->zqcnst->nsigmam1;
    nint = ist->zqcnst->nint;
  }
  zqcnstset_init(ost->zqcnst, nzs, nzs + e->add_zqsparse, nsig, nsig, nint);
  for(i=0;i<nzs;i++){
    sparsecnst_copy(ost->zqcnst->sparse[i], ist->zqcnst->sparse[i]);
  }
  for(i=0;i<nsig;i++){
    sigmam1cnst_copy(ost->zqcnst->sigmam1[i], ist->zqcnst->sigmam1[i]);
  }
  for(i=0;i<nint;i++){
    intcnst_copy(ost->zqcnst->intc[i], ist->zqcnst->intc[i]);
  }
  if(!e->drop_zq){
    ost->zqcnst->sparse_nchal = ist->zqcnst->sparse_nchal;
    ost->zqcnst->sigmam1_nchal = ist->zqcnst->sigmam1_nchal;
    ost->zqcnst->int_nchal = ist->zqcnst->int_nchal;
  }

  // --- Transcript: the module continues from the input hash ---
  memcpy(ost->h, ist->h, 16);

  return pos;
}

poly *zk_witness_extend(witness owt, const witness iwt, size_t len){
  size_t i, nn;

  witness_init(owt, iwt->r + 1, iwt->r + 1);      // room for r+1 vector pointers
  nn = 0;
  for(i=0;i<iwt->r;i++){
    owt->n[i] = iwt->n[i];                        // old lengths
    nn += iwt->n[i];                              // total old length
  }
  owt->n[iwt->r] = len;                           // new vector's length

  // ONE block for everything: old vectors, then the new one.
  owt->s[0] = _aligned_alloc(64, (nn + len) * sizeof(poly));
  for(i=1;i<=iwt->r;i++){
    owt->s[i] = &owt->s[i-1][owt->n[i-1]];        // vector i starts where i-1 ends
  }
  polyvec_copy(owt->s[0], iwt->s[0], 1, 1, nn);   // copy all old polynomials at once

  return owt->s[iwt->r];                          // the new (empty) vector
}

/* ========================================================================
   5. Hiding commitment  c = Com(m || r)
   ======================================================================== */

int zk_hcom_params_gen(zk_hcom_params hp, size_t msglen, uint64_t msgnormsq){
  size_t kappa;

  hp->msglen = msglen;
  // Try commitment sizes 1, 2, 3, ... and keep the first one that is secure.
  for(kappa=1;kappa<=32;kappa++){
    // Hiding (Lemma 32): enough ternary padding for this kappa.
    // (+1 so that the inequality is strict.)
    hp->rlen = (size_t) ceil((kappa*LOGQ + 2.0*ZK_LAMBDA/N) / log2(3.0)) + 1;
    hp->wlen = msglen + hp->rlen;
    // Norm of w: the message's bound + N per padding polynomial,
    // since every padding coefficient is -1, 0 or 1.
    hp->normsq = msgnormsq + (uint64_t) N * hp->rlen;
    // Binding: two openings of c differ by a vector of norm <= 2*||w||,
    // and that must still be a hard Module-SIS instance. ||w|| here is the
    // bound a cheating prover is HELD to, not the honest one: w gets an
    // approximate norm check (L2APPROX), and LaBRADOR's JL test only
    // guarantees ||w|| <= JL_L2_SLACK * sqrt(normsq) (about 3.35x). For
    // zk-agg' that is 2 * 3.35 * 213 = 1431 (2^10.5), far below the limit
    // for kappa = 1 (about 2^15.9), so kappa stays 1.
    if(sis_secure(kappa, 2*JL_L2_SLACK*sqrt((double) hp->normsq))){
      hp->kappa = kappa;
      return 0;
    }
  }
  return 1;                                       // no secure size found
}

void zk_hcom_commit(polz *c, poly *w, const zk_hcom_params hp,
                    const uint8_t seed[16], uint64_t nonce){
  polxvec wx, cx;

  // The padding r: random polynomials with coefficients in {-1, 0, 1},
  // written right after the message.
  polyvec_ternary(&w[hp->msglen], 1, hp->rlen, seed, nonce);

  // c = A * (m || r)
  comkey_init(hp->wlen);                          // make sure the key A is long enough
  polxvec_init(wx, hp->wlen, 1);
  polxvec_frompolyvec(wx, w, 1, hp->wlen, 1);     // w as polx (to compute)
  polxvec_init(cx, hp->kappa, 1);
  commit(cx, wx);                                 // library: cx = comkey * wx
  polzvec_frompolxvec(c, cx, 0, 1, hp->kappa);    // c as polz (to send and hash)

  polxvec_free(wx);
  polxvec_free(cx);
}

void zk_hcom_addcheck(statement st, const polz *c, const zk_hcom_params hp,
                      size_t pos){
  comkey_init(hp->wlen);
  // Library helper: builds the equation "Com(witness[pos..pos+wlen-1]) = c"
  // in the next free commitment slot.
  ps_addcheck_commit_in_clear(st->rqcnst->com[st->rqcnst->ncom], c,
                              hp->kappa, pos, hp->wlen);
  st->rqcnst->ncom++;                             // append it
  st->rqcnst->com_nchal += hp->kappa;             // kappa equations -> kappa challenges
}

/* ========================================================================
   6. Binary digits
   ======================================================================== */

void zk_gadget(polxvec phi, size_t t){
  (void) t;                         // t = phi->len; the parameter is only for readability
  // Library helper: phi[i] = 1 * 2^i for i < t-1, and the last one = -1 * 2^(t-1).
  polxvec_powers(phi, 2, 1, -1);    // -> (1, 2, 4, ..., 2^(t-2), -2^(t-1))
}

/* ========================================================================
   7. Test helper
   ======================================================================== */

int zk_check_outputs(const statement ostp, const statement ostv,
                     const witness owt){
  int ok = 1;

  // verify() checks norms and every equation directly with the secret.
  // It is a testing tool, not part of the protocol.
  if(!verify(ostp, owt)){
    fprintf(stderr, "zk_check_outputs: witness fails PROVER's statement\n");
    ok = 0;
  }
  if(!verify(ostv, owt)){
    fprintf(stderr, "zk_check_outputs: witness fails VERIFIER's statement\n");
    ok = 0;
  }
  // Same hash = prover and verifier derived the same challenges.
  if(memcmp(ostp->h, ostv->h, 16)){
    fprintf(stderr, "zk_check_outputs: prover and verifier hashes differ\n");
    ok = 0;
  }
  return ok;
}

/*
  zkagg.c -- implementation of zk-agg' (see zkagg.h for the protocol).

  How to read this file:
    zka_params_gen, zka_proof_init/free   setup
    zka_combine                           step 3   (shared by both sides)
    zka_finish, zka_extend                step 5   (shared by both sides)
    zka_prove                             steps 1, 2, 4 + calls 3 and 5
    zka_reduce                            the check of step 4 + calls 3 and 5
  The prover and the verifier call the SAME zka_combine and zka_finish, so
  they cannot build different statements by mistake.

  Compared with LaBRADOR (labrador.c):
    - zka_combine = ldr_aggregate_zq without the JL projection part
      (the JL projection is zk-norm's job);
    - step 4 = LaBRADOR's "lift" loop in ldr_prove, plus "+ g_k";
    - steps 1, 2 and the commitment equation are new.
*/

#include <stdlib.h>
#include <string.h>
#include "zkagg.h"
#include "malloc.h"
#include "randombytes.h"

/* ========================================================================
   Parameters and proof
   ======================================================================== */

int zka_params_gen(zka_params pp, const statement ist){
  size_t i;

  pp->nn_in = 0;
  for(i=0;i<ist->r;i++){
    pp->nn_in += ist->n[i];        // where the new vector will start
  }
  pp->glen = LIFTS * LOGQ;         // each mask = LOGQ binary digit polynomials
  // The digits are 0 or 1, so ||digits||^2 <= N * glen.
  return zk_hcom_params_gen(pp->hp, pp->glen, (uint64_t) N * pp->glen);
}

void zka_proof_init(zka_proof pi, const zka_params pp){
  pi->c = _aligned_alloc(64, pp->hp->kappa * sizeof(polz));
}

void zka_proof_free(zka_proof pi){
  free(pi->c);
}

/* ========================================================================
   Step 3: combine the constant-term equations (prover AND verifier)
   ======================================================================== */
/*
  For k = 0..LIFTS-1: take fresh challenges psi_k from the hash h and build
      zqagg[k] = sum_j psi_kj * (constant-term equation j)
  If one equation is false, a random combination is very unlikely to look
  true (Schwartz-Zippel), so 4 independent combinations catch any cheater.
  Each zqagg[k] gets room for a 2nd linear piece (the mask digits, step 5).
*/
static void zka_combine(sparsecnst zqagg[LIFTS], const statement ist,
                        const zka_params pp, uint8_t h[16]){
  size_t k, nchalz, nchalx;
  int64_t *chalz;
  polxvec chalx;

  // How many challenges: one number per normal/integer equation, and some
  // polynomial challenges for the special sigma^-1 kind (read from the
  // *_nchal counters of the input statement).
  nchalz = ist->zqcnst->sparse_nchal + ist->zqcnst->int_nchal;
  nchalx = ist->zqcnst->sigmam1_nchal;
  chalz = _aligned_alloc(64, (nchalz + 1) * sizeof(int64_t));
  if(nchalx > 0) polxvec_init(chalx, nchalx, 1);

  for(k=0;k<LIFTS;k++){
    // The challenges psi_k, taken OUT of the transcript (this changes h,
    // so combination k+1 gets different numbers).
    sample_chalz(chalz, nchalz, h);
    if(nchalx > 0) sample_chalx_uniform(chalx, h);

    // Start from an empty equation "0 = 0" ...
    sparsecnst_init(zqagg[k], 1);
    // ... with room for all quadratic terms <s_i, s_j> ...
    quadfunc_init(zqagg[k]->quad, 0, (ist->r * ist->r + ist->r)/2);
    // ... and one linear piece covering the whole input witness
    // (room for 2 pieces: the 2nd one, the mask digits, is added in step 5).
    linfunc_init(zqagg[k]->lin, 1, 1, 2);
    zqagg[k]->lin->off[0] = 0;                                 // starts at position 0
    polxvec_init(zqagg[k]->lin->phi[0], pp->nn_in, 1);         // covers nn_in polys
    polxvec_setzero(zqagg[k]->lin->phi[0], 0, 1, pp->nn_in);   // all zero for now

    // Library: add psi_kj * (equation j) for every constant-term equation j.
    zqcnstset_aggregate_add(zqagg[k], ist->zqcnst, chalz, chalx);

    // Tidy up: reduce the numbers, and shrink the quadratic part to its
    // real size (same two lines as in ldr_aggregate_zq).
    sparsecnst_refresh(zqagg[k]);
    zqagg[k]->quad->coeffs = realloc(zqagg[k]->quad->coeffs,
                                     zqagg[k]->quad->len * sizeof(polx));
  }

  free(chalz);
  if(nchalx > 0) polxvec_free(chalx);
}

/* ========================================================================
   Step 5: turn the combinations into full equations (prover AND verifier)
   ======================================================================== */
/*
  Combination k (from step 3):  left_k(s) = right_k        only ct must hold
  New full equation k:          left_k(s) + <gadget, digits of g_k>
                                          = right_k + b_k  all coefficients
  Check: left_k(s) - right_k = lift_k, and b_k = lift_k + g_k, so both sides
  differ by g_k - g_k = 0. Then move the 4 equations into ost and add the
  commitment equation. Takes ownership of zqagg (no copy, no free needed).
*/
static void zka_finish(statement ost, const zka_proof pi, const zka_params pp,
                       sparsecnst zqagg[LIFTS], size_t pos){
  size_t k;
  polxvec bx, bx_k;

  polxvec_init(bx, LIFTS, 1);
  polzvec_topolxvec(bx, pi->b, 0, 1, LIFTS);     // the received b's, as polx

  for(k=0;k<LIFTS;k++){
    // right side += b_k
    polxvec_init_subvec2(bx_k, bx, k, 1, 1);     // a view on b_k (no copy)
    polxvec_add(zqagg[k]->b, zqagg[k]->b, bx_k);
    polxvec_refresh(zqagg[k]->b);

    // left side += <gadget, digits of g_k>   (the 2nd linear piece)
    zqagg[k]->lin->nparts = 2;
    zqagg[k]->lin->off[1] = pos + k * LOGQ;      // where g_k's digits start
    polxvec_init(zqagg[k]->lin->phi[1], LOGQ, 1);
    zk_gadget(zqagg[k]->lin->phi[1], LOGQ);      // weights (1, 2, ..., -2^(LOGQ-1))

    // Append it to the full equations of ost. "*a = *b" copies the struct,
    // i.e. moves the pointers it holds: ost now owns this equation.
    *ost->rqcnst->sparse[ost->rqcnst->nsparse] = *zqagg[k];
    ost->rqcnst->nsparse++;
    ost->rqcnst->sparse_nchal += 1;              // don't forget the counter
  }
  polxvec_free(bx);

  // The commitment equation: Com(w) = c.
  zk_hcom_addcheck(ost, pi->c, pp->hp, pos);
}

/* Builds the output statement before step 5: the input statement plus the
   new vector w, with room for the new equations, and WITHOUT F'.
   Returns the position of w in the witness. */
static size_t zka_extend(statement ost, const statement ist,
                         const zka_params pp){
  zk_ext e;
  e.len = pp->hp->wlen;               // w = (digits of g_1..g_4 || r)
  e.normsq = pp->hp->normsq;
  e.normty = L2APPROX;
  e.add_rqsparse = LIFTS;             // the 4 new full equations
  e.add_rqcom = 1;                    // the commitment equation
  e.add_zqsparse = 0;                 // no new constant-term equations
  e.drop_zq = 1;                      // F' is consumed by this step
  return zk_statement_extend(ost, ist, &e);
}

/* ========================================================================
   Prover
   ======================================================================== */

void zka_prove(zka_proof pi, statement ost, witness owt,
               const statement ist, const witness iwt, const zka_params pp){
  size_t i, k, off, pos;
  uint64_t nsq;
  uint8_t seed[16];
  polz g[LIFTS];
  poly *w;
  polxvec sxl, sxq[ist->r], liftx, gx;
  sparsecnst zqagg[LIFTS];

  randombytes(seed, 16);              // fresh randomness for this proof

  // ---- Step 1: the masks g_k ----
  // Constant term 0, the other 255 coefficients uniformly random mod q.
  polzvec_uniform(g, LIFTS, seed, 0);
  for(k=0;k<LIFTS;k++){
    for(i=0;i<L;i++){
      g[k]->limbs[i]->c[0] = 0;          // coefficient 0 = 0 (a polz stores each
                                         // coefficient in L pieces: zero them all)
    }
    polz_reduce(g[k]);
    polz_center(g[k]);                   // values in (-q/2, q/2]: bindec needs this
  }

  // ---- Step 2: new witness vector w = (digits of g_1..g_4 || r), c = Com(w) ----
  w = zk_witness_extend(owt, iwt, pp->hp->wlen);
  for(k=0;k<LIFTS;k++){
    polzvec_bindec(&w[k*LOGQ], &g[k], 1, 1, LOGQ);   // g_k -> LOGQ digit polys
  }
  zk_hcom_commit(pi->c, w, pp->hp, seed, 1);         // fills r, computes c

  pos = zka_extend(ost, ist, pp);                    // new statement (ost->h = ist->h)
  update_hash_polz(ost->h, pi->c, pp->hp->kappa);    // message 1: c goes INTO h

  // ---- Step 3: challenges + combinations (same function as the verifier) ----
  zka_combine(zqagg, ist, pp, ost->h);

  // ---- Step 4: b_k = lift_k + g_k ----
  // First the input secret in polx format, to evaluate equations on it:
  // sxl = the whole block, sxq[i] = a view on vector i.
  nsq = 0;
  for(i=0;i<ist->r;i++) nsq += ist->normsq[i];
  polxvec_init(sxl, pp->nn_in, 1);
  polxvec_frompolyvec(sxl, iwt->s[0], 1, pp->nn_in,
                      nsq / ((double) pp->nn_in * N) + 1);   // size estimate
  off = 0;
  for(i=0;i<ist->r;i++){
    polxvec_init_subvec2(sxq[i], sxl, off, 1, ist->n[i]);
    off += ist->n[i];
  }
  polxvec_init(liftx, 1, 1);
  polxvec_init(gx, 1, 1);
  for(k=0;k<LIFTS;k++){
    sparsecnst_eval(liftx, zqagg[k], sxq, sxl);      // lift_k = left - right
                                                     // (ct = 0 if the input is honest)
    polzvec_topolxvec(gx, &g[k], 0, 1, 1);
    polxvec_add(liftx, liftx, gx);                   // + g_k   <- the only change
    polxvec_refresh(liftx);                          //            from LaBRADOR
    polzvec_frompolxvec(&pi->b[k], liftx, 0, 1, 1);  // = b_k, stored in the proof
  }
  update_hash_polz(ost->h, pi->b, LIFTS);            // message 2: b goes INTO h

  // ---- Step 5: new full equations + commitment equation ----
  zka_finish(ost, pi, pp, zqagg, pos);

  polxvec_free(sxl);
  polxvec_free(liftx);
  polxvec_free(gx);
}

/* ========================================================================
   Verifier
   ======================================================================== */

int zka_reduce(statement ost, const statement ist, const zka_proof pi,
               const zka_params pp){
  size_t k, pos;
  int ok;
  polxvec bx;
  sparsecnst zqagg[LIFTS];

  // Same start as the prover: new statement, then hash c.
  pos = zka_extend(ost, ist, pp);
  update_hash_polz(ost->h, pi->c, pp->hp->kappa);   // message 1: c

  // ---- Step 3: same h as the prover => same challenges, same combinations ----
  zka_combine(zqagg, ist, pp, ost->h);

  // ---- Step 4, the check: the constant term of every b_k must be 0 ----
  // (The paper writes ct(b_k) = sum_j psi_kj ct(b'_j); the library already
  //  folded the constants b'_j into the equations, so here it is "= 0".)
  polxvec_init(bx, LIFTS, 1);
  polzvec_topolxvec(bx, pi->b, 0, 1, LIFTS);
  ok = 1;
  for(k=0;k<LIFTS;k++){
    ok &= polxvec_iszero_constcoeff(bx, k);
  }
  polxvec_free(bx);
  if(!ok){                                     // reject: free what we built
    for(k=0;k<LIFTS;k++) sparsecnst_free(zqagg[k]);
    statement_free(ost);
    return 1;
  }
  update_hash_polz(ost->h, pi->b, LIFTS);      // message 2: b

  // ---- Step 5: build the same new statement as the prover ----
  zka_finish(ost, pi, pp, zqagg, pos);
  return 0;
}

/*
  =============================================================================
  zkagg.c -- implementation of zk-agg' (see zkagg.h for the overview)
  =============================================================================

  How to read this file:
    zka_params_gen, zka_proof_init/free   setup
    zka_combine                           step 3   (shared by both sides)
    zka_finish, zka_extend                step 5   (shared by both sides)
    zka_prove                             steps 1, 2, 4 + calls 3 and 5
    zka_reduce                            the check of step 4 + calls 3 and 5
  The prover and the verifier call the SAME zka_combine and zka_finish, so
  they cannot build different statements by mistake. The markers
  [box line N] in the code point to the paper's box below.

  Compared with LaBRADOR (labrador.c):
    - zka_combine = ldr_aggregate_zq without the JL projection part
      (the JL projection is zk-norm's job);
    - step 4 = LaBRADOR's "lift" loop in ldr_prove, plus "+ g_k";
    - steps 1, 2 and the commitment equation are new.

  -----------------------------------------------------------------------------
  1. THE PAPER'S BOX (Faonio-Tong, ePrint 2026/1822, Appendix B.2, p. 54)
  -----------------------------------------------------------------------------

    RoK Pi_zk-agg' from R-hat to R-hat
        Prover w = (s, t)                       Verifier x = (c, F, F')
    1:  for all k in [lambda']:
          g_k <-$ R_q with ct(g_k) = 0
    2:  c_g, t_g <- DCom*(ck, (g_k)_k)    --- c_g --->
    3:  for all k:                        <-- psi_k --  for all k: psi_k <-$ Z_q^K'
          b_k <- g_k + sum_j psi_kj q'_j(s)
    4:                                    --- b_k --->  Check ct(b_k) = sum_j psi_kj ct(b'_j)
    5:                                                  for all k: f''_k(X) :=
                                                         sum_j psi_kj q'_j(X) + <delta_k, g> - b_k
    6:  return s, (g_k)_k, t_g, t                      return (c, F u (f''_k)_k, empty)

  The header:
    "from R-hat to R-hat": one step of the chain; input and output are the
        same kind of thing (a statement + a secret), so steps can be chained.
    w = (s, t): the prover's secret. s = the secret vectors (iwt->s here);
        t = opening material of earlier commitments (ignore it for now).
    x = (c, F, F'): the public statement (ist here): commitments c,
        full equations F (ist->rqcnst), constant-term equations F' (ist->zqcnst).
    "--->" / "<---": messages. Here there is no conversation: "--->" means
        "put into the proof and into the hash h", "<---" means "take from h".

  The symbols:
    paper          plain meaning                              in this file
    lambda'        number of combinations                     LIFTS (= 4)
    g_k            mask number k (constant term 0)            g[k]
    c_g            the sealed envelope (commitment)           pi->c
    psi_k          the random numbers of combination k:       chalz in zka_combine
                   one number per constant-term equation
    q'_j(s)        LEFT SIDE of constant-term equation j,     (inside ist->zqcnst)
                   computed on the secret: a polynomial
    b'_j           the public constant of equation j          (inside ist->zqcnst)
    b_k            what is sent: mask + combination           pi->b[k]
    <delta_k, g>   "take mask number k" inside an equation    gadget piece pointing
                                                              at g_k's digits
    F, F'          full / constant-term equations             rqcnst / zqcnst

  Line by line:
    1  Pick one mask per combination. ct = 0 so the verifier's check still
       works; the other coefficients are random so they hide.
       -> zka_prove, Step 1.
    2  Seal the masks before any challenge exists, so they cannot be chosen
       to cancel the challenges. The commitment hides them.
       -> zka_prove, Step 2 (zk_witness_extend, zk_hcom_commit, hash c).
       Difference: the paper uses DCom*; we use the simpler hiding
       commitment of Lemma 32 (our random part r plays the role of t_g).
       To confirm with the professor.
    3  psi_k: random numbers to mix the equations, 4 independent lists.
       b_k = mask + (mix of the left sides computed on the secret).
       The mix alone (the "lift") depends on the secret; the mask hides it.
       -> zka_combine (the mix) + zka_prove, Step 4 (evaluate it, add g_k).
    4  The test: the constant term of b_k must be the same mix of the
       public constants. True if the secret satisfies the equations; the
       mask does not change it since ct(g_k) = 0. A cheater passes only by
       luck. -> zka_reduce.
       Why "= 0" in the code: the library stores each equation as
       "left side = right side" and sparsecnst_eval computes
       "left side - right side". So what the code sends is already
       "mix of q'_j(s) minus mix of the constants", and the expected
       constant term becomes 0. Same test, a public number moved across.
    5  Turn each mix into a FULL equation (all coefficients) that contains
       the mask: mix(s) + g_k - b_k = 0. The mask is now part of the secret.
       delta_k = "select mask k": in code, a linear piece pointing at where
       g_k's digits are (pos + k*LOGQ), with the gadget weights 1, 2, 4, ...
       -> zka_finish.
    6  Left: new secret = old s + the masks (+ opening material)
            -> zk_witness_extend (w = digits of g || r).
       Right: new statement = F + the 4 new equations, F' empty (the "empty"
            set), plus the commitment c_g
            -> zka_extend (drop_zq = 1) + zka_finish (+ zk_hcom_addcheck).

  -----------------------------------------------------------------------------
  2. WHERE THE CONSTANT-TERM EQUATIONS F' COME FROM
  -----------------------------------------------------------------------------
  A constant-term equation is a fact about ORDINARY NUMBERS written with
  polynomials. Example: with s = s0 + s1 X + s2 X^2 + s3 X^3 and X^4 = -1,
      ct((2 + X) * s) = 2*s0 - s3
  so "ct((2 + X) * s) = 3" really says "2*s0 - s3 = 3". (Paper, Lemma 2:
  any dot product of integer vectors is the constant term of a polynomial
  product.) In a real run, F' comes from:
    - the problem being proven (facts about integers);
    - zk-norm, the step just before: its projection checks z = Pi*s + y
      (paper, Eq. 5) are dot products, so they are constant-term equations.
      zk-agg' mostly aggregates these;
    - in our tests: random equations made by ps_statement_set.

  -----------------------------------------------------------------------------
  3. A TOY EXAMPLE OF THE WHOLE BOX
  -----------------------------------------------------------------------------
  Toy sizes: polynomials with 4 coefficients, numbers mod 17, X^4 = -1,
  2 combinations instead of 4. [a,b,c,d] = a + bX + cX^2 + dX^3.

  Secret: s = 1 + X - X^3.
  F' (two constant-term equations):
    j=1: ct((2+X)*s) = 3      q'_1(s) = [3, 3, 1, 15]    ct = 3  ok
    j=2: ct((1-X^2)*s) = 1    q'_2(s) = [1, 0, 16, 15]   ct = 1  ok

  Line 1  masks:       g_1 = [0, 7, 11, 4]   g_2 = [0, 2, 9, 13]
  Line 2  send c_g = Com(g_1, g_2)
  Line 3  psi_1 = (5, 3), psi_2 = (2, 6)
          mix_1 = 5*q'_1 + 3*q'_2 = [1, 15, 2, 1]     (the lift: secret-dependent)
          mix_2 = 2*q'_1 + 6*q'_2 = [12, 6, 13, 1]
          b_1 = g_1 + mix_1 = [1, 5, 13, 5]
          b_2 = g_2 + mix_2 = [12, 8, 5, 14]
  Line 4  expected ct: 5*3 + 3*1 = 18 = 1 (mod 17),  ct(b_1) = 1   ok
                       2*3 + 6*1 = 12,               ct(b_2) = 12  ok
          The verifier sees 5, 13, 5 instead of 15, 2, 1: nothing leaks.
          (In the code the right side is subtracted first: b_1 = [0, 5, 13, 5],
           and the check is ct = 0.)
  Line 5  mix_1 + g_1 - b_1 = [0, 17, 0, 0] = 0 (mod 17)   full equation holds
          mix_2 + g_2 - b_2 = [0, 0, 17, 0] = 0 (mod 17)   full equation holds
  Line 6  new secret: s, g_1, g_2;  new statement: F + 2 new equations
          + Com(g_1, g_2) = c_g, no constant-term equations left.
  A cheater whose secret gives ct(q'_2(s)) = 2 instead of 1 gets
  ct(mix_1) = 5*3 + 3*2 = 21 = 4, not 1: rejected at line 4.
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
   [box line 3]: psi_k <-$ Z_q^K' and the mix  sum_j psi_kj q'_j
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
    // so combination k+1 gets different numbers).            [box line 3, right]
    // chalz[j] = psi_kj: one random number per constant-term equation j.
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
    // Now zqagg[k] is "sum_j psi_kj q'_j(X) = sum_j psi_kj (constants)". [box line 3]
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
   [box line 5]: f''_k(X) := sum_j psi_kj q'_j(X) + <delta_k, g> - b_k
   [box line 6, right]: return (c, F u (f''_k)_k, empty)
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
    // right side += b_k                                  [box line 5: "- b_k"]
    polxvec_init_subvec2(bx_k, bx, k, 1, 1);     // a view on b_k (no copy)
    polxvec_add(zqagg[k]->b, zqagg[k]->b, bx_k);
    polxvec_refresh(zqagg[k]->b);

    // left side += <gadget, digits of g_k>   (the 2nd linear piece)
    //                                                    [box line 5: "+ <delta_k, g>"]
    zqagg[k]->lin->nparts = 2;
    zqagg[k]->lin->off[1] = pos + k * LOGQ;      // where g_k's digits start
    polxvec_init(zqagg[k]->lin->phi[1], LOGQ, 1);
    zk_gadget(zqagg[k]->lin->phi[1], LOGQ);      // weights (1, 2, ..., -2^(LOGQ-1))

    // Append it to the full equations of ost.            [box line 6: "F u (f''_k)"] "*a = *b" copies the struct,
    // i.e. moves the pointers it holds: ost now owns this equation.
    *ost->rqcnst->sparse[ost->rqcnst->nsparse] = *zqagg[k];
    ost->rqcnst->nsparse++;
    ost->rqcnst->sparse_nchal += 1;              // don't forget the counter
  }
  polxvec_free(bx);

  // The commitment equation: Com(w) = c.        [box line 6: c_g is in the output]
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
  e.drop_zq = 1;                      // F' is consumed by this step  [box line 6: "empty"]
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

  // ---- Step 1: the masks g_k ----                                  [box line 1]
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
  //                                                       [box line 2, and line 6 left]
  w = zk_witness_extend(owt, iwt, pp->hp->wlen);
  for(k=0;k<LIFTS;k++){
    polzvec_bindec(&w[k*LOGQ], &g[k], 1, 1, LOGQ);   // g_k -> LOGQ digit polys
  }
  zk_hcom_commit(pi->c, w, pp->hp, seed, 1);         // fills r, computes c

  pos = zka_extend(ost, ist, pp);                    // new statement (ost->h = ist->h)
  update_hash_polz(ost->h, pi->c, pp->hp->kappa);    // message 1: c goes INTO h

  // ---- Step 3: challenges + combinations (same function as the verifier) ----
  //                                                                [box line 3, right]
  zka_combine(zqagg, ist, pp, ost->h);

  // ---- Step 4: b_k = lift_k + g_k ----                         [box line 3, left]
  // Paper: b_k = g_k + sum_j psi_kj q'_j(s). Here the right sides are subtracted
  // too (sparsecnst_eval = left - right), see section 1, line 4 above.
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
                                                     // [box line 4: "--- b_k --->"]

  // ---- Step 5: new full equations + commitment equation ----   [box lines 5, 6]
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
  //                                       [box line 4: "Check ct(b_k) = ..."]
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

  // ---- Step 5: build the same new statement as the prover ----  [box lines 5, 6]
  zka_finish(ost, pi, pp, zqagg, pos);
  return 0;
}
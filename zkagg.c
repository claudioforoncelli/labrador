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
  1. THE PAPER'S BOX (Appendix B.2, p. 54)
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

  Line by line:
    1  Pick one mask per combination. ct = 0 so the verifier's check still
       works; the other coefficients are random so they hide.
       -> zka_prove, Step 1.

    2  Seal the masks before any challenge exists, so they cannot be chosen
       to cancel the challenges. The commitment hides them.
       -> zka_prove, Step 2 (zk_witness_extend, zk_hcom_commit, hash c).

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
  2. A TOY EXAMPLE OF THE WHOLE BOX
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

/*
  -----------------------------------------------------------------------------
  5. HOW THIS FILE IS ORGANISED
  -----------------------------------------------------------------------------
    zka_params_gen, zka_proof_init/free   setup
    zka_combine                           line 3: psi's and the mix  (both sides)
    zka_finish, zka_extend                lines 5, 6                 (both sides)
    zka_prove                             lines 1, 2, 3 left + calls the above
    zka_reduce                            line 4, the check + calls the above
  The prover and the verifier call the SAME zka_combine and zka_finish, so
  they cannot build different statements by mistake.
  Compared with LaBRADOR (labrador.c): zka_combine = ldr_aggregate_zq without
  the JL projection part (zk-norm's job); line 3 left = LaBRADOR's "lift"
  loop in ldr_prove plus "+ g_k"; lines 1, 2 and the commitment equation
  are new.
*/

#include <stdlib.h>
#include <string.h>
#include "zkagg.h"
#include "malloc.h"
#include "randombytes.h"

/* ========================================================================
   Setup: parameters and proof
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
   Line 3: the random numbers psi and the mix (prover AND verifier)
   ======================================================================== */
/*
  For each combination k: take the random numbers psi_k from the hash and
  build the mix
      zqagg[k] = psi_k1*(eq. 1) + psi_k2*(eq. 2) + ...      [box line 3]
  i.e. "sum_j psi_kj q'_j(X) = sum_j psi_kj (right side j)", where only the
  constant term must hold. (Toy: mix_1 with psi_1 = (5, 3).)
  Each zqagg[k] gets room for a 2nd linear piece: the mask, added at line 5.

  Soundness of the mix. If F' is false with errors e_j, then
  ct(lift_k) = sum_j psi_kj e_j. The mask g_k was committed before the psi's
  existed, so a cheater needs this sum to hit the fixed value -ct(g_k).
  sample_chalz gives psi's of 32 bits, not uniform mod q. q is prime, so
  psi -> psi * e_j mod q is one-to-one, and the chance is at most
  2^-32 per mix (LOGQ = 36, 38; for LOGQ = 32, q < 2^32 and some residues get
  two psi's, so 2^-31). LIFTS = 4 independent mixes: 2^-128 (2^-124).
  LIFTS is LaBRADOR's own macro, ceil(128 / LOGQ) (data.h), so it counts as
  if psi were uniform mod q; it equals 4 = 128 / 32 for every modulus the
  library ships (LOGQ = 32, 36, 38), so the bound above holds. The assert
  below stops the build if another modulus breaks it.
*/
_Static_assert(LIFTS * 32 >= 128, "zk-agg': LIFTS mixes of 32-bit psi's must give 2^-128");
static void zka_combine(sparsecnst zqagg[LIFTS], const statement ist,
                        const zka_params pp, uint8_t h[16]){
  size_t k, nchalz, nchalx;
  int64_t *chalz;
  polxvec chalx;

  // How many random numbers per combination: one per equation (K' in the
  // paper), read from the *_nchal counters. The library has a special kind
  // of equation (sigma^-1) that takes polynomial random numbers instead.
  nchalz = ist->zqcnst->sparse_nchal + ist->zqcnst->int_nchal;
  nchalx = ist->zqcnst->sigmam1_nchal;
  // Room for nchalz numbers, rounded UP to a multiple of 8 (= 64 bytes):
  // aligned_alloc wants the size to be a multiple of the alignment (strict C11,
  // macOS, AddressSanitizer), as in ldr_aggregate_zq. Always >= nchalz + 1,
  // so never 0 bytes.
  chalz = _aligned_alloc(64, (nchalz + 8 - nchalz % 8) * sizeof(int64_t));
  if(nchalx > 0) polxvec_init(chalx, nchalx, 1);

  for(k=0;k<LIFTS;k++){
    // psi_k: the random numbers of combination k, taken from the hash h
    // ("<-- psi_k --"). Taking them changes h, so the next combination gets
    // different numbers.                                    [box line 3, right]
    // chalz[j] = psi_kj, one number per equation j.
    sample_chalz(chalz, nchalz, h);
    if(nchalx > 0) sample_chalx_uniform(chalx, h);

    // Start from an empty equation "0 = 0" ...
    sparsecnst_init(zqagg[k], 1);
    // ... with room for all quadratic terms <s_i, s_j> ...
    quadfunc_init(zqagg[k]->quad, 0, (ist->r * ist->r + ist->r)/2);
    // ... and one linear piece covering the whole input secret
    // (room for 2 pieces: the 2nd one, the mask, is added at line 5).
    linfunc_init(zqagg[k]->lin, 1, 1, 2);
    zqagg[k]->lin->off[0] = 0;                                 // starts at position 0
    polxvec_init(zqagg[k]->lin->phi[0], pp->nn_in, 1);         // covers nn_in polys
    polxvec_setzero(zqagg[k]->lin->phi[0], 0, 1, pp->nn_in);   // all zero for now

    // The mix: add psi_kj * (equation j) for every constant-term equation j.
    // Both sides (recipes q'_j and right sides) are mixed.  [box line 3]
    zqcnstset_aggregate_add(zqagg[k], ist->zqcnst, chalz, chalx);

    // Tidy up: reduce the numbers, and shrink the quadratic part to its
    // real size (same two lines as in LaBRADOR's ldr_aggregate_zq).
    sparsecnst_refresh(zqagg[k]);
    zqagg[k]->quad->coeffs = realloc(zqagg[k]->quad->coeffs,
                                     zqagg[k]->quad->len * sizeof(polx));
  }

  free(chalz);
  if(nchalx > 0) polxvec_free(chalx);
}

/* ========================================================================
   Lines 5 and 6: write the new equations (prover AND verifier)
   ======================================================================== */
/*
  The mix k (from line 3):   mix_k(X) = right_k             only ct must hold
  New full equation f''_k:   mix_k(X) + <delta_k, g> = right_k + b_k
                                                            ALL coefficients
  i.e. "result + mask = what was sent".                     [box line 5]
  Honest prover: mix_k(s) - right_k + g_k = b_k exactly (toy: [0,17,0,0] = 0).
  Then the 4 equations go into the new statement, with the commitment
  equation Com(w) = c_g.                                    [box line 6, right]
  Takes ownership of zqagg (no copy, no free needed).
*/
static void zka_finish(statement ost, const zka_proof pi, const zka_params pp,
                       sparsecnst zqagg[LIFTS], size_t pos){
  size_t k;
  polxvec bx, bx_k;

  polxvec_init(bx, LIFTS, 1);
  polzvec_topolxvec(bx, pi->b, 0, 1, LIFTS);     // the received b's, as polx

  for(k=0;k<LIFTS;k++){
    // right side += b_k                                     [box line 5: "- b_k"]
    polxvec_init_subvec2(bx_k, bx, k, 1, 1);     // a view on b_k (no copy)
    polxvec_add(zqagg[k]->b, zqagg[k]->b, bx_k);
    polxvec_refresh(zqagg[k]->b);

    // left side += mask number k                            [box line 5: "+ <delta_k, g>"]
    // delta_k = "select mask k": a 2nd linear piece pointing at where g_k's
    // digits are stored, with weights (1, 2, 4, ...) that rebuild g_k.
    zqagg[k]->lin->nparts = 2;
    zqagg[k]->lin->off[1] = pos + k * LOGQ;      // where g_k's digits start
    polxvec_init(zqagg[k]->lin->phi[1], LOGQ, 1);
    zk_gadget(zqagg[k]->lin->phi[1], LOGQ);      // weights (1, 2, ..., -2^(LOGQ-1))

    // Append it to the full equations of the new statement.
    //                                                       [box line 6: "F u (f''_k)"]
    // "*a = *b" copies the struct, i.e. moves the pointers it holds: the new
    // statement now owns this equation.
    *ost->rqcnst->sparse[ost->rqcnst->nsparse] = *zqagg[k];
    ost->rqcnst->nsparse++;
    ost->rqcnst->sparse_nchal += 1;              // don't forget the counter
  }
  polxvec_free(bx);

  // The commitment equation Com(w) = c_g: it ties the new secret to the
  // sealed masks, so the prover cannot swap them later.   [box line 6: c_g]
  zk_hcom_addcheck(ost, pi->c, pp->hp, pos);
}

/* The new statement before line 5: the input statement plus the new secret
   vector w, room for the new equations, and NO constant-term equations.
   Returns the position of w in the secret.              [box line 6, right] */
static size_t zka_extend(statement ost, const statement ist,
                         const zka_params pp){
  zk_ext e;
  e.len = pp->hp->wlen;               // w = (digits of g_1..g_4 || r)
  e.normsq = pp->hp->normsq;
  e.normty = L2APPROX;
  e.add_rqsparse = LIFTS;             // the 4 new full equations f''_k
  e.add_rqcom = 1;                    // the commitment equation
  e.add_zqsparse = 0;                 // no new constant-term equations
  e.drop_zq = 1;                      // F' is consumed: [box line 6: "empty"]
  return zk_statement_extend(ost, ist, &e);
}

/* ========================================================================
   Prover: lines 1, 2, 3 (+ calls lines 3, 5, 6)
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

  // ---- Step 1. Pick masks ----                                     [box line 1]
  // g_k: constant term 0 (so the check still works), the other 255
  // coefficients random mod q (so they hide).  Toy: g_1 = [0, 7, 11, 4].
  // One call per mask, with nonces 0..LIFTS-1. Don't ask for all 4 at once:
  // polzvec_uniform(g, 4, ...) parses its random bytes in place, and from the
  // 2nd polynomial of each chunk of 4 on, its own output overwrites bytes it
  // hasn't read yet, so ~200 of the masks' coefficients come out biased
  // (test_zkagg: "mask coefficients uniform mod q"). With len = 1 it uses a
  // separate buffer, which is fine.
  for(k=0;k<LIFTS;k++)
    polzvec_uniform(&g[k], 1, seed, k);
  for(k=0;k<LIFTS;k++){
    for(i=0;i<L;i++){
      g[k]->limbs[i]->c[0] = 0;          // coefficient 0 = 0 (a polz stores each
                                         // coefficient in L pieces: zero them all)
    }
    polz_reduce(g[k]);
    polz_center(g[k]);                   // values in (-q/2, q/2]: bindec needs this
  }

  // ---- Step 2. Seal them ----                           [box line 2, line 6 left]
  // New secret vector w = (digits of g_1..g_4 || random r); c_g = Com(w).
  w = zk_witness_extend(owt, iwt, pp->hp->wlen);     // new secret = old s + w
  for(k=0;k<LIFTS;k++){
    polzvec_bindec(&w[k*LOGQ], &g[k], 1, 1, LOGQ);   // g_k -> LOGQ digit polys
  }
  zk_hcom_commit(pi->c, w, pp->hp, seed, LIFTS);     // fills r, computes c_g. Nonce
                                                     // LIFTS: 0..LIFTS-1 were the masks,
                                                     // and the same nonce would mean the
                                                     // same random bytes

  pos = zka_extend(ost, ist, pp);                    // new statement (ost->h = ist->h)
  update_hash_polz(ost->h, pi->c, pp->hp->kappa);    // "--- c_g --->": c_g into the hash,
                                                     // BEFORE the psi's exist

  // ---- Step 3. Random numbers and the mix ----                [box line 3, right]
  // Same function as the verifier, so both get the same psi's and mixes.
  zka_combine(zqagg, ist, pp, ost->h);

  // ---- Step 4. Masked results: b_k = g_k + mix_k(s) ----        [box line 3, left]
  // First the input secret in polx format, to evaluate the mixes on it:
  // sxl = the whole secret, sxq[i] = a view on vector i.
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
    // The lift: mix_k computed on the secret, minus the mixed right sides
    // (sparsecnst_eval = left side - right side). Its constant term is 0 if
    // the secret satisfies the equations; its other coefficients depend on
    // the secret.  Toy: [1, 15, 2, 1] - 1 = [0, 15, 2, 1].
    sparsecnst_eval(liftx, zqagg[k], sxq, sxl);
    polzvec_topolxvec(gx, &g[k], 0, 1, 1);
    polxvec_add(liftx, liftx, gx);                   // + g_k   <- the key line: the
    polxvec_refresh(liftx);                          //   only change from LaBRADOR
    polzvec_frompolxvec(&pi->b[k], liftx, 0, 1, 1);  // = b_k, stored in the proof
                                                     // Toy: [0, 5, 13, 5]
  }
  update_hash_polz(ost->h, pi->b, LIFTS);            // "--- b_k --->"  [box line 4]

  // ---- Step 5. Write the new equations ----                    [box lines 5, 6]
  zka_finish(ost, pi, pp, zqagg, pos);

  polxvec_free(sxl);
  polxvec_free(liftx);
  polxvec_free(gx);
}

/* ========================================================================
   Verifier: line 4, the check (+ calls lines 3, 5, 6)
   ======================================================================== */
/*
  The verifier knows the equations (recipes and right sides) but not the
  secret. It redoes the hashing and the mixes from the proof alone, checks
  the ONE number it can predict (the constant term of each b_k), and writes
  the same new equations as the prover. The rest of line 3 is checked later,
  through the new equations f''_k.
*/
int zka_reduce(statement ost, const statement ist, const zka_proof pi,
               const zka_params pp){
  size_t k, pos;
  int ok;
  polxvec bx;
  sparsecnst zqagg[LIFTS];

  // Same start as the prover: new statement, then c_g into the hash.
  pos = zka_extend(ost, ist, pp);
  update_hash_polz(ost->h, pi->c, pp->hp->kappa);   // "--- c_g --->"

  // Line 3: same h as the prover => same psi's, same mixes.
  zka_combine(zqagg, ist, pp, ost->h);

  // ---- Line 4, the check: is the constant term of every b_k right? ----
  //                                          [box line 4: "Check ct(b_k) = ..."]
  // Paper: ct(b_k) = sum_j psi_kj ct(b'_j) (toy: 5*3 + 3*1 = 1). In the code
  // the right sides were already subtracted, so the check is ct(b_k) = 0.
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
  update_hash_polz(ost->h, pi->b, LIFTS);      // "--- b_k --->"

  // Lines 5 and 6: write the same new equations as the prover.
  zka_finish(ost, pi, pp, zqagg, pos);
  return 0;
}
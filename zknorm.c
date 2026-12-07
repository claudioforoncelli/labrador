/*
  =============================================================================
  zknorm.c -- implementation of zk-norm (see zknorm.h for the overview)
  =============================================================================

  How to read this file:
    zkn_params_gen, zkn_proof_init/free   setup (sigma, M, sizes)
    zkn_projection_eq                     one equation of Eq. (5)
    zkn_finish                            step 5   (shared by both sides)
    zkn_prove                             steps 1-4, with the restart loop
    zkn_reduce                            the norm check + calls step 5
  The prover and the verifier call the SAME zkn_finish, so they cannot
  build different statements by mistake. The markers [box line N] point
  to the paper's box below.

  Compared with LaBRADOR (labrador.c): LaBRADOR sends p = Pi*s in the clear
  (this leaks s) and checks ||p||. zk-norm sends z = Pi*s + y instead, and
  checks ||z||. Same jl_sample_mat / jl_project; the mask, the rejection
  sampling and the commitment are new.

  -----------------------------------------------------------------------------
  1. THE PAPER'S BOX (Fig. 8 and Eq. (5))
  -----------------------------------------------------------------------------

    Approximate Norm-Check ZK-RoK Pi_zk-norm from R-hat to R-hat_relaxed
        Prover w = (s, t)                       Verifier x = (c, F, F', beta)
    1:  y1 <- D_sigma1^(2 lambda1), y2 <- D_sigma2^(2 lambda2), r <-$ U_eta^(n_r)
    2:  c_y = Com(ck_B, y), y := (y1||y2||r)  --- c_y --->  for all i: Pi_i <-$ Bin_1^(2 lambda1 x nd)
    3:  z1 <- sum_i Pi_i s_i + y1             <-- Pi ---    for all i,j: Pi'_ij <-$ Bin_1^(...)
    4:  z2 <- sum_ij Pi'_ij t_ij + y2
    5:  Abort if exists i: Rej(z_i, z_i - y_i, sigma_i, rho) = 1
                                              --- z --->    for all i: ||z_i||_2 < sigma_i sqrt(4 lambda_i) ?
    6:  return (s, y), t                                    return (c, F, F' u (f'_k)_k, beta', gamma)

    Eq. (5):  f'_k(s, y) := sum_i <sigma_-1(pi_i^(k)), s_i> + <delta_k, y1> - (z1)_k
              for 0 < k <= 2 lambda1   (constant-term equations: ct(f'_k) = 0)

  Line by line:
    1  The mask y1: 2*lambda1 = 256 integers from a Gaussian with standard
       deviation sigma. Gaussian (not uniform) so that z stays short: the
       verifier must be able to check ||z|| is small. r makes c_y hiding.
       -> zkn_prove, Step 1 (gaussian_i32).

    2  Seal y BEFORE Pi exists, so y cannot be chosen to cancel Pi*s.
       Same commitment as zk-agg': y goes in as binary digits, then r.
       -> zkn_prove, Step 2 (polzvec_bindec, zk_hcom_commit, hash c_y).

    3  Pi: a 256 x (all coefficients of s) matrix with entries -1 (prob. 1/4),
       0 (1/2), +1 (1/4). It comes from the hash AFTER c_y.
       z1 = Pi*s + y1: the projection of the secret, hidden by the mask.
       -> zkn_prove, Step 3 (jl_sample_mat, jl_project) and Step 4.

    4  The same for t, the opening material of earlier commitments.
       NOT in our code: the library has no separate t. Openings are ordinary
       witness vectors, so "s" in the code is everything, and z1 covers t too.

    5  Rejection sampling: z1 is shifted from y1 by Pi*s, which depends on
       the secret. Rej throws z1 away with a probability chosen so that the
       accepted z1 always looks like a fresh Gaussian, whatever s is. On a
       throw-away, start again from line 1 (new y, new c_y, new Pi).
       The verifier: z must be short. If s is long, Pi*s is long (that is
       what the JL projection guarantees), so z cannot be short.
       -> zkn_prove, Step 4 (is_rejected_std0); zkn_reduce (the check).

    6  Left: new secret = old s + y (as digits) + r.
            -> zk_witness_extend (w = digits of y || r).
       Right: new statement = old statement + the 256 equations f'_k of
            Eq. (5) + the commitment equation Com(w) = c_y.
            -> zkn_finish.
       The f'_k are CONSTANT-TERM equations: they say "<row k of Pi, s> +
       y_k = z_k" between integers. zk-agg' will turn them into full ones.
       sigma_-1 and delta_k are just how an integer dot product is written
       as the constant term of a polynomial product (see zkn_projection_eq).

  -----------------------------------------------------------------------------
  2. A TOY EXAMPLE OF THE WHOLE BOX
  -----------------------------------------------------------------------------
  Toy sizes: the secret is 4 integers, the projection has 2 rows
  instead of 256.

  Secret: s = (1, -1, 0, 1).
  Line 1  mask:   y = (5, -3)       (Gaussian numbers, sigma = 5 in the toy)
  Line 2  send c_y = Com(y || r)
  Line 3  Pi from the hash:   row 1 = (1, 0, -1, 1),   row 2 = (0, 1, 1, -1)
          Pi*s = (1 + 0 + 0 + 1,  0 - 1 + 0 - 1) = (2, -2)   <- depends on s
          z = Pi*s + y = (2 + 5, -2 - 3) = (7, -5)
  Line 5  Rej: keep z or restart (here: keep).
          The verifier checks ||z||^2 = 49 + 25 = 74 < 2*2*sigma^2 = 100   ok
          It sees (7, -5), but s' = (0, 0, 0, 0) with y' = (7, -5) gives the
          same z: z alone does not say which secret was used.
  Line 6  new secret: s, y (+ r);  new statement: old one + 2 equations
            f'_1:  1*s1 + 0*s2 - 1*s3 + 1*s4 + y1 = 7
            f'_2:  0*s1 + 1*s2 + 1*s3 - 1*s4 + y2 = -5
          + Com(y || r) = c_y.
  A cheater with a long secret, e.g. s = (40, -40, 0, 40): Pi*s = (80, -80),
  z = (85, -83), ||z||^2 = 14114, far above 100: rejected at line 5.

  -----------------------------------------------------------------------------
  3. HOW THIS FILE IS ORGANISED
  -----------------------------------------------------------------------------
    zkn_params_gen, zkn_proof_init/free   setup
    zkn_projection_eq                     one f'_k of Eq. (5)
    zkn_finish                            lines 2-3 right, 6   (both sides)
    zkn_prove                             lines 1-5 left + calls zkn_finish
    zkn_reduce                            line 5 right (the check) + zkn_finish
*/

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zknorm.h"
#include "aesctr.h"
#include "gaussian.h"
#include "malloc.h"
#include "randombytes.h"
#include "rejection.h"

/* ========================================================================
   Setup: parameters and proof
   ======================================================================== */

int zkn_params_gen(zkn_params pp, const statement ist){
  size_t i;
  long double normsq, t, gamma;

  pp->nn_in = 0;
  normsq = 0;
  for(i=0;i<ist->r;i++){
    pp->nn_in += ist->n[i];          // where the new vector will start
    normsq += ist->normsq[i];        // beta^2: bound on ||s||^2
  }
  if(sqrtl(normsq) > JL_L2_MAXNORM)  // s too long for the projection
    return 1;

  // How long can Pi*s be? With overwhelming probability
  // ||Pi*s||^2 <= JL_L2_MULT * ||s||^2 (the same bound LaBRADOR uses).
  t = sqrtl(JL_L2_MULT * normsq);
  if(t < 1) t = 1;

  // sigma = 1.55 * 2^logsd (the form the Gaussian sampler uses), at least
  // ZKN_GAMMA * t. Then the rejection sampling keeps z with probability
  // 1/M, M = exp(14/gamma + 1/(2 gamma^2)), gamma = sigma/t  (as in lnp.c).
  pp->logsd = (unsigned int) ceill(log2l(ZKN_GAMMA * t / 1.55L));
  pp->sd = 1.55L * ldexpl(1.0L, pp->logsd);    // ldexpl: 1.55L * (1 << k) gave NaN with clang
  gamma = pp->sd / t;
  pp->capm = expl(ZKN_TAILBND / gamma + 1 / (2 * gamma * gamma));

  // y in the witness: binary digits (the witness must be small).
  // |y_l| < 14 sigma < 2^(logsd+5), so logsd + 6 digits (with sign) suffice.
  pp->ybits = pp->logsd + ZKN_TAILBITS;
  pp->ylen = pp->ybits * ZKN_NPOL;
  if(pp->ybits > 30)                 // z must fit in 32 bits
    return 1;

  // The digits are 0 or 1, so ||digits||^2 <= N * ylen.
  return zk_hcom_params_gen(pp->hp, pp->ylen, (uint64_t) N * pp->ylen);
}

void zkn_proof_init(zkn_proof pi, const zkn_params pp){
  pi->c = _aligned_alloc(64, pp->hp->kappa * sizeof(polz));
}

void zkn_proof_free(zkn_proof pi){
  free(pi->c);
}

/* ========================================================================
   One equation of Eq. (5) (prover AND verifier)
   ======================================================================== */
/*
  f'_l:   <row l of Pi, s> + y_l = z_l        only the constant term must hold
                                              [box line 6, right: "(f'_k)_k"]
  Written as a library equation (sparsecnst) with two linear pieces:
    piece 1 (off 0):   phi_1 = sigma_-1(row l), over the whole input secret.
        ct(<phi_1, s>) = <row l, s>. (sigma_-1 reorders and negates
        coefficients so that "constant term of a polynomial product" =
        "integer dot product".) Built by jl_aggregate_mat with the
        selector e_l = (0, ..., 1, ..., 0): "take row l only".
    piece 2 (off pos): delta_l, over the digits of y.
        ct(<phi_2, digits>) = y_l. Built by jl_aggregate_proj, with the
        same sign fixes as in lnp.c (the last digit has weight -2^(ybits-1)).
    right side: the integer z_l.
  (Toy: f'_1 is "1*s1 - 1*s3 + 1*s4 + y1 = 7".)
*/
static void zkn_projection_eq(sparsecnst cnst, const uint8_t *jlmat1,
                              const uint8_t *jlmat2, size_t l, int32_t zl,
                              const zkn_params pp, size_t pos){
  int64_t sel[ZKN_PROJ];
  polxvec msb;

  memset(sel, 0, sizeof(sel));
  sel[l] = 1;                                   // e_l: "row l only"

  // Start from "0 = 0", with room for 2 linear pieces.
  sparsecnst_init(cnst, 1);
  linfunc_init(cnst->lin, 1, 2, 2);

  // piece 1: <row l of Pi, s>                                  [Eq. (5): sigma_-1(pi^(k))]
  cnst->lin->off[0] = 0;                        // the whole input secret
  polxvec_init(cnst->lin->phi[0], pp->nn_in, 1);
  jl_aggregate_mat(cnst->lin->phi[0], jlmat1, jlmat2, sel);

  // piece 2: + y_l, rebuilt from its digits                    [Eq. (5): <delta_k, y1>]
  cnst->lin->off[1] = pos;                      // where the digits of y start
  polxvec_init(cnst->lin->phi[1], pp->ylen, 1);
  jl_aggregate_proj(cnst->lin->phi[1], pp->ybits, sel);
  polxvec_init_subvec2(msb, cnst->lin->phi[1], (pp->ybits - 1) * ZKN_NPOL,
                       1, ZKN_NPOL);
  polxvec_neg(msb, msb);                        // last digit has weight -2^(ybits-1)
  polxvec_neg(cnst->lin->phi[1], cnst->lin->phi[1]); // jl_aggregate_proj gives -sigma_-1

  // right side: z_l                                            [Eq. (5): - (z1)_k]
  polxvec_monomial(cnst->b, 0, 0, zl);
  sparsecnst_refresh(cnst);
}

/* ========================================================================
   Line 5 (right): the verifier's norm check (prover AND verifier)
   ======================================================================== */
/*
  1 if ||z||^2 < 2 * ZKN_PROJ * sigma^2, i.e. ||z|| < sigma * sqrt(4 lambda1).
  The sum is computed in 128 bits: z comes from the proof, so a cheater can
  pick |z_l| close to 2^31; four such squares already overflow 64 bits and
  would wrap around to a small (or negative) number that passes the check.
  The prover calls the same function, so it never sends a z the verifier
  would refuse.
*/
static int zkn_z_is_short(const int32_t z[ZKN_PROJ], const zkn_params pp){
  size_t l;
  __int128 znsq = 0;

  for(l=0;l<ZKN_PROJ;l++)
    znsq += (__int128) z[l] * z[l];
  return (long double) znsq < 2.0L * ZKN_PROJ * pp->sd * pp->sd;
}

/* Rej(z, v, sigma, M) of Fig. 8 (Lyubashevsky's rejection sampling), with
   v = z - y = Pi*s: keep z with probability min(1, exp(E) / M),
       E = (-2 <z, v> + ||v||^2) / (2 sigma^2).
   The sign matters: a z that points along v carries information about s,
   so it must be kept LESS often (E < 0). Sums in 128 bits; returns -1 if
   they don't fit the 64-bit sampler (2^61: it computes -2 zv + vv).
   Exported so that test_zknorm can check the sign directly: at our sigma
   (~63 ||Pi*s||) no statistical test on z could see a sign error. */
int zkn_is_rejected(aes128ctr_ctx *rng, const int32_t z[ZKN_PROJ],
                    const int32_t v[ZKN_PROJ], const zkn_params pp){
  size_t l;
  __int128 zv = 0, vv = 0, lim = (__int128) 1 << 61;

  for(l=0;l<ZKN_PROJ;l++){
    zv += (__int128) z[l] * v[l];                 // <z, z - y>
    vv += (__int128) v[l] * v[l];                 // <z - y, z - y>
  }
  if(vv >= lim || zv >= lim || zv <= -lim)
    return -1;
  return is_rejected_std0(rng, (int64_t) zv, (int64_t) vv,
                          pp->sd * pp->sd, pp->capm);
}

/* ========================================================================
   Lines 2-3 (right) and 6: write the new statement (prover AND verifier)
   ======================================================================== */
/*
  Redo the transcript from the proof alone:
    c_y into the hash -> Pi from the hash -> z into the hash
  then add the 256 equations f'_l and the commitment equation Com(w) = c_y.
*/
static void zkn_finish(statement ost, const statement ist,
                       const zkn_proof pi, const zkn_params pp){
  size_t l, pos;
  zk_ext e;
  uint8_t *jlmat1, *jlmat2;
  int64_t z64[ZKN_PROJ];
  polz zp[ZKN_NPOL];

  // The new statement: old one + vector w, room for the new equations.
  e.len = pp->hp->wlen;               // w = (digits of y || r)
  e.normsq = pp->hp->normsq;
  e.normty = L2APPROX;
  e.add_rqsparse = 0;                 // no new full equations
  e.add_rqcom = 1;                    // the commitment equation
  e.add_zqsparse = ZKN_PROJ;          // the 256 equations f'_l
  e.drop_zq = 0;                      // keep the old F' (zk-agg' consumes all of it)
  pos = zk_statement_extend(ost, ist, &e);       // ost->h = ist->h

  update_hash_polz(ost->h, pi->c, pp->hp->kappa);       // "--- c_y --->"   [box line 2]
  jl_sample_mat(&jlmat1, &jlmat2, ost->h, pp->nn_in);   // "<-- Pi ---"     [box line 3]

  for(l=0;l<ZKN_PROJ;l++) z64[l] = pi->z[l];
  polzvec_fromint64vec(zp, ZKN_NPOL, 1, z64);           // z as polz, to hash it
  update_hash_polz(ost->h, zp, ZKN_NPOL);               // "--- z --->"     [box line 5]

  // The 256 equations of Eq. (5), appended to F'.        [box line 6: "F' u (f'_k)_k"]
  for(l=0;l<ZKN_PROJ;l++){
    zkn_projection_eq(ost->zqcnst->sparse[ost->zqcnst->nsparse],
                      jlmat1, jlmat2, l, pi->z[l], pp, pos);
    ost->zqcnst->nsparse++;
    ost->zqcnst->sparse_nchal += 1;             // don't forget the counter
  }
  free(jlmat1);                                 // (jlmat2 is inside the same block)

  // The commitment equation Com(w) = c_y: y cannot be swapped later.
  zk_hcom_addcheck(ost, pi->c, pp->hp, pos);
}

/* ========================================================================
   Prover: lines 1-5 (+ calls line 6)
   ======================================================================== */

size_t zkn_prove(zkn_proof pi, statement ost, witness owt,
                 const statement ist, const witness iwt, const zkn_params pp){
  size_t l, tries, aborts;
  uint64_t nonce;
  int64_t ymax, z64;
  int rej;
  uint8_t seed[16], h[16];
  uint8_t *jlmat1, *jlmat2;
  int32_t y[ZKN_PROJ], v[ZKN_PROJ];
  int64_t y64[ZKN_PROJ];
  polz yp[ZKN_NPOL];
  poly *w;
  aes128ctr_ctx rng;

  randombytes(seed, 16);              // fresh randomness for this proof
  nonce = 0;
  aes128ctr_init(&rng, seed, nonce++);
  w = zk_witness_extend(owt, iwt, pp->hp->wlen);  // new secret = old s + w
  ymax = (int64_t) 1 << (pp->ybits - 1);          // |y_l| must stay below this
  aborts = 0;

  for(tries=0;tries<ZKN_MAXTRIES;tries++){
    // ---- Step 1. Pick the mask ----                                [box line 1]
    // y: 256 Gaussian integers, sigma = 1.55 * 2^logsd.  Toy: y = (5, -3).
    gaussian_i32(y, ZKN_PROJ, &rng, pp->logsd);
    for(l=0;l<ZKN_PROJ;l++){
      if(y[l] >= ymax || y[l] < -ymax) break;     // too big for the digits:
      y64[l] = y[l];                              // never happens in practice
    }
    if(l < ZKN_PROJ){ aborts++; continue; }

    // ---- Step 2. Seal it ----                            [box line 2, line 6 left]
    // w = (digits of y || random r); c_y = Com(w); c_y into the hash.
    // The 256 integers are the coefficients of ZKN_NPOL polynomial(s).
    polzvec_fromint64vec(yp, ZKN_NPOL, 1, y64);
    polzvec_bindec(w, yp, ZKN_NPOL, ZKN_NPOL, pp->ybits); // y -> ybits digit polys
    zk_hcom_commit(pi->c, w, pp->hp, seed, nonce++);      // fills r, computes c_y
    memcpy(h, ist->h, 16);                                // same start as zkn_finish
    update_hash_polz(h, pi->c, pp->hp->kappa);            // "--- c_y --->", BEFORE Pi

    // ---- Step 3. The projection Pi, from the hash ----         [box line 3, right]
    // v = Pi*s (the part that depends on the secret).  Toy: v = (2, -2).
    jl_sample_mat(&jlmat1, &jlmat2, h, pp->nn_in);
    jl_project(v, iwt->s[0], pp->nn_in, jlmat1, jlmat2);
    free(jlmat1);

    // ---- Step 4. z = Pi*s + y, keep it or restart ----     [box lines 3 left, 5]
    // Toy: z = (7, -5).
    // z is added in 64 bits and the rejection sums in 128 bits, so nothing
    // wraps around even if Pi*s is far too long; then we stop below.
    for(l=0;l<ZKN_PROJ;l++){
      z64 = (int64_t) v[l] + y[l];
      if(z64 > INT32_MAX || z64 < INT32_MIN) break;
      pi->z[l] = (int32_t) z64;
    }
    // Rej(z, z - y, sigma, M): 1 = throw z away and start again.
    rej = (l < ZKN_PROJ) ? -1 : zkn_is_rejected(&rng, pi->z, v, pp);
    if(rej < 0){
      // An honest Pi*s is tiny (|y| < 2^29, ||Pi*s|| < sigma/16), so this
      // only happens if the prover's OWN secret is far outside its norm
      // bound. A new Pi won't fix that: stop instead of sending a wrong z.
      fprintf(stderr, "zkn_prove: Pi*s too long, the secret breaks its norm bound\n");
      witness_free(owt);
      return SIZE_MAX;
    }
    if(rej){
      aborts++;
      continue;
    }
    // The verifier's check (line 5 right); an honest z passes it with
    // overwhelming probability, but never send a z that would fail.
    if(!zkn_z_is_short(pi->z, pp)){
      aborts++;
      continue;
    }
    break;
  }
  if(tries == ZKN_MAXTRIES){
    // Never send the last z: it was rejected, so it may leak the secret.
    fprintf(stderr, "zkn_prove: no accepted z after %d tries\n", ZKN_MAXTRIES);
    witness_free(owt);
    return SIZE_MAX;                  // failure: ost and owt are not allocated
  }

  // ---- Step 5. Write the new statement ----                    [box line 6]
  // Same function as the verifier; it redoes the hashing of c_y, Pi and z.
  zkn_finish(ost, ist, pi, pp);
  return aborts;
}

/* ========================================================================
   Verifier: line 5 (the check) + line 6
   ======================================================================== */
/*
  The verifier knows the statement but not the secret. It checks the one
  thing it can check, ||z|| < sigma * sqrt(4 lambda1), and writes the same
  new statement as the prover. That z really is Pi*s + y is checked later,
  through the equations f'_l (zk-agg', then LaBRADOR).
*/
int zkn_reduce(statement ost, const statement ist, const zkn_proof pi,
               const zkn_params pp){
  // ---- Line 5, the check: is z short? ----   [box line 5: "||z_i||_2 < sigma_i sqrt(4 lambda_i)"]
  // 4 * lambda1 = 2 * 256.  Toy: 74 < 100.
  if(!zkn_z_is_short(pi->z, pp))
    return 1;                                   // reject (ost not allocated)

  // Line 6: write the same new statement as the prover.
  zkn_finish(ost, ist, pi, pp);
  return 0;
}

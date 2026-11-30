#ifndef ZKNORM_H
#define ZKNORM_H

/*
 * Approximate Norm-Check ZK-RoK  Pi_zk-norm  (from R to R_relaxed).
 *
 *   Prover                                   Verifier
 *   w = (s, t)                               x = (c, F, F', beta)
 *   y1 <- D_sigma1^{2 lam1}, y2 <- D_sigma2^{2 lam2}, r <- U_eta^{n_r}
 *   c_y = Com(ck_B, (y1 || y2 || r))  ---------------------->
 *                                     <-----  (Pi_i)_i, (Pi'_ij)_ij   Bin_1
 *   z1 = sum_i Pi_i s_i + y1
 *   z2 = sum_ij Pi'_ij t_ij + y2
 *   abort if Rej(z_i, z_i - y_i, sigma_i, rho) = 1
 *                                     ---------- z ---------->
 *                                         ||z_i||_2 < sigma_i sqrt(4 lam_i) ?
 *
 * Mapping to the library:
 *   - 2*lam = 256 = size of the labrador JL projection, hence lam1 = lam2 = 128
 *     and y1, y2, z1, z2 are vectors of 256 coefficients = 256/N polz.
 *   - Pi_1|...|Pi_r (and Pi'_ij) are the Bin_1 matrices of jl_sample_mat; the
 *     sum  sum_i Pi_i s_i  is a single jl_project of the concatenation
 *     (s_1 || ... || s_r).
 *   - Gaussians: polzvec_gaussian, rejection: is_rejected_std0, norms: polzvec_norm.
 *   - Com(ck_B, .) is commit() of proofsystem.c (comkey based, as in lnp.c).
 *
 * Not covered here: opening / checking of c_y and the relation (c, F, F').
 */

#include <stddef.h>
#include <stdint.h>
#include "aesctr.h"
#include "comkey.h"
#include "data.h"
#include "poly.h"
#include "polx.h"
#include "polz.h"

#define ZKNORM_LAMBDA   128                 // lam1 = lam2
#define ZKNORM_DIM      (2 * ZKNORM_LAMBDA) // dim of y_i, z_i (= JL projection)
#define ZKNORM_NPOL     (ZKNORM_DIM / N)    // number of polz per y_i, z_i

typedef struct _zknorm_params {
  size_t r;           // i in [r]
  size_t t;           // j in [t]
  size_t ns;          // s_i  is a vector of ns polys   (n*d  = ns*N)
  size_t nt;          // t_ij is a vector of nt polys   (kap*d = nt*N)
  size_t nr;          // r <- U_eta^{n_r} has nr polys  (n_r = nr*N, eta = 1)
  size_t kappa;       // rank of the commitment c_y (number of polys)

  unsigned int logsd1;    // sigma1 = 1.55 * 2^logsd1
  unsigned int logsd2;    // sigma2 = 1.55 * 2^logsd2
  long double sd1, sd2;   // standard deviations sigma1, sigma2
  long double capm1;      // repetition rate rho for Rej(z1, ...)
  long double capm2;      // repetition rate rho for Rej(z2, ...)
} zknorm_params[1];

// Randomness context (python: ctx). seed/nonce for the samplers, state for
// the rejection sampling.
typedef struct _zknorm_ctx {
  __attribute__((aligned(16))) uint8_t seed[16];
  uint64_t nonce;
  aes128ctr_ctx state;
} zknorm_ctx[1];

// Witness w = (s, t):  s_i = s + i*ns,  t_ij = t + (i*pp->t + j)*nt
typedef struct _zknorm_witness {
  poly *s;            // r*ns polys
  poly *t;            // r*t*nt polys
} zknorm_witness[1];

// Prover secret state between the two rounds.
typedef struct _zknorm_prover_state {
  polz y1[ZKNORM_NPOL];
  polz y2[ZKNORM_NPOL];
  poly *rr;           // nr polys, ternary
} zknorm_prover_state[1];

// Verifier challenge: Bin_1 matrices as pairs of bit matrices (jl_sample_mat).
// pi  = (Pi_1 | ... | Pi_r),            256 x (r*ns*N)
// pip = (Pi'_11 | ... | Pi'_rt),         256 x (r*t*nt*N)
typedef struct _zknorm_challenge {
  uint8_t *pi1, *pi2;
  uint8_t *pip1, *pip2;
} zknorm_challenge[1];

// Messages sent by the prover.
typedef struct _zknorm_proof {
  polz *cy;                  // kappa polz, first message
  polz z1[ZKNORM_NPOL];      // second message
  polz z2[ZKNORM_NPOL];
} zknorm_proof[1];

void zknorm_params_init(zknorm_params pp, size_t r, size_t t, size_t ns,
                        size_t nt, size_t nr, size_t kappa, unsigned int logsd1,
                        unsigned int logsd2, long double capm1,
                        long double capm2);

void zknorm_ctx_init(zknorm_ctx ctx, const uint8_t seed[16]); // NULL: random

void zknorm_witness_init(zknorm_witness wt, const zknorm_params pp);
void zknorm_witness_free(zknorm_witness wt);
// toy witness: coefficients uniform in [-bound, bound]
void zknorm_witness_sample(zknorm_witness wt, const zknorm_params pp,
                           zknorm_ctx ctx, int64_t bound);

void zknorm_proof_init(zknorm_proof pi, const zknorm_params pp);
void zknorm_proof_free(zknorm_proof pi);
void zknorm_prover_state_init(zknorm_prover_state st, const zknorm_params pp);
void zknorm_prover_state_free(zknorm_prover_state st);
void zknorm_challenge_free(zknorm_challenge ch);

// P: y1, y2, r, c_y = commit(y1 || y2 || r)           (P -> V : pi->cy)
void zknorm_prover_commit(zknorm_prover_state st, zknorm_proof pi,
                          zknorm_ctx ctx, const zknorm_params pp);
// V: samples Pi_i, Pi'_ij                              (V -> P : ch)
void zknorm_verifier_challenge(zknorm_challenge ch, const zknorm_params pp);
// P: z1, z2 and rejection sampling; returns 1 on abort (P -> V : pi->z1, z2)
int zknorm_prover_response(zknorm_proof pi, const zknorm_prover_state st,
                           const zknorm_witness wt, const zknorm_challenge ch,
                           zknorm_ctx ctx, const zknorm_params pp);
// V: ||z_i||_2 < sigma_i*sqrt(4 lam_i); returns 1 if accepted
int zknorm_verifier_check(const zknorm_proof pi, const zknorm_params pp);

// whole interaction, the prover restarts on abort; returns 1 if accepted.
// *naborts (if not NULL) receives the number of aborts.
int zknorm_run(const zknorm_witness wt, const zknorm_params pp,
               zknorm_ctx ctx, size_t *naborts);

#endif

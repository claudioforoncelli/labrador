#include <assert.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include "zknorm.h"
#include "gaussian.h"
#include "jlproj.h"
#include "malloc.h"
#include "proofsystem.h"
#include "randombytes.h"
#include "rejection.h"

#define ZKNORM_MAXTRIES 100000

void zknorm_params_init(zknorm_params pp, size_t r, size_t t, size_t ns,
                        size_t nt, size_t nr, size_t kappa, unsigned int logsd1,
                        unsigned int logsd2, long double capm1,
                        long double capm2)
{
  pp->r = r;
  pp->t = t;
  pp->ns = ns;
  pp->nt = nt;
  pp->nr = nr;
  pp->kappa = kappa;
  pp->logsd1 = logsd1;
  pp->logsd2 = logsd2;
  pp->sd1 = (long double)1.55 * ((uint64_t)1 << logsd1);
  pp->sd2 = (long double)1.55 * ((uint64_t)1 << logsd2);
  pp->capm1 = capm1;
  pp->capm2 = capm2;
}

void zknorm_ctx_init(zknorm_ctx ctx, const uint8_t seed[16])
{
  if (seed)
    memcpy(ctx->seed, seed, 16);
  else
    randombytes(ctx->seed, 16);
  ctx->nonce = 0;
  aes128ctr_init(&ctx->state, ctx->seed, ctx->nonce++);
}

/* ------------------------------------------------------------------ */
/* allocation                                                         */
/* ------------------------------------------------------------------ */

void zknorm_witness_init(zknorm_witness wt, const zknorm_params pp)
{
  wt->s = _aligned_alloc(64, pp->r * pp->ns * sizeof(poly));
  wt->t = _aligned_alloc(64, pp->r * pp->t * pp->nt * sizeof(poly));
}

void zknorm_witness_free(zknorm_witness wt)
{
  free(wt->s);
  free(wt->t);
}

static void sample_small(poly *v, size_t len, zknorm_ctx ctx, int64_t bound)
{
  int64_t *c;
  uint8_t buf[8];
  size_t i, j;
  uint64_t u;

  c = _malloc(len * N * sizeof(int64_t));
  aes128ctr_ctx st;
  aes128ctr_init(&st, ctx->seed, ctx->nonce++);
  uint8_t *blk = _aligned_alloc(64, AES128CTR_BLOCKBYTES);
  size_t pos = AES128CTR_BLOCKBYTES;
  for (i = 0; i < len * N; i++) {
    if (pos + 8 > AES128CTR_BLOCKBYTES) {
      aes128ctr_squeezeblocks(blk, 1, &st);
      pos = 0;
    }
    memcpy(buf, blk + pos, 8);
    pos += 8;
    u = 0;
    for (j = 0; j < 8; j++)
      u |= (uint64_t)buf[j] << (8 * j);
    c[i] = (int64_t)(u % (uint64_t)(2 * bound + 1)) - bound;
  }
  polyvec_fromint64vec(v, c, 1, len, 1, NULL);
  free(blk);
  free(c);
}

void zknorm_witness_sample(zknorm_witness wt, const zknorm_params pp,
                           zknorm_ctx ctx, int64_t bound)
{
  sample_small(wt->s, pp->r * pp->ns, ctx, bound);
  sample_small(wt->t, pp->r * pp->t * pp->nt, ctx, bound);
}

void zknorm_proof_init(zknorm_proof pi, const zknorm_params pp)
{
  pi->cy = _aligned_alloc(64, pp->kappa * sizeof(polz));
}

void zknorm_proof_free(zknorm_proof pi)
{
  free(pi->cy);
}

void zknorm_prover_state_init(zknorm_prover_state st, const zknorm_params pp)
{
  st->rr = _aligned_alloc(64, pp->nr * sizeof(poly));
}

void zknorm_prover_state_free(zknorm_prover_state st)
{
  free(st->rr);
}

void zknorm_challenge_free(zknorm_challenge ch)
{
  free(ch->pi1);   // pi2 points inside the same allocation (jl_sample_mat)
  free(ch->pip1);
  ch->pi1 = ch->pi2 = ch->pip1 = ch->pip2 = NULL;
}

/* ------------------------------------------------------------------ */
/* protocol steps                                                     */
/* ------------------------------------------------------------------ */

/*
  P: y1 <- D_sigma1^{2 lam1}, y2 <- D_sigma2^{2 lam2}, r <- U_eta^{n_r}
     c_y = Com(ck_B, (y1 || y2 || r))
  The commitment is commit() of proofsystem.c, i.e. the product of the
  commitment key comkey with the vector (y1 || y2 || r).
*/
void zknorm_prover_commit(zknorm_prover_state st, zknorm_proof pi,
                          zknorm_ctx ctx, const zknorm_params pp)
{
  size_t len, deg;
  polxvec yx, rx, tx;

  polzvec_gaussian(st->y1, ZKNORM_NPOL, pp->logsd1, ctx->seed, ctx->nonce++);
  polzvec_gaussian(st->y2, ZKNORM_NPOL, pp->logsd2, ctx->seed, ctx->nonce++);
  polyvec_ternary(st->rr, 1, pp->nr, ctx->seed, ctx->nonce++);   // U_1

  len = 2 * ZKNORM_NPOL + pp->nr;
  deg = next2power(pp->kappa);
  comkey_init(extlen(len, deg));

  polxvec_init(yx, len, 1);
  polzvec_topolxvec(yx, st->y1, 0, 1, ZKNORM_NPOL);
  polzvec_topolxvec(yx, st->y2, ZKNORM_NPOL, 1, ZKNORM_NPOL);
  // polzvec_topolxvec sets the generic width q^2/12; the Gaussians are small
  polxvec_setwidths1(yx, 0, 1, ZKNORM_NPOL, pp->sd1 * pp->sd1);
  polxvec_setwidths1(yx, ZKNORM_NPOL, 1, ZKNORM_NPOL, pp->sd2 * pp->sd2);
  polxvec_init_subvec(rx, yx, 2 * ZKNORM_NPOL, 1, pp->nr);
  polxvec_frompolyvec(rx, st->rr, 1, pp->nr, 1);

  polxvec_init(tx, pp->kappa, 1);
  commit(tx, yx);
  polzvec_frompolxvec(pi->cy, tx, 0, 1, pp->kappa);

  polxvec_free(tx);
  polxvec_free(yx);
}

/*
  V: Pi_i <- Bin_1^{2 lam1 x nd}, Pi'_ij <- Bin_1^{2 lam2 x kd}
  Pi = (Pi_1 | ... | Pi_r) so that Pi*(s_1 || ... || s_r) = sum_i Pi_i s_i.
*/
void zknorm_verifier_challenge(zknorm_challenge ch, const zknorm_params pp)
{
  uint8_t h[16];

  randombytes(h, 16);
  jl_sample_mat(&ch->pi1, &ch->pi2, h, pp->r * pp->ns);
  randombytes(h, 16);
  jl_sample_mat(&ch->pip1, &ch->pip2, h, pp->r * pp->t * pp->nt);
}

// z = v + y with v = Pi*w projected by jl_project; returns Rej(z, v, sd, M)
static int respond(polz z[ZKNORM_NPOL], const polz y[ZKNORM_NPOL],
                   const poly *w, size_t wlen, const uint8_t *m1,
                   const uint8_t *m2, long double sd, long double capm,
                   zknorm_ctx ctx)
{
  int32_t proj32[256];
  int64_t proj64[256];
  polz v[ZKNORM_NPOL];
  int64_t zv, vv;
  size_t j;

  jl_project(proj32, w, wlen, m1, m2);                     // Pi*w
  for (j = 0; j < 256; j++)
    proj64[j] = proj32[j];
  polzvec_fromint64vec(v, ZKNORM_NPOL, 1, proj64);
  polzvec_add(z, y, v, ZKNORM_NPOL);                       // z = Pi*w + y

  zv = polzvec_sprodz(z, v, ZKNORM_NPOL);                  // <z, z-y>
  vv = polzvec_sprodz(v, v, ZKNORM_NPOL);                  // <z-y, z-y>
  return is_rejected_std0(&ctx->state, zv, vv, sd * sd, capm);
}

/*
  P: z1 = sum_i Pi_i s_i + y1,  z2 = sum_ij Pi'_ij t_ij + y2
     abort if Rej(z_i, z_i - y_i, sigma_i, rho) = 1
*/
int zknorm_prover_response(zknorm_proof pi, const zknorm_prover_state st,
                           const zknorm_witness wt, const zknorm_challenge ch,
                           zknorm_ctx ctx, const zknorm_params pp)
{
  if (respond(pi->z1, st->y1, wt->s, pp->r * pp->ns, ch->pi1, ch->pi2,
              pp->sd1, pp->capm1, ctx))
    return 1;
  if (respond(pi->z2, st->y2, wt->t, pp->r * pp->t * pp->nt, ch->pip1,
              ch->pip2, pp->sd2, pp->capm2, ctx))
    return 1;
  return 0;
}

/* V: ||z_i||_2 < sigma_i * sqrt(4 lam_i)  (strict) */
int zknorm_verifier_check(const zknorm_proof pi, const zknorm_params pp)
{
  long double n1, n2;

  n1 = polzvec_norm(pi->z1, ZKNORM_NPOL);
  n2 = polzvec_norm(pi->z2, ZKNORM_NPOL);
  return n1 < pp->sd1 * sqrtl(4 * ZKNORM_LAMBDA)
         && n2 < pp->sd2 * sqrtl(4 * ZKNORM_LAMBDA);
}

int zknorm_run(const zknorm_witness wt, const zknorm_params pp,
               zknorm_ctx ctx, size_t *naborts)
{
  zknorm_prover_state st;
  zknorm_proof pi;
  zknorm_challenge ch;
  size_t aborts = 0, i;
  int acc = 0;

  zknorm_prover_state_init(st, pp);
  zknorm_proof_init(pi, pp);

  for (i = 0; i < ZKNORM_MAXTRIES; i++) {
    zknorm_prover_commit(st, pi, ctx, pp);        // P -> V : c_y
    zknorm_verifier_challenge(ch, pp);            // V -> P : Pi, Pi'
    if (zknorm_prover_response(pi, st, wt, ch, ctx, pp)) {
      zknorm_challenge_free(ch);
      aborts++;
      continue;
    }
    zknorm_challenge_free(ch);
    acc = zknorm_verifier_check(pi, pp);          // P -> V : z
    break;
  }

  if (naborts)
    *naborts = aborts;
  zknorm_proof_free(pi);
  zknorm_prover_state_free(st);
  return acc;
}

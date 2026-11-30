#include <math.h>
#include <stdio.h>
#include <string.h>
#include "zknorm.h"
#include "jlproj.h"
#include "malloc.h"
#include "proofsystem.h"
#include "randombytes.h"

static int nfails = 0;

#define CHECK(name, cond, ...)                                  \
  do {                                                          \
    int ok_ = !!(cond);                                         \
    printf("  [%s] %s", ok_ ? "OK" : "FAIL", name);            \
    printf(" " __VA_ARGS__);                                    \
    printf("\n");                                               \
    if (!ok_) nfails++;                                         \
  } while (0)

static void set_params(zknorm_params pp)
{
  // r=3, t=2, s_i: 2 polys, t_ij: 2 polys, r: 4 polys, commitment rank 4
  // sigma = 1.55*2^13, M = 3 (as in the python prototype)
  zknorm_params_init(pp, 3, 2, 2, 2, 4, 4, 13, 13, 3.0L, 3.0L);
}

static void test_bin1(void);
static void test_commit(void);
static void test_rejection_rate_and_completeness(void);
static void test_verifier_check(void);
static void test_z_distribution(void);

int main(void)
{
  printf("Bin_1 challenge ...\n");
  test_bin1();
  printf("\nCommitment c_y = commit(y1||y2||r) ...\n");
  test_commit();
  printf("\nCompleteness and abort rate ...\n");
  test_rejection_rate_and_completeness();
  printf("\nVerifier check ...\n");
  test_verifier_check();
  printf("\nDistribution of z ...\n");
  test_z_distribution();

  printf("\n%s\n", nfails ? "SOME TESTS FAILED" : "ALL TESTS PASSED");
  return nfails ? 1 : 0;
}

// Projecting the first unit vector returns the first column of Pi.
static void test_bin1(void)
{
  uint8_t h[16], *m1, *m2;
  int32_t col[256];
  poly *e;
  size_t cnt[3] = {0, 0, 0}, n = 0, i, k;
  int bad = 0;

  e = _aligned_alloc(64, sizeof(poly));
  memset(e, 0, sizeof(poly));
  e[0]->c[0] = 1;

  for (k = 0; k < 400; k++) {
    randombytes(h, 16);
    jl_sample_mat(&m1, &m2, h, 1);
    jl_project(col, e, 1, m1, m2);
    for (i = 0; i < 256; i++) {
      if (col[i] < -1 || col[i] > 1) bad = 1;
      else cnt[col[i] + 1]++;
      n++;
    }
    free(m1);
  }
  CHECK("entries in {-1,0,1}", !bad);
  CHECK("probas ~ (1/4,1/2,1/4)",
        fabs((double)cnt[0] / n - 0.25) < 0.01 &&
        fabs((double)cnt[1] / n - 0.50) < 0.01 &&
        fabs((double)cnt[2] / n - 0.25) < 0.01,
        "(%.3f, %.3f, %.3f)", (double)cnt[0] / n, (double)cnt[1] / n,
        (double)cnt[2] / n);
  free(e);
}

static void test_commit(void)
{
  zknorm_params pp;
  zknorm_ctx ctx1, ctx2, ctx3;
  zknorm_prover_state st1, st2, st3;
  zknorm_proof p1, p2, p3;
  uint8_t seed[16] = {1, 2, 3};
  uint8_t seed2[16] = {9, 9, 9};

  set_params(pp);
  zknorm_prover_state_init(st1, pp); zknorm_proof_init(p1, pp);
  zknorm_prover_state_init(st2, pp); zknorm_proof_init(p2, pp);
  zknorm_prover_state_init(st3, pp); zknorm_proof_init(p3, pp);
  zknorm_ctx_init(ctx1, seed);
  zknorm_ctx_init(ctx2, seed);
  zknorm_ctx_init(ctx3, seed2);

  zknorm_prover_commit(st1, p1, ctx1, pp);
  zknorm_prover_commit(st2, p2, ctx2, pp);
  zknorm_prover_commit(st3, p3, ctx3, pp);

  CHECK("same seed -> same c_y",
        memcmp(p1->cy, p2->cy, pp->kappa * sizeof(polz)) == 0);
  CHECK("other seed -> other c_y",
        memcmp(p1->cy, p3->cy, pp->kappa * sizeof(polz)) != 0);
  CHECK("c_y is non zero", !polzvec_iszero(p1->cy, pp->kappa));

  zknorm_prover_state_free(st1); zknorm_proof_free(p1);
  zknorm_prover_state_free(st2); zknorm_proof_free(p2);
  zknorm_prover_state_free(st3); zknorm_proof_free(p3);
}

static void test_rejection_rate_and_completeness(void)
{
  zknorm_params pp;
  zknorm_ctx ctx;
  zknorm_witness wt;
  size_t k, nruns = 100, aborts, tot = 0, nacc = 0;
  double avg, expect;

  set_params(pp);
  zknorm_ctx_init(ctx, NULL);
  zknorm_witness_init(wt, pp);

  for (k = 0; k < nruns; k++) {
    zknorm_witness_sample(wt, pp, ctx, 3);
    nacc += zknorm_run(wt, pp, ctx, &aborts);
    tot += aborts;
  }
  avg = (double)tot / nruns;
  expect = (double)(pp->capm1 * pp->capm2) - 1;
  CHECK("all honest runs accepted", nacc == nruns, "(%zu/%zu)", nacc, nruns);
  // two independent rejections, each accepted w.p. 1/M
  CHECK("average aborts ~ M1*M2 - 1", fabs(avg - expect) < 3.0,
        "(expected ~%.1f, got %.1f)", expect, avg);
  zknorm_witness_free(wt);
}

static void test_verifier_check(void)
{
  zknorm_params pp;
  zknorm_proof pi;
  int64_t c[256];
  size_t i;
  int64_t big;

  set_params(pp);
  zknorm_proof_init(pi, pp);
  memset(c, 0, sizeof(c));
  polzvec_fromint64vec(pi->z1, ZKNORM_NPOL, 1, c);
  polzvec_fromint64vec(pi->z2, ZKNORM_NPOL, 1, c);
  CHECK("accepts z = 0", zknorm_verifier_check(pi, pp));

  big = (int64_t)(pp->sd1 * 10);
  for (i = 0; i < 256; i++) c[i] = big;
  polzvec_fromint64vec(pi->z1, ZKNORM_NPOL, 1, c);
  CHECK("refuses huge z1", !zknorm_verifier_check(pi, pp));

  memset(c, 0, sizeof(c));
  polzvec_fromint64vec(pi->z1, ZKNORM_NPOL, 1, c);
  for (i = 0; i < 256; i++) c[i] = big;
  polzvec_fromint64vec(pi->z2, ZKNORM_NPOL, 1, c);
  CHECK("refuses huge z2", !zknorm_verifier_check(pi, pp));

  // strict bound: one coefficient exactly at sigma*sqrt(4 lam)
  memset(c, 0, sizeof(c));
  c[0] = (int64_t)ceill(pp->sd1 * sqrtl(4 * ZKNORM_LAMBDA));
  polzvec_fromint64vec(pi->z2, ZKNORM_NPOL, 1, c);
  CHECK("refuses ||z2|| >= bound", !zknorm_verifier_check(pi, pp));
  zknorm_proof_free(pi);
}

// z must look like D_sigma whatever the witness is (here: small and zero).
static void test_z_distribution(void)
{
  zknorm_params pp;
  zknorm_ctx ctx;
  zknorm_witness wt;
  zknorm_prover_state st;
  zknorm_proof pi;
  zknorm_challenge ch;
  size_t k, n, tries, w;
  long double sum;
  const char *label[2] = {"small witness", "zero witness"};

  set_params(pp);
  zknorm_ctx_init(ctx, NULL);
  zknorm_witness_init(wt, pp);
  zknorm_prover_state_init(st, pp);
  zknorm_proof_init(pi, pp);

  for (w = 0; w < 2; w++) {
    zknorm_witness_sample(wt, pp, ctx, w == 0 ? 3 : 0);
    sum = 0;
    n = 0;
    tries = 0;
    while (n < 200 && tries++ < 100000) {
      zknorm_prover_commit(st, pi, ctx, pp);
      zknorm_verifier_challenge(ch, pp);
      k = zknorm_prover_response(pi, st, wt, ch, ctx, pp);
      zknorm_challenge_free(ch);
      if (k) continue;
      sum += polzvec_sprodz(pi->z1, pi->z1, ZKNORM_NPOL);
      n++;
    }
    long double var = sum / (n * ZKNORM_DIM);
    long double ratio = var / (pp->sd1 * pp->sd1);
    CHECK(label[w], fabsl(ratio - 1) < 0.05,
          ": var(z1)/sigma1^2 = %.3Lf (%zu samples)", ratio, n);
  }
  zknorm_proof_free(pi);
  zknorm_prover_state_free(st);
  zknorm_witness_free(wt);
}

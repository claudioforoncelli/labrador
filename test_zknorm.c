#include <math.h>
#include <stdio.h>
#include <string.h>
#include "zknorm.h"
#include "comkey.h"
#include "labrador.h"
#include "labrador_core.h"
#include "malloc.h"
#include "randombytes.h"
#include "test_proofsystem_setup.h"

/*
  Tests of zk-norm:
    1. Bin_1 challenge: entries in {-1,0,1} with probabilities (1/4,1/2,1/4)
    2. completeness: honest proof accepted, the new witness satisfies the
       prover's AND the verifier's new statement, same hash; right shape
       (+1 vector, +256 constant-term equations, +1 commitment equation)
    3. rejection rate: average number of restarts ~ M - 1
    4. verifier check: accepts z = 0, refuses a long z, strict bound
    5. cheating: one coordinate of z changed (still short) -> accepted, but
       the new statement is false (caught later by zk-agg' / LaBRADOR)
    6. zero knowledge: z looks like D_sigma whatever the witness
       (random small witness and zero witness give the same variance)
    7. chaining: zk-norm output is accepted by plain LaBRADOR
*/

static int nfails = 0;

#define CHECK(name, cond, ...)                                  \
  do {                                                          \
    int ok_ = !!(cond);                                         \
    printf("  [%s] %s", ok_ ? "OK" : "FAIL", name);             \
    printf(" " __VA_ARGS__);                                    \
    printf("\n");                                               \
    if (!ok_) nfails++;                                         \
  } while (0)

/* A statement with r vectors of len polys and NO equations, and a witness
   for it: ternary coefficients, or all zero. Only the norm bounds matter
   for zk-norm. */
static void bare_setup(statement st, witness wt, size_t r, size_t len,
                       int zero){
  size_t i;
  uint8_t seed[16];

  witness_init(wt, r, r);
  statement_init(st, r, r);
  for (i = 0; i < r; i++) {
    wt->n[i] = len;
    st->n[i] = len;
    st->normsq[i] = len * N;        // ternary: ||s_i||^2 <= len * N
    st->normty[i] = L2APPROX;
  }
  wt->s[0] = _aligned_alloc(64, r * len * sizeof(poly));
  for (i = 1; i < r; i++) wt->s[i] = &wt->s[i - 1][len];
  if (zero) {
    memset(wt->s[0], 0, r * len * sizeof(poly));
  } else {
    randombytes(seed, 16);
    polyvec_ternary(wt->s[0], 1, r * len, seed, 0);
  }
  memset(st->h, 0, 16);
}

/* ------------------------------------------------------------------ */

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

/* Tests 2, 5 and 7 on a random statement with equations. */
static void test_complete(size_t r, size_t len, size_t ncnst, int chain)
{
  size_t nn, iwtbits, pibits, owtbits, nonce = 0;
  uint8_t seed[16];
  polxvec sxl, *sxq;
  statement ist, ostp, ostv, ost2p, ost2v;
  witness iwt, owt, owt2;
  zkn_params pp;
  zkn_proof pi;
  lab_params lpp;
  lab_proof lpi;

  printf("  [r=%zu len=%zu, %zu+%zu equations]\n", r, len, ncnst, ncnst);
  randombytes(seed, 16);
  witness_init(iwt, r, r);
  ps_witness_set(iwt, sxl, &sxq, &nn, &iwtbits, len, seed, &nonce);
  comkey_init(nn);
  statement_init(ist, r, r);
  ps_statement_set(ist, iwt, sxl, sxq, nn, ncnst, seed, &nonce);
  CHECK("input statement verifies", verify(ist, iwt));
  if (zkn_params_gen(pp, ist)) {
    CHECK("parameters found", 0);
    goto out;
  }

  // 2. completeness and shape
  zkn_proof_init(pi, pp);
  zkn_prove(pi, ostp, owt, ist, iwt, pp);
  if (zkn_reduce(ostv, ist, pi, pp)) {
    CHECK("honest proof accepted", 0);
    statement_free(ostp); witness_free(owt); zkn_proof_free(pi);
    goto out;
  }
  CHECK("honest proof accepted, both new statements hold",
        zk_check_outputs(ostp, ostv, owt));
  CHECK("shape: +1 vector, +256 constant-term eqs, +1 commitment eq",
        ostv->r == ist->r + 1 &&
        ostv->zqcnst->nsparse == ist->zqcnst->nsparse + ZKN_PROJ &&
        ostv->rqcnst->nsparse == ist->rqcnst->nsparse &&
        ostv->rqcnst->ncom == ist->rqcnst->ncom + 1);

  // 7. chaining into LaBRADOR
  if (chain) {
    if (lab_params_gen(lpp, &pibits, &owtbits, ostv, 0, 0, 0, 1, 1,
                       JL_L2_SLACK)) {
      CHECK("LaBRADOR parameters found", 0);
    } else {
      ldr_prove(lpi, ost2p, owt2, ostp, owt, lpp);
      if (ldr_reduce(ost2v, ostv, lpi, lpp)) {
        CHECK("LaBRADOR accepts the zk-norm output", 0);
      } else {
        CHECK("LaBRADOR accepts the zk-norm output", verify(ost2v, owt2));
        statement_free(ost2v);
      }
      statement_free(ost2p); witness_free(owt2);
      lab_proof_free(lpi); lab_params_free(lpp);
    }
  }
  statement_free(ostv);

  // 5. one coordinate of z changed, still short
  pi->z[3] += 1;
  if (zkn_reduce(ostv, ist, pi, pp)) {
    CHECK("changed z_3: verifier accepts (z still short)", 0);
  } else {
    printf("  (expected error below)\n");
    CHECK("changed z_3: new statement is false", !verify(ostv, owt));
    statement_free(ostv);
  }
  pi->z[3] -= 1;

  statement_free(ostp);
  witness_free(owt);
  zkn_proof_free(pi);
out:
  free(sxq);
  polxvec_free(sxl);
  statement_free(ist);
  witness_free(iwt);
  comkey_free();
}

/* 3. average number of restarts ~ M - 1 */
static void test_rejection_rate(void)
{
  statement ist, ost;
  witness iwt, owt;
  zkn_params pp;
  zkn_proof pi;
  size_t k, nruns = 100, tot = 0;
  double avg, expect;

  bare_setup(ist, iwt, 2, 4, 0);
  zkn_params_gen(pp, ist);
  zkn_proof_init(pi, pp);
  for (k = 0; k < nruns; k++) {
    tot += zkn_prove(pi, ost, owt, ist, iwt, pp);
    statement_free(ost);
    witness_free(owt);
  }
  avg = (double)tot / nruns;
  expect = (double)pp->capm - 1;
  CHECK("average restarts ~ M - 1", fabs(avg - expect) < 0.3,
        "(sigma = 1.55*2^%u, M = %.2f: expected ~%.2f, got %.2f)",
        pp->logsd, (double)pp->capm, expect, avg);
  zkn_proof_free(pi);
  statement_free(ist);
  witness_free(iwt);
  comkey_free();
}

/* 4. the verifier's norm check */
static void test_verifier_check(void)
{
  statement ist, ost;
  witness iwt;
  zkn_params pp;
  zkn_proof pi;
  size_t i;
  int64_t big;

  bare_setup(ist, iwt, 2, 4, 0);
  zkn_params_gen(pp, ist);
  zkn_proof_init(pi, pp);
  memset(pi->c, 0, pp->hp->kappa * sizeof(polz));

  memset(pi->z, 0, sizeof(pi->z));
  if (!zkn_reduce(ost, ist, pi, pp)) {
    CHECK("accepts z = 0", 1);
    statement_free(ost);
  } else CHECK("accepts z = 0", 0);

  big = (int64_t)(pp->sd * 10);
  for (i = 0; i < ZKN_PROJ; i++) pi->z[i] = big;
  CHECK("refuses huge z", zkn_reduce(ost, ist, pi, pp) == 1);

  // strict bound: one coordinate exactly at sigma * sqrt(4 lambda)
  memset(pi->z, 0, sizeof(pi->z));
  pi->z[0] = (int32_t)ceill(pp->sd * sqrtl(2 * ZKN_PROJ));
  CHECK("refuses ||z|| >= sigma*sqrt(4 lambda)", zkn_reduce(ost, ist, pi, pp) == 1);

  // overflow: four coordinates at 2^31 - 1. Their squares add up to ~2^64,
  // which wraps around in 64-bit arithmetic; the check must still refuse.
  memset(pi->z, 0, sizeof(pi->z));
  for (i = 0; i < 4; i++) pi->z[i] = INT32_MAX;
  CHECK("refuses z whose squares overflow 64 bits", zkn_reduce(ost, ist, pi, pp) == 1);

  zkn_proof_free(pi);
  statement_free(ist);
  witness_free(iwt);
  comkey_free();
}

/* 6. z must look like D_sigma whatever the witness is (small and zero). */
static void test_z_distribution(void)
{
  statement ist, ost;
  witness iwt, owt;
  zkn_params pp;
  zkn_proof pi;
  size_t k, l, n, w;
  long double sum, var, ratio;
  const char *label[2] = {"small witness", "zero witness"};

  for (w = 0; w < 2; w++) {
    bare_setup(ist, iwt, 2, 4, w == 1);   // same norm bounds -> same sigma
    zkn_params_gen(pp, ist);
    zkn_proof_init(pi, pp);
    sum = 0;
    n = 100;
    for (k = 0; k < n; k++) {
      zkn_prove(pi, ost, owt, ist, iwt, pp);
      for (l = 0; l < ZKN_PROJ; l++)
        sum += (long double)pi->z[l] * pi->z[l];
      statement_free(ost);
      witness_free(owt);
    }
    var = sum / (n * ZKN_PROJ);
    ratio = var / (pp->sd * pp->sd);
    CHECK(label[w], fabsl(ratio - 1) < 0.05,
          ": var(z)/sigma^2 = %.3Lf (%zu proofs)", ratio, n);
    zkn_proof_free(pi);
    statement_free(ist);
    witness_free(iwt);
    comkey_free();
  }
}

int main(void)
{
  printf("Bin_1 challenge ...\n");
  test_bin1();
  printf("\nCompleteness, cheating z, chaining into LaBRADOR ...\n");
  test_complete(1, 8, 2, 1);
  test_complete(3, 6, 2, 1);
  test_complete(2, 16, 3, 0);
  printf("\nRejection rate ...\n");
  test_rejection_rate();
  printf("\nVerifier check ...\n");
  test_verifier_check();
  printf("\nDistribution of z ...\n");
  test_z_distribution();

  printf("\n%s\n", nfails ? "SOME TESTS FAILED" : "ALL TESTS PASSED");
  return nfails ? 1 : 0;
}

#include <math.h>
#include <stdio.h>
#include <string.h>
#include "comkey.h"
#include "labrador.h"
#include "labrador_core.h"
#include "malloc.h"
#include "randombytes.h"
#include "test_proofsystem_setup.h"

/*
  White-box: we include zkagg.c itself (not only zkagg.h), so the tests can
  call the static helper zka_combine to recompute the lifts and check what
  the mask does. That's why the Makefile compiles test_zkagg.c WITHOUT a
  separate zkagg.c.
*/
#include "zkagg.c"

/*
  Tests of zk-agg' (zkagg.c, paper App. B.2):
    1. parameters: kappa = 1, padding r = 26 polys, w = 178 polys
    2. completeness: honest proof accepted, the new witness satisfies the
       prover's AND the verifier's new statement, same hash
    3. shape: +1 vector (w), +4 full equations, +1 commitment equation,
       NO constant-term equations left, all *_nchal counters right
    4. the masks: digits are 0/1, padding is ternary, ct(g_k) = 0, and
       b_k - lift_k is exactly the committed mask g_k (box line 3)
    5. all three kinds of F' are consumed: ordinary, sigma^-1, integer
    6. empty F': still works (4 equations "g_k = b_k" + commitment)
    7. soundness: a false F' equation of each kind -> verifier rejects
    8. tampered proof:
         - ct(b_k) changed, for EACH k -> rejected right away (box line 4)
         - another coefficient of b_k  -> accepted, but the new statement
                                          is false (caught later by f''_k)
         - c changed                   -> accepted, but different hash and
                                          the new statement is false
         - the proof replayed for ANOTHER true statement, by someone who
           knows its secret and reuses the committed w -> accepted, but
           f''_k is false (the hash ties psi, hence b, to the statement)
    9. fresh masks: two proofs of the same statement give different b and c
   10. zero knowledge: the masks' coefficients look uniform mod q
       (fraction below q/4, and a chi-square test on 16 bins). We test g,
       not b: b_k = lift_k + g_k is uniform IF g_k is (test 4 checks the +
       exactly), but on these random statements the lifts already look
       uniform, so b passes even with biased masks (checked: the old biased
       polzvec_uniform call gives chi-square 1923 on g and 13.7 on b).
   11. chaining: the zk-agg' output is accepted by plain LaBRADOR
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

/* ------------------------------------------------------------------ */
/* Helpers                                                              */
/* ------------------------------------------------------------------ */

/* Coefficient i of a CENTERED polz as a plain integer:
   limb0 + 2^14 limb1 + 2^28 limb2 (the top limb carries the sign). */
static int64_t polz_coeff(const polz p, size_t i){
  return (int64_t)p->limbs[0]->c[i] + ((int64_t)p->limbs[1]->c[i] << 14)
       + ((int64_t)p->limbs[2]->c[i] << 28);
}

/* Chi-square test of uniformity mod q: centered values x in (-q/2, q/2]
   are put into NBINS equal bins. */
#define NBINS 16
// chi-square with NBINS-1 = 15 degrees of freedom exceeds 57 with
// probability ~1e-6 (Wilson-Hilferty), so a correct sampler ~never fails
#define CHI2_MAX 57.0

static void hist_add(size_t hist[NBINS], int64_t x){
  int64_t q = ((int64_t)1 << LOGQ) - QOFF;
  size_t bin = (size_t)(((__int128)(x + q/2) * NBINS) / q);
  hist[bin < NBINS ? bin : NBINS-1]++;
}

static double chi2(const size_t hist[NBINS]){
  size_t i, tot = 0;
  double e, d, x = 0;

  for(i=0;i<NBINS;i++) tot += hist[i];
  e = (double) tot / NBINS;
  for(i=0;i<NBINS;i++){
    d = hist[i] - e;
    x += d*d / e;
  }
  return x;
}

/* p += v * X^k (to tamper with a proof). */
static void polz_add_monomial(polz *p, int k, int64_t v){
  polxvec t, m;

  polxvec_init(t, 1, 1);
  polxvec_init(m, 1, 1);
  polzvec_topolxvec(t, p, 0, 1, 1);
  polxvec_monomial(m, 0, k, v);
  polxvec_add(t, t, m);
  polxvec_refresh(t);
  polzvec_frompolxvec(p, t, 0, 1, 1);
  polxvec_free(m);
  polxvec_free(t);
}

/* Append one integer equation "the polynomial at off is an integer"
   (rank 1, so it needs N - 1 challenges, see intcnst_aggregate_add).
   ps_statement_set leaves no room for one, so we rebuild F'. */
static void add_intcnst(statement st, size_t off){
  zqcnstset z;
  size_t i, ns, nsig, ni;

  ns = st->zqcnst->nsparse;
  nsig = st->zqcnst->nsigmam1;
  ni = st->zqcnst->nint;
  zqcnstset_init(z, ns, ns, nsig, nsig, ni + 1);
  for(i=0;i<ns;i++) sparsecnst_copy(z->sparse[i], st->zqcnst->sparse[i]);
  for(i=0;i<nsig;i++) sigmam1cnst_copy(z->sigmam1[i], st->zqcnst->sigmam1[i]);
  for(i=0;i<ni;i++) intcnst_copy(z->intc[i], st->zqcnst->intc[i]);
  z->intc[ni]->off = off;
  z->intc[ni]->rank = 1;
  z->sparse_nchal = st->zqcnst->sparse_nchal;
  z->sigmam1_nchal = st->zqcnst->sigmam1_nchal;
  z->int_nchal = st->zqcnst->int_nchal + N - 1;
  zqcnstset_free(st->zqcnst);
  *st->zqcnst = *z;                  // struct copy: st now owns the new set
}

/* A random input statement with r vectors of len polys (ps_statement_set):
     2*ncnst full equations, ncnst commitments, ncnst ordinary F' equations,
     and one sigma^-1 equation when r > 1.
   intpoly = 1: also make polynomial 0 an integer (only its constant
   coefficient kept) and add the integer equation for it. Needs r != 2,
   because with r = 2 vector 1 is sigma^-1(vector 0). */
static void make_input(statement ist, witness iwt, polxvec sxl, polxvec **sxq,
                       size_t *nn, size_t r, size_t len, size_t ncnst,
                       int intpoly){
  size_t nonce = 0, iwtbits;
  uint8_t seed[16];
  int16_t c0;
  polxvec v;

  randombytes(seed, 16);
  witness_init(iwt, r, r);
  ps_witness_set(iwt, sxl, sxq, nn, &iwtbits, len, seed, &nonce);
  if(intpoly){
    c0 = iwt->s[0][0]->c[0];
    memset(iwt->s[0][0], 0, sizeof(poly));
    iwt->s[0][0]->c[0] = c0;
    polxvec_init_subvec2(v, sxl, 0, 1, 1);    // keep the polx copy in sync
    polxvec_frompolyvec(v, iwt->s[0], 1, 1, 1);
  }
  comkey_init(*nn);
  statement_init(ist, r, r);
  ps_statement_set(ist, iwt, sxl, *sxq, *nn, ncnst, seed, &nonce);
  if(intpoly)
    add_intcnst(ist, 0);
}

static void free_input(statement ist, witness iwt, polxvec sxl, polxvec *sxq){
  free(sxq);
  polxvec_free(sxl);
  statement_free(ist);
  witness_free(iwt);
  comkey_free();
}

/* 3. the shape of the new statement */
static int shape_ok(const statement ist, const statement ost,
                    const zka_params pp){
  return ost->r == ist->r + 1
      && ost->n[ist->r] == pp->hp->wlen
      && ost->normsq[ist->r] == pp->hp->normsq
      && ost->rqcnst->nsparse == ist->rqcnst->nsparse + LIFTS
      && ost->rqcnst->sparse_nchal == ist->rqcnst->sparse_nchal + LIFTS
      && ost->rqcnst->ncom == ist->rqcnst->ncom + 1
      && ost->rqcnst->com_nchal == ist->rqcnst->com_nchal + pp->hp->kappa
      && ost->zqcnst->nsparse == 0 && ost->zqcnst->nsigmam1 == 0
      && ost->zqcnst->nint == 0 && ost->zqcnst->sparse_nchal == 0
      && ost->zqcnst->sigmam1_nchal == 0 && ost->zqcnst->int_nchal == 0
      && memcmp(ost->h, ist->h, 16) != 0;   // the module moved the hash on
}

/* 4a. w = (digits of g_1..g_4 || r): digits 0/1, padding ternary, and the
   constant term of every mask is 0, i.e. all its digits have coefficient 0
   equal to 0 (0 in two's complement is all zero bits). */
static int masks_ok(const witness owt, const zka_params pp){
  const poly *w = owt->s[owt->r - 1];
  size_t i, j;

  for(i=0;i<pp->glen;i++){
    if(w[i]->c[0] != 0) return 0;            // ct(g_k) = 0
    for(j=0;j<N;j++)
      if(w[i]->c[j] != 0 && w[i]->c[j] != 1) return 0;
  }
  for(i=pp->glen;i<pp->hp->wlen;i++)
    for(j=0;j<N;j++)
      if(w[i]->c[j] < -1 || w[i]->c[j] > 1) return 0;
  return 1;
}

/* 4b. Recompute lift_k exactly as zka_prove does, and check that
   b_k - lift_k is the mask g_k rebuilt from the committed digits.
   If cnt != NULL, also count the mask coefficients with |x| < q/4, and put
   the non-constant coefficients of g_k into the histogram hg. */
static int mask_is_committed(const statement ist, const polxvec sxl,
                             const polxvec *sxq, const zka_proof pi,
                             const witness owt, const zka_params pp,
                             size_t cnt[2], size_t hg[NBINS]){
  sparsecnst zqagg[LIFTS];
  uint8_t h[16];
  polxvec liftx, bx;
  polz gz;
  const poly *w = owt->s[owt->r - 1];
  size_t k, i, j;
  int64_t x, g;
  int ok = 1;

  memcpy(h, ist->h, 16);                        // same hash as zka_prove:
  update_hash_polz(h, pi->c, pp->hp->kappa);    // ist->h, then c
  zka_combine(zqagg, ist, pp, h);
  polxvec_init(liftx, 1, 1);
  polxvec_init(bx, 1, 1);
  for(k=0;k<LIFTS;k++){
    sparsecnst_eval(liftx, zqagg[k], sxq, sxl);         // lift_k
    polzvec_topolxvec(bx, &pi->b[k], 0, 1, 1);
    polxvec_sub(bx, bx, liftx);                         // b_k - lift_k
    polxvec_refresh(bx);
    polzvec_frompolxvec(&gz, bx, 0, 1, 1);
    polz_center(gz);
    for(i=0;i<N;i++){
      x = polz_coeff(gz, i);
      g = 0;                                            // rebuild g_k from
      for(j=0;j<LOGQ-1;j++)                             // its digits
        g += (int64_t) w[k*LOGQ + j]->c[i] << j;
      g -= (int64_t) w[k*LOGQ + LOGQ-1]->c[i] << (LOGQ-1);
      if(x != g) ok = 0;
      if(cnt && i > 0){
        cnt[0]++;
        if(llabs(x) < (1LL << (LOGQ-2))) cnt[1]++;
        hist_add(hg, x);
      }
    }
    sparsecnst_free(zqagg[k]);
  }
  polxvec_free(bx);
  polxvec_free(liftx);
  return ok;
}

/* LaBRADOR (one step) on a zk-agg' output: prove + reduce + verify. */
static int labrador_accepts(const statement ostp, const statement ostv,
                            const witness owt){
  size_t pibits, owtbits;
  lab_params lpp;
  lab_proof lpi;
  statement ost2p, ost2v;
  witness owt2;
  int ok;

  if(lab_params_gen(lpp, &pibits, &owtbits, ostv, 0, 0, 0, 1, 1, JL_L2_SLACK))
    return 0;
  ldr_prove(lpi, ost2p, owt2, ostp, owt, lpp);
  ok = !ldr_reduce(ost2v, ostv, lpi, lpp);
  if(ok){
    ok = verify(ost2v, owt2);
    statement_free(ost2v);
  }
  statement_free(ost2p);
  witness_free(owt2);
  lab_proof_free(lpi);
  lab_params_free(lpp);
  return ok;
}

/* ------------------------------------------------------------------ */
/* Tests                                                                */
/* ------------------------------------------------------------------ */

/* 1. parameters */
static void test_params(void)
{
  statement ist;
  witness iwt;
  polxvec sxl, *sxq;
  size_t nn;
  zka_params pp;

  make_input(ist, iwt, sxl, &sxq, &nn, 1, 8, 1, 0);
  CHECK("parameters found", !zka_params_gen(pp, ist));
  CHECK("kappa = 1, padding r = 26 polys, w = 152 + 26 = 178 polys",
        pp->hp->kappa == 1 && pp->hp->rlen == 26 && pp->glen == 152 &&
        pp->hp->wlen == 178, "(kappa = %zu, rlen = %zu, wlen = %zu)",
        pp->hp->kappa, pp->hp->rlen, pp->hp->wlen);
  CHECK("nn_in = length of the input secret", pp->nn_in == nn);
  free_input(ist, iwt, sxl, sxq);
}

/* 2, 3, 4, 5, 8, 9, 11 on one random statement. */
static void test_complete(size_t r, size_t len, size_t ncnst, int intpoly,
                          int chain)
{
  statement ist, ostp, ostv, ost2p, ost2v;
  witness iwt, owt, owt2;
  polxvec sxl, *sxq;
  size_t nn;
  zka_params pp;
  zka_proof pi, pi2;
  polz b0, c0;

  make_input(ist, iwt, sxl, &sxq, &nn, r, len, ncnst, intpoly);
  printf("  [r=%zu len=%zu: %zu full eqs, F' = %zu ordinary + %zu sigma^-1 + %zu integer]\n",
         r, len, ist->rqcnst->nsparse, ist->zqcnst->nsparse,
         ist->zqcnst->nsigmam1, ist->zqcnst->nint);
  CHECK("input statement verifies", verify(ist, iwt));
  if(zka_params_gen(pp, ist)){
    CHECK("parameters found", 0);
    goto out;
  }

  // 2. completeness
  zka_proof_init(pi, pp);
  zka_prove(pi, ostp, owt, ist, iwt, pp);
  if(zka_reduce(ostv, ist, pi, pp)){
    CHECK("honest proof accepted", 0);
    statement_free(ostp); witness_free(owt); zka_proof_free(pi);
    goto out;
  }
  CHECK("honest proof accepted, both new statements hold",
        zk_check_outputs(ostp, ostv, owt));

  // 3. shape
  CHECK("shape: +1 vector, +4 full eqs, +1 commitment eq, F' empty",
        shape_ok(ist, ostv, pp));

  // 4. the masks
  CHECK("masks: digits 0/1, padding ternary, ct(g_k) = 0", masks_ok(owt, pp));
  CHECK("b_k - lift_k = the committed mask g_k",
        mask_is_committed(ist, sxl, sxq, pi, owt, pp, NULL, NULL));

  // 11. chaining into LaBRADOR
  if(chain)
    CHECK("LaBRADOR accepts the zk-agg' output", labrador_accepts(ostp, ostv, owt));
  statement_free(ostv);

  // 8a. constant term of b_k changed -> rejected (box line 4). Every k on
  // its own: a verifier that only looked at b_1 would pass the other three.
  {
    int all = 1;
    size_t k;
    for(k=0;k<LIFTS;k++){
      memcpy(b0, pi->b[k], sizeof(polz));
      polz_add_monomial(&pi->b[k], 0, 1);
      if(zka_reduce(ostv, ist, pi, pp) != 1){ all = 0; statement_free(ostv); }
      memcpy(pi->b[k], b0, sizeof(polz));
    }
    CHECK("changed ct(b_k), each k = 1..4 on its own: rejected", all);
  }

  // 8b. another coefficient of b_1 changed -> accepted, statement false
  polz_add_monomial(&pi->b[0], 5, 1);
  if(zka_reduce(ostv, ist, pi, pp)){
    CHECK("changed coefficient 5 of b_1: accepted (ct still 0)", 0);
  } else {
    printf("  (expected error below)\n");
    CHECK("changed coefficient 5 of b_1: new statement is false", !verify(ostv, owt));
    statement_free(ostv);
  }
  memcpy(pi->b[0], b0, sizeof(polz));

  // 8c. commitment changed -> accepted, but other psi's and a false statement
  memcpy(c0, pi->c[0], sizeof(polz));
  polz_add_monomial(&pi->c[0], 0, 1);
  if(zka_reduce(ostv, ist, pi, pp)){
    CHECK("changed c: accepted", 0);
  } else {
    printf("  (expected error below)\n");
    CHECK("changed c: different hash, new statement is false",
          memcmp(ostv->h, ostp->h, 16) != 0 && !verify(ostv, owt));
    statement_free(ostv);
  }
  memcpy(pi->c[0], c0, sizeof(polz));

  // 8d. replay: the same proof for ANOTHER true statement ist2 of the same
  // shape, by someone who knows its secret iwt2 and reuses the committed w.
  // The new witness (iwt2 || w) satisfies F of ist2 and A*w = c, so the only
  // thing that can fail is f''_k: the psi's come from ist2's hash, and
  // b_k = lift_k(ist) + g_k doesn't fit ist2's mixes.
  {
    statement ist2, ostr;
    witness iwt2, owtr;
    polxvec sxl2, *sxq2;
    size_t nn2;
    poly *wr;

    make_input(ist2, iwt2, sxl2, &sxq2, &nn2, r, len, ncnst, intpoly);
    if(nn2 != nn || zka_reduce(ostr, ist2, pi, pp)){
      CHECK("replayed for another statement: accepted (ct(b_k) is still 0)", 0);
    } else {
      wr = zk_witness_extend(owtr, iwt2, pp->hp->wlen);
      polyvec_copy(wr, owt->s[owt->r - 1], 1, 1, pp->hp->wlen);
      printf("  (expected error below)\n");
      CHECK("replayed for another statement: other hash, f''_k false",
            memcmp(ostr->h, ostp->h, 16) != 0 && !verify(ostr, owtr));
      witness_free(owtr);
      statement_free(ostr);
    }
    free(sxq2);                 // not free_input: the global comkey stays
    polxvec_free(sxl2);
    statement_free(ist2);
    witness_free(iwt2);
  }

  // 9. fresh masks: a second proof of the same statement is different
  zka_proof_init(pi2, pp);
  zka_prove(pi2, ost2p, owt2, ist, iwt, pp);
  CHECK("second proof: fresh masks (different c and b)",
        memcmp(pi->c[0], pi2->c[0], sizeof(polz)) != 0 &&
        memcmp(pi->b[0], pi2->b[0], sizeof(polz)) != 0);
  if(!zka_reduce(ost2v, ist, pi2, pp)){
    CHECK("second proof accepted too", zk_check_outputs(ost2p, ost2v, owt2));
    statement_free(ost2v);
  } else CHECK("second proof accepted too", 0);
  statement_free(ost2p);
  witness_free(owt2);
  zka_proof_free(pi2);

  statement_free(ostp);
  witness_free(owt);
  zka_proof_free(pi);
out:
  free_input(ist, iwt, sxl, sxq);
}

/* 6. no F' at all: r = 1 and no equations */
static void test_empty(void)
{
  statement ist, ostp, ostv;
  witness iwt, owt;
  polxvec sxl, *sxq;
  size_t nn;
  zka_params pp;
  zka_proof pi;

  make_input(ist, iwt, sxl, &sxq, &nn, 1, 4, 0, 0);
  zka_params_gen(pp, ist);
  zka_proof_init(pi, pp);
  zka_prove(pi, ostp, owt, ist, iwt, pp);
  if(!zka_reduce(ostv, ist, pi, pp)){
    CHECK("empty F': accepted, both new statements hold",
          zk_check_outputs(ostp, ostv, owt) && shape_ok(ist, ostv, pp));
    statement_free(ostv);
  } else CHECK("empty F': accepted", 0);
  statement_free(ostp);
  witness_free(owt);
  zka_proof_free(pi);
  free_input(ist, iwt, sxl, sxq);
}

/* 7. a false F' equation of each kind -> the honest algorithm's proof is
   rejected (ct(b_k) = mix of the errors != 0, except with prob ~2^-128). */
static void test_false(int kind)
{
  statement ist, ostp, ostv;
  witness iwt, owt;
  polxvec sxl, *sxq, one;
  size_t nn;
  zka_params pp;
  zka_proof pi;
  const char *name[3] = {"false ordinary F' equation: rejected",
                         "false sigma^-1 equation: rejected",
                         "false integer equation: rejected"};

  if(kind == 0){         // right side of F' equation 0 shifted by 1
    make_input(ist, iwt, sxl, &sxq, &nn, 1, 8, 2, 0);
    polxvec_init(one, 1, 1);
    polxvec_monomial(one, 0, 0, 1);
    polxvec_add(ist->zqcnst->sparse[0]->b, ist->zqcnst->sparse[0]->b, one);
    polxvec_free(one);
  } else if(kind == 1){  // only a sigma^-1 equation; break s2 = sigma^-1(s1)
    make_input(ist, iwt, sxl, &sxq, &nn, 2, 4, 0, 0);
    iwt->s[1][0]->c[3] = (iwt->s[1][0]->c[3] == 0) ? 1 : 0;
  } else {               // integer equation on a polynomial that isn't one
    make_input(ist, iwt, sxl, &sxq, &nn, 1, 8, 1, 0);
    add_intcnst(ist, 0);
  }
  printf("  (expected error below)\n");
  CHECK("input statement is false", !verify(ist, iwt));
  zka_params_gen(pp, ist);
  zka_proof_init(pi, pp);
  zka_prove(pi, ostp, owt, ist, iwt, pp);
  if(zka_reduce(ostv, ist, pi, pp) == 1){
    CHECK(name[kind], 1);
  } else {
    CHECK(name[kind], 0);
    statement_free(ostv);
  }
  statement_free(ostp);
  witness_free(owt);
  zka_proof_free(pi);
  free_input(ist, iwt, sxl, sxq);
}

/* 10. zero knowledge: the 255 non-constant coefficients of each mask must be
   uniform mod q, so b_k = lift_k + g_k is uniform whatever the lift is.
   Check: about half of them are below q/4 in absolute value. */
static void test_mask_distribution(void)
{
  statement ist, ostp, ostv;
  witness iwt, owt;
  polxvec sxl, *sxq;
  size_t nn, k, cnt[2] = {0, 0}, hg[NBINS] = {0};
  zka_params pp;
  zka_proof pi;
  double frac;
  int ok = 1;

  make_input(ist, iwt, sxl, &sxq, &nn, 1, 8, 2, 0);
  zka_params_gen(pp, ist);
  zka_proof_init(pi, pp);
  for(k=0;k<10;k++){
    zka_prove(pi, ostp, owt, ist, iwt, pp);
    ok &= mask_is_committed(ist, sxl, sxq, pi, owt, pp, cnt, hg);
    if(!zka_reduce(ostv, ist, pi, pp)) statement_free(ostv);
    else ok = 0;
    statement_free(ostp);
    witness_free(owt);
  }
  frac = (double)cnt[1] / cnt[0];
  CHECK("mask coefficients uniform mod q", ok && fabs(frac - 0.5) < 0.03,
        "(fraction below q/4: %.3f, expected 0.5, %zu coefficients)",
        frac, cnt[0]);
  CHECK("masks g_k: chi-square, 16 bins", ok && chi2(hg) < CHI2_MAX,
        "(%.1f, must be < %.0f)", chi2(hg), CHI2_MAX);
  zka_proof_free(pi);
  free_input(ist, iwt, sxl, sxq);
}

int main(void)
{
  printf("Parameters ...\n");
  test_params();
  printf("\nCompleteness, shape, masks, tampering, chaining into LaBRADOR ...\n");
  test_complete(1, 8, 2, 0, 1);   // ordinary F' only
  test_complete(3, 6, 2, 0, 1);   // + one sigma^-1 equation
  test_complete(3, 6, 2, 1, 0);   // + one integer equation: all three kinds
  printf("\nEmpty F' ...\n");
  test_empty();
  printf("\nSoundness: false F' equations ...\n");
  test_false(0);
  test_false(1);
  test_false(2);
  printf("\nZero knowledge: the masks ...\n");
  test_mask_distribution();

  printf("\n%s\n", nfails ? "SOME TESTS FAILED" : "ALL TESTS PASSED");
  return nfails ? 1 : 0;
}

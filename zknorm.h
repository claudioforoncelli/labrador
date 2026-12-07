#ifndef ZKNORM_H
#define ZKNORM_H

/*
  =============================================================================
  zknorm.h -- zk-norm (Pi_zk-norm), the zero-knowledge norm check
  Faonio-Tong, ePrint 2026/1822, Fig. 8 and Eq. (5)
  =============================================================================

  In one sentence: the prover shows the secret s is short by sending a
  random projection of it (z = Pi*s + y), hidden behind a Gaussian mask y,
  and turns "z was computed correctly" into 256 constant-term equations
  for the next module (zk-agg').

  The story, in five steps:
    1. Pick a mask y: 256 Gaussian integers (not uniform, so that z can
       be short and still hide s).
    2. Seal y in a commitment c_y (the same "envelope" as zk-agg').
    3. Random numbers: the projection matrix Pi (entries -1, 0, 1), taken
       from the hash AFTER c_y.
    4. Send z = Pi*s + y. If z could leak s, throw it away and restart from
       step 1 (rejection sampling). The verifier checks that z is short.
    5. Write the new equations: for each of the 256 coordinates,
       "<row l of Pi, s> + y_l = z_l", which only says something about the
       constant term (it is an equation between integers).

  How it fits with the other modules:
    zk-norm  ->  zk-agg'  ->  ...  ->  LaBRADOR
    zk-norm ADDS 256 constant-term equations (F');
    zk-agg' then CONSUMES all constant-term equations.

  Same interface as zkagg.h (and as ldr_prove / ldr_reduce):
    zkn_prove (pi, ost, owt, ist, iwt, pp)   prover: proof + new statement
                                                     + new witness
    zkn_reduce(ost, ist, pi, pp)             verifier: new statement from
                                                     the proof alone
  Shared helpers from zk_common.h: zk_statement_extend, zk_witness_extend,
  zk_hcom_params_gen, zk_hcom_commit, zk_hcom_addcheck, zk_check_outputs.
  Transcript rule: every message goes into ost->h (update_hash_polz) before
  any challenge that comes after it.
*/

#include <stddef.h>
#include <stdint.h>
#include "data.h"
#include "polz.h"
#include "proofsystem.h"
#include "aesctr.h"
#include "zk_common.h"

#define ZKN_PROJ      256          // 2*lambda_1: size of the projection (as in LaBRADOR's JL)
#define ZKN_NPOL      (ZKN_PROJ/N) // polynomials needed to hold 256 integers (1 for N = 256)
#define ZKN_GAMMA     16           // sigma >= 16 * ||Pi*s||: gives M ~ 2.4 or less
#define ZKN_TAILBND   14           // |y_l| < 14 * sigma with overwhelming probability
#define ZKN_TAILBITS  6            // so y fits in logsd + 6 binary digits (14*1.55 < 2^5, +1 sign)
#define ZKN_MAXTRIES  1000         // give up after this many rejections (never happens)

/*
  Parameters. Both sides compute them from the input statement with
  zkn_params_gen, so they always agree.
*/
typedef struct {
  size_t nn_in;          // length of the input secret (all vectors, in polys)
  unsigned int logsd;    // sigma = 1.55 * 2^logsd   (the Gaussian sampler's form)
  long double sd;        // sigma
  long double capm;      // M = repetition rate of the rejection sampling
  size_t ybits;          // binary digits per coefficient of y  (= logsd + 6)
  size_t ylen;           // digit polynomials of y              (= ybits * ZKN_NPOL)
  zk_hcom_params hp;     // the commitment c_y to (digits of y || r)
} zkn_params[1];

/* What the prover sends: c_y, then z. */
typedef struct {
  polz *c;               // c_y: hp->kappa polynomials                [box: --- c_y --->]
  int32_t z[ZKN_PROJ];   // z = Pi*s + y: 256 integers                [box: --- z --->]
} zkn_proof[1];

/* Picks sigma from the norm bounds of ist. Returns 0 on success. */
int  zkn_params_gen(zkn_params pp, const statement ist);

void zkn_proof_init(zkn_proof pi, const zkn_params pp);
void zkn_proof_free(zkn_proof pi);

/*
  Prover. Fills pi, and builds ost (new statement) and owt (new witness =
  old secret + digits of y + r). Returns the number of rejections
  (restarts) it needed; 0 most of the time. Returns SIZE_MAX if no z was
  accepted after ZKN_MAXTRIES tries (never happens in practice), or if
  Pi*s is absurdly long (iwt breaks the norm bounds of ist); then nothing
  is sent and ost, owt are not allocated. Callers must check for SIZE_MAX.
*/
size_t zkn_prove(zkn_proof pi, statement ost, witness owt,
                 const statement ist, const witness iwt, const zkn_params pp);

/*
  Verifier. Returns 0 = accept (ost is filled), 1 = reject (ost is not
  allocated, nothing to free).
*/
int zkn_reduce(statement ost, const statement ist, const zkn_proof pi,
               const zkn_params pp);

/*
  The prover's rejection step, Rej(z, v, sigma, M) with v = Pi*s: returns
  1 = throw z away, 0 = keep it (probability min(1, exp(E)/M), with
  E = (-2<z,v> + ||v||^2) / (2 sigma^2)), -1 = sums too large (Pi*s far
  outside the norm bound). Exported for test_zknorm.
*/
int zkn_is_rejected(aes128ctr_ctx *rng, const int32_t z[ZKN_PROJ],
                    const int32_t v[ZKN_PROJ], const zkn_params pp);

#endif

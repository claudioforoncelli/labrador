#ifndef ZKAGG_H
#define ZKAGG_H

/*
  =============================================================================
  zkagg.h -- zk-agg': zero-knowledge aggregation of the constant-term equations
  =============================================================================

  Paper: Faonio-Tong, ePrint 2026/1822, Section 7.4 and Appendix B.2
  (the box "RoK Pi_zk-agg' from R-hat to R-hat").

  WHAT PROBLEM IT SOLVES
  ----------------------
  A statement has two kinds of equations: full ones (F, all 256
  coefficients must match) and constant-term ones (F', only coefficient 0
  must match). LaBRADOR wants full equations only. Its own step (Pi_agg',
  labrador.c) combines F' with random numbers and sends the "lifts": the
  full value of each combination. Those lifts are computed from the secret,
  so they leak it. zk-agg' adds a random mask to each lift.

  THE PROTOCOL (step numbers are used in zkagg.c)
  -----------------------------------------------
    Prover (knows the secret s)                       Verifier
    1. pick masks g_1..g_4 (LIFTS = 4):
       constant term 0, other coefficients random
    2. new witness vector w = (digits of g || r),
       c = Com(w)                     --- c --->      hash c
    3. challenges psi from the hash; combine F'       same psi, same
       into 4 equations                                4 combinations
    4. lift_k = left side - right side of
       combination k (a full polynomial)
       b_k = lift_k + g_k             --- b --->      check ct(b_k) = 0
                                                      hash b
    5. both build the new statement:
         - old witness vectors + w
         - old full equations F (copied)
         - 4 new full equations:
             left_k(s) + <gadget, digits of g_k> = right_k + b_k
         - the commitment equation Com(w) = c
         - NO constant-term equations left

  Why nothing leaks: g_k is random, so lift_k + g_k is a one-time pad on
  the lift (paper, Lemma 16); c is a hiding commitment.
  Why a cheater is caught: if an F' equation is false, the constant term
  of a combination is 0 only by luck (paper, Lemma 17). In this library
  the challenges are 32-bit numbers, so each combination fails a cheater
  except with probability about 2^-32, and 4 of them give about 2^-128.

  Interface: the common one described in zk_common.h.
  zka_reduce returns 0 = accept, 1 = reject (and then ost is not allocated).
*/

#include <stddef.h>
#include "zk_common.h"

// Parameters: computed once from the input statement (zka_params_gen).
typedef struct {
  size_t nn_in;          // total length of the input witness (polynomials)
  size_t glen;           // polynomials of digits of the 4 masks = LIFTS * LOGQ
  zk_hcom_params hp;     // parameters of the hiding commitment to (digits || r)
} zka_params[1];

// The proof: what the prover sends.
typedef struct {
  polz *c;               // commitment to the masks (hp->kappa polynomials)
  polz b[LIFTS];         // the masked lifts b_k = lift_k + g_k
} zka_proof[1];

int  zka_params_gen(zka_params pp, const statement ist);   // 0 = ok
void zka_proof_init(zka_proof pi, const zka_params pp);    // allocate the proof
void zka_proof_free(zka_proof pi);

// PROVER: from (ist, iwt) produce the proof pi, the new statement ost and
// the new witness owt.
void zka_prove(zka_proof pi, statement ost, witness owt,
               const statement ist, const witness iwt, const zka_params pp);

// VERIFIER: from (ist, pi) compute the new statement ost. 0 = accept.
int  zka_reduce(statement ost, const statement ist, const zka_proof pi,
                const zka_params pp);

#endif

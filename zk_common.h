#ifndef ZK_COMMON_H
#define ZK_COMMON_H

/*
  =============================================================================
  zk_common.h -- the shared toolbox of the ZK layer
  =============================================================================

  Used by zkagg.c (Claudio) and zknorm.c (Maxime). Paper: Faonio-Tong,
  "Non-Malleable Reductions of Knowledge", ePrint 2026/1822, Section 7.

  WHY THIS FILE EXISTS
  --------------------
  zk-norm and zk-agg' hide different things, but both do the same chores:
    1. add a vector of masks to the secret (the witness),
    2. seal it with a hiding commitment before any challenge,
    3. write equations that use the masks,
    4. output a new statement and a new witness.
  Writing these chores once guarantees that the output of one module is a
  valid input for the next one.

  ---------------------------------------------------------------------------
  1. The data: we reuse the library's `statement` and `witness`
  ---------------------------------------------------------------------------
  The paper's relation R-hat says which (public statement, secret witness)
  pairs are valid. The library already has types for both (proofsystem.h):

    paper                          code
    F   (full equations)           st->rqcnst->sparse[]   all 256 coefficients must match
    F'  (constant-term equations)  st->zqcnst             only coefficient 0 must match
    commitments c = Com(w)         st->rqcnst->com[]      one "comcnst" per commitment
    norm bounds (shortness)        st->normsq[i]          squared l2 norm, one per vector
    the secret vectors s_1..s_r    wt->s[0..r-1]          ONE block of memory, see below
    transcript (Fiat-Shamir)       st->h                  16 bytes

  The secret vectors live one after the other in a single block of memory:

     wt->s[0]          wt->s[1]            wt->s[2]
     [ vector 0 ...   ][ vector 1 ...     ][ vector 2 ... ]
     position 0        position n[0]       position n[0]+n[1]

  Equations refer to a piece of the secret by its POSITION in this block.

  Rules every module follows:
    - Only APPEND new witness vectors at the end; never move or change old ones.
    - Copy the old equations unchanged, except those the module consumes
      (zk-agg' consumes all of F').
    - When you add an equation, increase the matching *_nchal counter
      (by 1 for our equations). The aggregation steps read these counters
      to know how many random challenges to draw; a missing +1 means the
      equation is silently ignored.
    - All commitments use the single global key `comkey` (comkey.c).

  ---------------------------------------------------------------------------
  2. One module = one prove/reduce pair (paper: Definition 3)
  ---------------------------------------------------------------------------
    int  xxx_params_gen(xxx_params pp, const statement ist);   // 0 = ok
    void xxx_proof_init(xxx_proof pi, const xxx_params pp);
    void xxx_proof_free(xxx_proof pi);
    void xxx_prove (xxx_proof pi, statement ost, witness owt,      // PROVER
                    const statement ist, const witness iwt,
                    const xxx_params pp);
    int  xxx_reduce(statement ost, const statement ist,           // VERIFIER
                    const xxx_proof pi, const xxx_params pp);     // 0 = accept
  "i" = input, "o" = output, "st" = statement, "wt" = witness.
  The prover gets the secret (iwt) and produces a proof pi plus the new
  statement and new secret. The verifier only gets the proof and computes
  the new statement by itself. Both new statements must be identical.
  The caller frees ost and owt (statement_free, witness_free). When reduce
  rejects, it leaves nothing allocated in ost.

  ---------------------------------------------------------------------------
  3. The transcript rule (paper: Definition 5, Fiat-Shamir)
  ---------------------------------------------------------------------------
  h is a 16-byte fingerprint of everything sent so far.
    - zk_statement_extend copies ist->h into ost->h: work on ost->h.
    - update_hash_polz(h, message, len) puts a message INTO h.
    - sample_chalz / sample_chalx_* take random challenges OUT of h
      (and change h, so the next challenges are different).
    - Always hash a message BEFORE taking the challenge that follows it.
    - Prover and verifier must make exactly the same calls in the same
      order, so they end with the same ost->h (every test checks this).
*/

#include <stddef.h>
#include <stdint.h>
#include "poly.h"
#include "polx.h"
#include "polz.h"
#include "constraints.h"
#include "proofsystem.h"

#define ZK_LAMBDA 128   // statistical security parameter (used for hiding)

/*
  ---------------------------------------------------------------------------
  4. Extending a statement / witness with one new vector
  ---------------------------------------------------------------------------
  Paper: every RoK box ends with "return" a new statement and a new witness,
  which are the old ones plus a bit more (e.g. Fig. 8: new vector at
  positions I_y, F' extended, new norm bound beta').
*/

// Describes what the module adds. Filled by the module, read by
// zk_statement_extend.
typedef struct {
  size_t len;          // length of the new witness vector (in polynomials)
  uint64_t normsq;     // squared l2-norm bound of the new vector
  normtype normty;     // how the norm is checked; we use L2APPROX
  size_t add_rqsparse; // room to reserve for new FULL equations
  size_t add_rqcom;    // room to reserve for new COMMITMENT equations
  size_t add_zqsparse; // room to reserve for new CONSTANT-TERM equations
  int drop_zq;         // 1 = do not copy the input constant-term equations
                       //     (zk-agg' uses this: its output has F' = empty)
} zk_ext;

/*
  ost = a copy of ist, with one new witness vector at the end and room for
  the new equations. Also copies the hash: ost->h = ist->h.

  The caller then APPENDS its new equations by increasing the count:
      sparsecnst_init(ost->rqcnst->sparse[ost->rqcnst->nsparse], 1);
      ... fill it ...
      ost->rqcnst->nsparse++;  ost->rqcnst->sparse_nchal += 1;
  (same for ost->zqcnst->sparse; for commitments use zk_hcom_addcheck).
  Reserved slots that are never filled are never freed, so a module that
  stops halfway (e.g. a rejecting verifier) can still free ost safely.

  Returns the POSITION where the new vector starts in the witness block
  (= sum of the old lengths). Use it as the offset in new equations.
*/
size_t zk_statement_extend(statement ost, const statement ist,
                           const zk_ext *e);

/*
  owt = a copy of iwt followed by a new vector of `len` polynomials
  (left uninitialised: the module writes its masks into it).
  Returns a pointer to the new vector.
*/
poly *zk_witness_extend(witness owt, const witness iwt, size_t len);

/*
  ---------------------------------------------------------------------------
  5. Hiding commitment  c = Com(m || r)   (paper: Lemma 32, Definition 1)
  ---------------------------------------------------------------------------
  A commitment is a sealed envelope: c = A * w, with A a public random
  matrix (the global comkey).
    - BINDING: opening c in two ways would solve Module-SIS (Definition 1),
      for every w within the norm a cheating prover can get away with
      (the approximate norm check allows JL_L2_SLACK times the bound).
    - HIDING: only if w contains enough random padding r. Lemma 32: with r
      made of n_r polynomials with coefficients in {-1,0,1},
          n_r > (kappa * log q + 2*lambda/N) / log2(3)
      makes c look uniformly random.
  m = the message (the binary digits of the masks), r = the padding.
  The committed vector w = (m || r) is exactly the new witness vector of
  section 4, so the commitment equation can be checked by verify().
  (For zk-agg' the paper uses the double commitment DCom*, Section 7.1;
   we use this simpler one: a choice to confirm with the professor.)
*/
typedef struct {
  size_t msglen;       // polynomials in the message m
  size_t rlen;         // polynomials in the random padding r
  size_t wlen;         // msglen + rlen = length of the committed vector w
  size_t kappa;        // size of the commitment c (in polynomials)
  uint64_t normsq;     // squared l2-norm bound of w = (m || r)
} zk_hcom_params[1];

/*
  Chooses kappa (smallest size that is binding, checked with sis_secure)
  and rlen (enough padding to hide, Lemma 32).
  msgnormsq = squared l2-norm bound of m. Returns 0 on success.
*/
int  zk_hcom_params_gen(zk_hcom_params hp, size_t msglen, uint64_t msgnormsq);

/*
  w has hp->wlen polynomials; the caller already wrote m into
  w[0 .. msglen-1]. This samples the padding r into w[msglen .. wlen-1]
  and writes the commitment c = Com(w) (hp->kappa polynomials).
  PROVER only.
*/
void zk_hcom_commit(polz *c, poly *w, const zk_hcom_params hp,
                    const uint8_t seed[16], uint64_t nonce);

/*
  Appends to st the equation   Com(witness[pos .. pos+wlen-1]) = c
  and adds kappa to st->rqcnst->com_nchal (it is kappa linear equations).
  Without it, nothing would force the prover's future secret to contain
  the masks it sealed. Paper, Sec. 7.3: "the last kappa_1 functions f'_k
  encode the equation c_y = Com(ck_B, y)". PROVER and VERIFIER both call it.
*/
void zk_hcom_addcheck(statement st, const polz *c, const zk_hcom_params hp,
                      size_t pos);

/*
  ---------------------------------------------------------------------------
  6. Masks as binary digits (paper: Split_b with b = 2, Section 7.2)
  ---------------------------------------------------------------------------
  Masks can be large numbers, but the witness must stay short. So a mask x
  is stored as t binary digits (0/1), made by the library's polzvec_bindec
  in two's complement:
        x = 1*x_0 + 2*x_1 + 4*x_2 + ... + 2^(t-2)*x_{t-2} - 2^(t-1)*x_{t-1}
  zk_gadget fills phi (t polynomials) with the weights
        (1, 2, 4, ..., 2^(t-2), -2^(t-1))
  so that <phi, digits> rebuilds x inside a linear equation.
  (The paper's Split_b uses balanced digits; this is the same idea with
   the convention the library uses.)
*/
void zk_gadget(polxvec phi, size_t t);

/*
  ---------------------------------------------------------------------------
  7. Test helper (paper: Definition 6, completeness)
  ---------------------------------------------------------------------------
  After one prove/reduce pair, checks that:
    - the new witness satisfies the PROVER's new statement,
    - the new witness satisfies the VERIFIER's new statement,
    - both statements have the same hash h.
  Prints what failed. Returns 1 if everything is fine.
*/
int zk_check_outputs(const statement ostp, const statement ostv,
                     const witness owt);

#endif

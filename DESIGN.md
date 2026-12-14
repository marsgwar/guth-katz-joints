# Guth–Katz joints theorem — Lean formalization design

Date: Dec 14, 2026. Status: design only, nothing built.
Audit basis: no complete Lean formalization found Dec 14, 2026 (GitHub code/repo
search, Palomar). Absence of evidence, not proof none exists.

## Target statement

Phase 1 (core): indexed family of N lines in R^3, any finite set J of joints,
explicit bound |J|^2 <= C * N^3 for an explicit constant C (integer form, no
real powers in the headline). Equivalent O(N^{3/2}) form as corollary.

Phase 2 (fidelity): restate for a Finset of affine lines
(AffineSubspace R (Fin 3 -> R), direction finrank 1), joints defined
geometrically. Phase 3 (stretch): general dimension d, arbitrary field of
characteristic 0, then arbitrary field (needs Hasse derivatives or the
Kaplan–Sharir–Shustin fix; do not promise).

## Key design choices

1. **Indexed lines, not geometric lines.** A line is a structure
   `ParamLine { pt dir : Fin 3 -> R, dir_ne : dir != 0 }`, carrier
   `{p | exists t, p = pt + t • dir}`. A family is `Fin N -> ParamLine`.
   Duplicates allowed; bound only gets stronger. This avoids quotienting by
   reparametrization and most AffineSubspace API. Phase 2 bridges to
   geometric lines by choosing a parametrization per line.

2. **Joint via determinant.** `IsJoint L p := exists i j k, i != j /\ i != k
   /\ j != k /\ p ∈ carrier (L i) /\ ... /\ Matrix.det (Matrix.of ![dir i,
   dir j, dir k]) != 0`. Determinant, not LinearIndependent, because the
   gradient step is then one matrix-injectivity lemma:
   transpose mulVec gradient = 0 and det != 0 gives gradient = 0.

3. **Finite joint set as hypothesis.** Main induction is over N with an
   arbitrary Finset J of joints. Removing a line: J' = points of J still
   joints for the smaller family. This avoids proving the full joint set is
   finite inside the induction. Finiteness of all joints is a separate
   corollary (union over index pairs of subsingleton line intersections).

4. **Removal counting, no recurrence solving.** Fix cap M >= |J| once.
   Claim: |J| <= N * f(M) where f(M) = degree bound below. Induction on N:
   some line contains at most f(|J|) <= f(M) points of J; remove it;
   |J| <= |J'| + f(M) <= (N-1) f(M) + f(M). With M = |J| this gives
   |J| <= N * f(|J|), and f(M) ~ 3 M^{1/3} gives |J|^2 <= C N^3 by cubing.
   No real-power recurrence, no MVT.

## Proof skeleton (classical minimal-degree argument)

- If J empty, trivial. Else:
- **Vanishing polynomial.** Monomials x^i y^j z^k with i,j,k <= m: (m+1)^3 of
  them, totalDegree <= 3m. Choose m minimal with (m+1)^3 > |J|; then
  m^3 <= |J|, so degree D := 3m satisfies D^3 <= 27 |J|.
  Evaluation map from coefficients on these monomials to functions on J is a
  linear map from dimension (m+1)^3 to dimension |J|, so kernel is nonzero:
  exists P != 0, totalDegree P <= D, P vanishes on J.
  (Crude monomial box instead of choose(D+3,3): avoids the stars-and-bars
  count; constant worsens, proof shortens.)
- **Minimal degree.** Among nonzero polynomials vanishing on J, take P of
  minimal totalDegree. Then totalDegree P <= D.
- **Sparse line.** Claim some line contains at most totalDegree P points
  of J. Suppose every line contains more. Then:
  - Restriction of P to each line is a univariate polynomial of degree
    <= totalDegree P with more roots than its degree, hence zero.
  - At each joint p, directional derivatives along the three independent
    directions vanish, so gradient P(p) = 0 (determinant step).
  - Each pderiv i P vanishes on J and has totalDegree < totalDegree P
    (or is zero). Minimality forces pderiv i P = 0 for all i.
  - All partials zero over R forces P constant (coefficient argument);
    P vanishes at a point of J, so P = 0. Contradiction.
- **Count.** Sparse line has <= D points of J, D^3 <= 27 |J|. Removal
  counting gives |J| <= 3 N |J|^{1/3} in integer form |J|^2 <= 27 N^3
  after cubing and cancelling |J| (handle |J| = 0 separately).
  Constant 27 is a design target; verify arithmetic at skeleton stage,
  do not fudge it later.

## Lemma inventory (the real work)

Polynomial side (Mathlib has MvPolynomial.pderiv; grep Dec 14, 2026 found
no totalDegree-of-pderiv lemma):
1. `totalDegree_pderiv_le`: totalDegree (pderiv i P) <= totalDegree P - 1
   for P != 0. Via monomials/support. [medium]
2. `eq_C_of_pderiv_eq_zero`: all partials zero => P = C (coeff 0 P).
   Coefficient argument, char 0 essential. [medium]
3. Vanishing polynomial via linear-map kernel dimension. [medium]
4. Restriction to a line: `lineRestrict P L : Polynomial R` via
   aeval (fun i => C (pt i) + C (dir i) * X); degree <= totalDegree P;
   eval at t = eval (pt + t • dir) P. [medium]
5. Chain rule: derivative of lineRestrict at t equals
   sum i, dir i * eval (pt + t • dir) (pderiv i P).
   Custom induction on P (MvPolynomial.induction_on). This is the
   highest-risk lemma. [hard]
6. Univariate: more roots than degree => zero (Mathlib:
   Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero or similar).
   [easy, exists]

Geometry/combinatorics side:
7. Joint determinant => gradient zero. [easy-medium]
8. Removal induction with fixed cap M. Index surgery: family on Fin N,
   remove index i, reindex Fin (N-1) via Fin.succAbove; joints of smaller
   family are joints of larger; points of J lost are on line i.
   Index surgery is the second-highest risk. Alternative: induct on a
   Finset of indices instead of Fin N to avoid succAbove. Prefer Finset
   of indices from an arbitrary index type; headline N = card. [medium]
9. Cubing step to |J|^2 <= 27 N^3. Integer arithmetic. [easy]
10. Phase 2 bridge to AffineSubspace lines + finiteness of joint set.
    [medium, deferrable]

## File plan

- `Joints/Basic.lean` — ParamLine, carrier, IsJoint, statement. ~200 lines.
- `Joints/Polynomial.lean` — lemmas 1–3. ~600–900 lines.
- `Joints/Restriction.lean` — lemmas 4–6. ~600–1000 lines.
- `Joints/Main.lean` — sparse line, removal induction, headline. ~600–900.
- `Joints/Geometric.lean` — phase 2 bridge. ~400–700. Optional for v1.
Total estimate: 2,000–3,700 lines core. Days to ~2 weeks agent time with
the usual one-lemma-per-agent, compile-each-chunk discipline.

## Verification standards (same as Collatz)

- Skeleton first: definitions + headline statement + sorry lemmas, compile,
  Marshall approves statement before proving. Statement fidelity is the
  whole game; a vacuous joint definition would be worthless.
- Non-vacuity checks in skeleton: grid-of-planes example has many joints
  (k planes => ~k^3 joints from ~k^2 lines, showing exponent 3/2 is sharp);
  at minimum, three coordinate axes form a joint at origin, and bound is
  not trivially false for small N.
- Zero sorries, #print axioms = [propext, Classical.choice, Quot.sound].
- Independent of any other formalization; prove from the classical argument
  above + Mathlib. (No other joints formalization is known to exist, so
  independence is automatic; do not go looking for one mid-proof.)
- New repo needed (GitHub App cannot create repos; Marshall creates it,
  as with dormant-bh). Local Lake project first, push on his word.

## Open decisions for Marshall

1. Headline form: integer |J|^2 <= 27 N^3 (recommended) vs real
   |J| <= C * N^(3/2) with rpow.
2. Phase 2 geometric bridge in v1, or indexed-lines only?
3. Repo name / create now or after skeleton compiles?

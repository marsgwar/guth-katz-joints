# Phase 3 design — joints in general dimension

Date: Dec 14, 2026. Follows phase 1 (indexed lines in R^3, |J|^2 <= 27 N^3)
and phase 2 (geometric bridge), both complete and pushed.

## Target statement

Fix d with 2 <= d. Lines in R^d are parametrized (point + nonzero
direction), indexed by an arbitrary type, duplicates allowed. A joint is a
point on d lines from the family whose direction vectors form a matrix
with nonzero determinant.

Headline, explicit integer form:

    |J|^(d-1) <= d^d * N^d

for any finite set J of joints formed by N indexed lines. At d = 3 this is
phase 1 exactly: |J|^2 <= 27 N^3. At d = 2: |J| <= 4 N^2.

## Proof route (same argument, dimension-free)

1. Dimension counting: monomial box, exponents a_i <= m in each of d
   variables, (m+1)^d monomials, total degree <= d*m. Nonzero polynomial
   vanishing on J when |J| < (m+1)^d.
2. Sparse line: minimal m with |J| < (m+1)^d gives m^d <= |J|.
   Minimal-degree nonzero vanishing P, degree <= d*m and >= 1. If every
   line carries > deg P points of J, restriction to each line is zero,
   chain rule gives directional derivatives zero, determinant kills the
   gradient at each joint, minimality kills all partials, P constant,
   contradiction. So some line has T^d <= (d*m)^d <= d^d |J| for every
   subset T of J on it.
3. Removal counting: cap M = |J|, induction on N proving
   |J'|^d <= d^d * N^d * M. Remove a sparse line, partition J' into
   surviving joints (a) and points on the removed line (b).
   a^d <= d^d (N-1)^d M and b^d <= d^d M. Cross terms by d-th powers:
   (a^i b^(d-i))^d = (a^d)^i (b^d)^(d-i) <= (d^d (N-1)^i M)^d, so
   a^i b^(d-i) <= d^d (N-1)^i M. Binomial expansion:
   (a+b)^d <= d^d M * sum_i C(d,i) (N-1)^i = d^d M N^d.
   Cancel one factor of |J|.

## What changes from phase 1

- Fin 3 becomes Fin d throughout; determinant is d-by-d.
- Joint witness: d distinct indices instead of three. Formalize as an
  injective map Fin d -> s (indices in the family) with p on each line
  and det of direction matrix nonzero. Removal step: if p is not a joint
  of s.erase i, every witness uses i, so p is on line i. With injective
  witness maps this needs: if i not in range of witness, witness lands
  in s.erase i. Same argument, slightly more bookkeeping.
- Helpers totalDegree_pderiv_le, eq_C_of_forall_pderiv_eq_zero,
  lineRestrict and its three lemmas are already dimension-free in
  content; they get restated for Fin d.
- Minkowski step: three cross terms become the full binomial sum.
  Nat.add_pow / add_pow with Finset.sum over range (d+1).
- Final cancellation: |J|^d = |J|^(d-1) * |J| needs d >= 1; d >= 2 in
  statement avoids degenerate cases.

## File plan

New file Joints/General.lean, self-contained, Basic.lean untouched.
Phase 1 remains the d = 3 special case as proved; no refactor of proved
code. Estimated 600-900 lines by analogy with phase 1 (618).

## Chunks

1. Skeleton: definitions, headline statement, three step theorems as
   sorries, non-vacuity (origin is a joint of the d coordinate axes,
   det of identity = 1).
2. Dimension counting.
3. Helpers: pderiv degree, constant-from-zero-partials, line
   restriction + chain rule.
4. Sparse line.
5. Removal counting.

Optional phase 4 later: geometric bridge in general dimension;
arbitrary characteristic-zero field. Arbitrary characteristic needs
Hasse derivatives; not promised.

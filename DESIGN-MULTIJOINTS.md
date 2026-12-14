# Multijoints design — Zhang's proof, d = 3 first

Date: Dec 14, 2026. Audit found no Lean record of multijoints.
Source proof: Ruixiang Zhang, arXiv:1612.05717 (2016), via Yung's
mini-course notes. No derivatives, works over any field; we do R^3.

## Target statement

Three indexed families of lines in R^3, sizes N1, N2, N3. A multijoint
is a point on one line from each family, directions independent
(det != 0). Headline, explicit integer form:

    |J|^2 <= 729 * N1 * N2 * N3

for any finite set J of multijoints. Constant 729 = 9^3 from the proof
below; not optimal, explicit. General d would give
|J|^(d-1) <= d^(2d) * prod N_i; phase 2 if wanted.

## Proof route (Zhang)

Fix a witness triple of lines at each p in J, directions v1,v2,v3.

1. Polynomial with prescribed vanishing. Choose nonzero Q, degree
   <= 3m where m is minimal with (m+1)^3 > |J| * N1 * N2 * N3, such
   that at each p, in witness coordinates x (point p + sum x_i v_i),
   every Taylor coefficient c_alpha with alpha_i < N_i for all i
   vanishes. That is |J| * N1 * N2 * N3 linear conditions on the
   (m+1)^3 box-monomial coefficients; dimension counting as in phase 1.
   Hence m^3 <= |J| * N1 * N2 * N3.

2. Residual multiplicity. For a line l and point p on l, m(l,p) is
   defined in coordinates where l is the x3-axis: write
   Q = sum_alpha x'^alpha q_alpha(x3), alpha a 2-variable multiindex,
   a0 = min |alpha| with q_alpha nonzero, and
   m(l,p) = min over |alpha| = a0 of the vanishing order of q_alpha
   at p's x3-coordinate.
   Key facts:
   (a) Sum over p on l of m(l,p) <= deg Q. Fix one alpha* attaining
       a0; m(l,p) <= ord_p q_{alpha*}, and a univariate polynomial's
       root orders sum to at most its degree.
   (b) At each multijoint p, some family i has m(l_i,p) >= N_i for
       the witness line l_i. Take alpha-bar of minimal length with
       nonzero Taylor coefficient in witness coordinates. The
       vanishing conditions force alpha-bar_i >= N_i for some i.
       Zhang's argument then gives m(l_i,p) >= alpha-bar_i.

3. Counting. Pigeonhole: some family i0 is chosen at >= |J|/3 points.
   Sum m(l,p) over those points and their witness lines:
   |J| * N_i0 / 3 <= N_i0 * deg Q <= 3m * N_i0, so |J| <= 9m.
   Cube and use m^3 <= |J| N1 N2 N3: |J|^2 <= 729 N1 N2 N3.

## Formalization risks, ranked

1. Residual multiplicity (b): comparing witness coordinates at p with
   line-adapted coordinates for l_i. This is the mathematical heart
   and the main formalization cost. Mitigation: define m(l,p) through
   a chosen adapted coordinate system per line (choice), prove (a)
   for that choice, and prove (b) for any adapted system. No
   well-definedness proof needed if (b) is proved for the chosen one.
   Algebraic reformulation to explore first: a0 is the largest a with
   Q in I^a, I the ideal of polynomials vanishing on l; m(l,p) is the
   vanishing order at p of the graded piece. Coordinate version is
   probably more concrete in Lean.
2. Taylor coefficients in witness coordinates: Q(p + sum x_i v_i) via
   MvPolynomial.aeval; coeff extraction; linearity in Q's coefficients
   for dimension counting. Medium.
3. Root-order sums for univariate polynomials: Polynomial.rootMultiplicity
   and sum <= natDegree (Mathlib: sum_rootMultiplicity_le_natDegree or
   similar; check name). Easy-medium.
4. Pigeonhole and final arithmetic. Easy.

Estimate: 1,200-2,000 lines. Bigger than joints phase 1 (618), same
toolkit. No new infrastructure beyond residual multiplicity.

## File plan

New repo or same repo? Same repo, new file Joints/Multijoints.lean,
importing Joints.Basic (ParamLine, carrier). Basic/Geometric/General
untouched.

## Chunks

1. Skeleton: IsMultijoint definition, headline statement, step
   theorems as sorries, non-vacuity (origin, three axis families).
2. Vanishing polynomial with Taylor conditions (dimension counting).
3. Residual multiplicity definition + sum bound (a).
4. Key lower bound (b).
5. Counting assembly.

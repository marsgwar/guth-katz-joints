import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# The Guth–Katz joints theorem — skeleton

Design: `~/workspace/joints-design.md` (Dec 14, 2026).

Phase 1 statement: an indexed family of lines in `ℝ³`, any finite set `J`
of joints, explicit integer bound `|J|² ≤ 27 * N³` where `N` is the number
of lines. This is the `O(N^{3/2})` joints bound of Guth–Katz with an
explicit constant, in integer form.

Lines are parametrized (point + direction), indexed by an arbitrary type,
duplicates allowed. A joint is a point on three lines from the family whose
direction vectors have nonzero determinant.

Skeleton status: definitions and headline statement fixed; the three
`theorem`s below are `sorry`s to be proved in chunks:
1. `exists_vanishing_monomial_box` — dimension counting.
2. `exists_sparse_line` — minimal-degree polynomial argument.
3. `joints_bound` — removal counting.
Non-vacuity sanity checks at the bottom are proved.
-/

namespace Joints

/-- Points of `ℝ³`. -/
abbrev Pt := Fin 3 → ℝ

/-- A parametrized line in `ℝ³`: a point and a nonzero direction. -/
structure ParamLine where
  pt : Pt
  dir : Pt
  dir_ne : dir ≠ 0

/-- The carrier set of a parametrized line. -/
def ParamLine.carrier (L : ParamLine) : Set Pt :=
  {p | ∃ t : ℝ, p = L.pt + t • L.dir}

/-- `p` is a joint of the family `L` indexed by `s`: three distinct indices
in `s` whose lines pass through `p` with linearly independent directions,
witnessed by a nonzero determinant. -/
def IsJoint {ι : Type*} (s : Finset ι) (L : ι → ParamLine) (p : Pt) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s,
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    p ∈ (L i).carrier ∧ p ∈ (L j).carrier ∧ p ∈ (L k).carrier ∧
    Matrix.det (Matrix.of ![ (L i).dir, (L j).dir, (L k).dir ]) ≠ 0

/-- Dimension counting: if `|J| < (m+1)³` there is a nonzero polynomial of
total degree at most `3m` vanishing on `J`. (Monomials `x^a y^b z^c` with
`a, b, c ≤ m`.) -/
theorem exists_vanishing_monomial_box (J : Finset Pt) (m : ℕ)
    (hJ : J.card < (m + 1) ^ 3) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 * m ∧
      ∀ p ∈ J, MvPolynomial.eval p P = 0 := by
  classical
  -- Exponent vectors in the box `a, b, c ≤ m`.
  set exp : (Fin 3 → Fin (m + 1)) → (Fin 3 →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i).val) with hexp
  have hexp_apply : ∀ (e : Fin 3 → Fin (m + 1)) (i : Fin 3), exp e i = (e i).val :=
    fun e i => rfl
  have hexp_inj : Function.Injective exp := by
    intro e₁ e₂ h
    funext i
    apply Fin.ext
    have := congrFun (congrArg Finsupp.equivFunOnFinite h) i
    simpa [hexp] using this
  -- The polynomial with coefficient function `c`.
  set P : ((Fin 3 → Fin (m + 1)) → ℝ) → MvPolynomial (Fin 3) ℝ :=
    fun c => ∑ e, c e • MvPolynomial.monomial (exp e) 1 with hP
  -- Evaluation at the points of `J`, as a linear map.
  set Φ : ((Fin 3 → Fin (m + 1)) → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun c p => MvPolynomial.eval p.1 (P c)
      map_add' := by
        intro c d
        funext p
        simp [hP, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := by
        intro a c
        funext p
        simp [hP, Pi.smul_apply, Finset.mul_sum, mul_assoc] } with hΦ
  -- Dimension count: domain dimension `(m+1)^3` exceeds codomain `|J|`.
  have hfin : Module.finrank ℝ (J → ℝ) <
      Module.finrank ℝ ((Fin 3 → Fin (m + 1)) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
    exact hJ
  obtain ⟨c, hc_ker, hc_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Φ.ker_ne_bot_of_finrank_lt hfin)
  rw [LinearMap.mem_ker] at hc_ker
  refine ⟨P c, ?_, ?_, ?_⟩
  · -- `P c ≠ 0`: some coefficient of `c` is nonzero, and it is the
    -- corresponding monomial coefficient of `P c`.
    obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hc_ne
    simp only [Pi.zero_apply] at he₀
    intro hzero
    apply he₀
    have hcoeff : AddMonoidAlgebra.coeff (P c) (exp e₀) = c e₀ := by
      simp only [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single e₀]
      · simp
      · intro e _ he
        rw [ite_eq_right (fun h => he (hexp_inj h))]
      · simp
    rw [hzero] at hcoeff
    simpa using hcoeff.symm
  · -- Total degree bound: each monomial has degree at most `3m`.
    apply MvPolynomial.totalDegree_finsetSum_le
    intro e _
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
    calc ∑ i, (exp e) i = ∑ i, (e i).val := Finset.sum_congr rfl fun i _ => hexp_apply e i
      _ ≤ ∑ _i : Fin 3, m :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (e i).isLt
      _ = 3 * m := by simp
  · -- Vanishing on `J` is exactly kernel membership.
    intro p hp
    have := congrFun hc_ker ⟨p, hp⟩
    simpa [Φ] using this

/-- Sparse line: some line of the family contains few points of `J`,
quantitatively `(points on that line)³ ≤ 27 * |J|`. This is the
minimal-degree polynomial step. -/
theorem exists_sparse_line {ι : Type*} (s : Finset ι) (L : ι → ParamLine)
    (J : Finset Pt) (hJ : ∀ p ∈ J, IsJoint s L p) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ T : Finset Pt, T ⊆ J → (∀ p ∈ T, p ∈ (L i).carrier) →
      T.card ^ 3 ≤ 27 * J.card := by
  sorry

/-- **Guth–Katz joints theorem, explicit integer form.**
Any finite set `J` of joints formed by `N` lines in `ℝ³` satisfies
`|J|² ≤ 27 * N³`. -/
theorem joints_bound {ι : Type*} (s : Finset ι) (L : ι → ParamLine)
    (J : Finset Pt) (hJ : ∀ p ∈ J, IsJoint s L p) :
    J.card ^ 2 ≤ 27 * s.card ^ 3 := by
  sorry

/-! ## Non-vacuity sanity checks (proved) -/

/-- The three coordinate axes, as parametrized lines through the origin. -/
def axisLine (i : Fin 3) : ParamLine where
  pt := 0
  dir := Pi.single i 1
  dir_ne := by
    intro h
    have := congrFun h i
    simp at this

/-- The origin is a joint of the three coordinate axes. So `IsJoint` is not
vacuous, and the determinant condition is satisfiable. -/
theorem isJoint_origin_axes :
    IsJoint Finset.univ axisLine 0 := by
  refine ⟨0, Finset.mem_univ 0, 1, Finset.mem_univ 1, 2, Finset.mem_univ 2,
    by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, by simp [axisLine]⟩
  · exact ⟨0, by simp [axisLine]⟩
  · exact ⟨0, by simp [axisLine]⟩
  · simp [axisLine, Matrix.det_fin_three]

/-- The bound is not trivially false at the smallest nontrivial case:
one joint, three lines, `1 ≤ 27 * 27`. -/
example : (1 : ℕ) ^ 2 ≤ 27 * 3 ^ 3 := by norm_num

end Joints

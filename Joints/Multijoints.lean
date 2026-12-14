import Joints.Basic
import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The multijoints theorem in `ℝ³`

Three indexed families of lines in `ℝ³`, sizes `N₁, N₂, N₃`. A multijoint
is a point on one line from each family with independent directions.
Headline, explicit integer form: `|J|² ≤ 729 * N₁ * N₂ * N₃` for any
finite set `J` of multijoints.

Proof route: Zhang, arXiv:1612.05717. Design:
`~/workspace/multijoints-design.md` (Dec 14, 2026).

Status: complete. `multijoints_bound` proved, zero `sorry`s, standard
axioms only. Non-vacuity sanity check at the bottom.
-/

namespace Joints

/-- `p` is a multijoint of the three families `L₁, L₂, L₃` indexed by
`s₁, s₂, s₃`: one line from each family through `p`, directions with
nonzero determinant. -/
def IsMultijoint {ι₁ ι₂ ι₃ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (s₃ : Finset ι₃) (L₁ : ι₁ → ParamLine) (L₂ : ι₂ → ParamLine)
    (L₃ : ι₃ → ParamLine) (p : Pt) : Prop :=
  ∃ i ∈ s₁, ∃ j ∈ s₂, ∃ k ∈ s₃,
    p ∈ (L₁ i).carrier ∧ p ∈ (L₂ j).carrier ∧ p ∈ (L₃ k).carrier ∧
    Matrix.det (Matrix.of ![ (L₁ i).dir, (L₂ j).dir, (L₃ k).dir ]) ≠ 0

/-- Dimension counting: if `|J| * N₁ * N₂ * N₃ < (m+1)³` there is a
nonzero polynomial `Q` of total degree at most `3m` whose Taylor
coefficients at each `p ∈ J`, in the coordinates
`p + ∑ i, x i • v p i`, vanish for every multiindex `α` with
`α 0 < N₁`, `α 1 < N₂`, `α 2 < N₃`. -/
theorem exists_taylor_vanishing (J : Finset Pt) (v : Pt → Fin 3 → Pt)
    (N₁ N₂ N₃ m : ℕ) (h : J.card * N₁ * N₂ * N₃ < (m + 1) ^ 3) :
    ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ 3 * m ∧
      ∀ p ∈ J, ∀ α : Fin 3 →₀ ℕ, α 0 < N₁ → α 1 < N₂ → α 2 < N₃ →
        (MvPolynomial.aeval (fun j => MvPolynomial.C (p j) +
            ∑ i, MvPolynomial.C (v p i j) * MvPolynomial.X i) Q).coeff α = 0 := by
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
  -- Multiindex of a Taylor condition.
  set αOf : Fin N₁ → Fin N₂ → Fin N₃ → (Fin 3 →₀ ℕ) :=
    fun a b c => Finsupp.equivFunOnFinite.symm ![a.val, b.val, c.val] with hαOf
  -- Taylor conditions, as a linear map in the coefficients.
  set Φ : ((Fin 3 → Fin (m + 1)) → ℝ) →ₗ[ℝ]
      (J × Fin N₁ × Fin N₂ × Fin N₃ → ℝ) :=
    { toFun := fun c idx =>
        (MvPolynomial.aeval (fun j => MvPolynomial.C (idx.1.1 j) +
            ∑ i, MvPolynomial.C (v idx.1.1 i j) * MvPolynomial.X i)
          (P c)).coeff (αOf idx.2.1 idx.2.2.1 idx.2.2.2)
      map_add' := by
        intro c d
        funext idx
        simp [hP, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := by
        intro a c
        funext idx
        simp [hP, Pi.smul_apply, Finset.mul_sum, mul_assoc] } with hΦ
  -- Dimension count: domain `(m+1)^3` exceeds `|J| * N₁ * N₂ * N₃`.
  have hfin : Module.finrank ℝ (J × Fin N₁ × Fin N₂ × Fin N₃ → ℝ) <
      Module.finrank ℝ ((Fin 3 → Fin (m + 1)) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin]
    simpa [mul_assoc] using h
  obtain ⟨c, hc_ker, hc_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Φ.ker_ne_bot_of_finrank_lt hfin)
  rw [LinearMap.mem_ker] at hc_ker
  refine ⟨P c, ?_, ?_, ?_⟩
  · -- `P c ≠ 0`: some coefficient of `c` is the corresponding
    -- monomial coefficient of `P c`.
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
    calc ∑ i, (exp e) i = ∑ i, (e i).val :=
          Finset.sum_congr rfl fun i _ => hexp_apply e i
      _ ≤ ∑ _i : Fin 3, m :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (e i).isLt
      _ = 3 * m := by simp
  · -- Vanishing Taylor coefficients are exactly kernel membership.
    intro p hp α hα0 hα1 hα2
    have hα : αOf ⟨α 0, hα0⟩ ⟨α 1, hα1⟩ ⟨α 2, hα2⟩ = α := by
      ext i
      fin_cases i <;> rfl
    have := congrFun hc_ker (⟨p, hp⟩, ⟨α 0, hα0⟩, ⟨α 1, hα1⟩, ⟨α 2, hα2⟩)
    simp only [hΦ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rwa [hα] at this

/-- Multiindex `(β, a, b)` in `Fin 3 →₀ ℕ`: `β` is the exponent along a
line direction (coordinate `0`), `a, b` are transverse exponents. -/
noncomputable def exp3 (β a b : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![β, a, b]

theorem exp3_apply (β a b : ℕ) (i : Fin 3) :
    exp3 β a b i = ![β, a, b] i := rfl

/-- Taylor expansion of `Q` at origin `o` in the frame `w`:
`Q(o + ∑ i, x i • w i)` as a polynomial in `x`. Same form as the
coefficients in `exists_taylor_vanishing`. -/
noncomputable def framePoly (Q : MvPolynomial (Fin 3) ℝ) (o : Pt) (w : Fin 3 → Pt) :
    MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval (fun j => MvPolynomial.C (o j) +
    ∑ i, MvPolynomial.C (w i j) * MvPolynomial.X i) Q

/-- Coefficient of `x₀^β x₁^a x₂^b` in the frame expansion. -/
noncomputable def frameCoeff (Q : MvPolynomial (Fin 3) ℝ) (o : Pt) (w : Fin 3 → Pt)
    (β a b : ℕ) : ℝ :=
  (framePoly Q o w).coeff (exp3 β a b)

/-- Every line direction extends to a frame with nonzero determinant,
direction first. -/
theorem exists_frame (L : ParamLine) :
    ∃ w : Fin 3 → Pt, w 0 = L.dir ∧
      Matrix.det (Matrix.of w) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp L.dir_ne
  simp only [Pi.zero_apply] at hi
  fin_cases i
  · refine ⟨![L.dir, Pi.single 1 1, Pi.single 2 1], rfl, ?_⟩
    rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Pi.single_apply]; simp; exact hi
  · refine ⟨![L.dir, Pi.single 0 1, Pi.single 2 1], rfl, ?_⟩
    rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Pi.single_apply]; simp; exact hi
  · refine ⟨![L.dir, Pi.single 0 1, Pi.single 1 1], rfl, ?_⟩
    rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Pi.single_apply]; simp; exact hi

/-- Chosen frame for a line: `frame L 0 = L.dir`, determinant nonzero. -/
noncomputable def frame (L : ParamLine) : Fin 3 → Pt :=
  Classical.choose (exists_frame L)

theorem frame_zero (L : ParamLine) : frame L 0 = L.dir :=
  (Classical.choose_spec (exists_frame L)).1

theorem frame_det (L : ParamLine) :
    Matrix.det (Matrix.of (frame L)) ≠ 0 :=
  (Classical.choose_spec (exists_frame L)).2

theorem totalDegree_framePoly_le (Q : MvPolynomial (Fin 3) ℝ) (o : Pt)
    (w : Fin 3 → Pt) : (framePoly Q o w).totalDegree ≤ Q.totalDegree := by
  have hvar : ∀ j, (MvPolynomial.C (o j) + ∑ k, MvPolynomial.C (w k j) *
      MvPolynomial.X k).totalDegree ≤ 1 := by
    intro j
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    apply max_le_iff.mpr
    constructor
    · simp
    · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp
  conv_lhs => rw [Q.as_sum]
  rw [framePoly, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun δ hδ => ?_
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hprod : (δ.prod fun i k => (MvPolynomial.C (o i) +
      ∑ k', MvPolynomial.C (w k' i) * MvPolynomial.X k') ^ k).totalDegree ≤
      δ.sum fun _ e => e := by
    rw [Finsupp.prod]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    simpa using Nat.mul_le_mul_left (δ i) (hvar i)
  have hC : (algebraMap ℝ (MvPolynomial (Fin 3) ℝ) (Q.coeff δ)).totalDegree = 0 := by
    simp
  have hle := MvPolynomial.le_totalDegree hδ
  omega

theorem frameCoeff_eq_zero_of_lt (Q : MvPolynomial (Fin 3) ℝ) (o : Pt)
    (w : Fin 3 → Pt) {β a b : ℕ} (h : Q.totalDegree < β + a + b) :
    frameCoeff Q o w β a b = 0 := by
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  refine lt_of_le_of_lt (totalDegree_framePoly_le Q o w) ?_
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => by simpa [exp3_apply] using Finsupp.notMem_support_iff.mp hi)]
  simp [Fin.sum_univ_three, exp3_apply, add_assoc] at h ⊢
  omega

/-- Univariate coefficient polynomial `q_{a,b}(t)`: coefficient of
`t^β` is `frameCoeff Q L.pt (frame L) β a b`, the `x₁^a x₂^b`
coefficient as a polynomial in the line-direction coordinate `x₀`. -/
noncomputable def coeffPoly (Q : MvPolynomial (Fin 3) ℝ) (L : ParamLine)
    (a b : ℕ) : Polynomial ℝ :=
  ∑ γ ∈ Finset.range (Q.totalDegree + 1),
    Polynomial.monomial γ (frameCoeff Q L.pt (frame L) γ a b)

theorem coeff_coeffPoly (Q : MvPolynomial (Fin 3) ℝ) (L : ParamLine)
    (a b γ : ℕ) :
    (coeffPoly Q L a b).coeff γ = frameCoeff Q L.pt (frame L) γ a b := by
  rw [coeffPoly, Polynomial.finsetSum_coeff]
  by_cases hγ : γ < Q.totalDegree + 1
  · rw [Finset.sum_eq_single γ]
    · simp
    · intro δ _ hδ
      simp [Polynomial.coeff_monomial, Ne.symm hδ]
    · simp [hγ]
  · rw [Finset.sum_eq_zero]
    · exact (frameCoeff_eq_zero_of_lt Q L.pt (frame L) (by omega)).symm
    · intro δ hδ
      simp only [Finset.mem_range] at hδ
      simp [Polynomial.coeff_monomial, show δ ≠ γ by omega]

theorem natDegree_coeffPoly_le (Q : MvPolynomial (Fin 3) ℝ)
    (L : ParamLine) (a b : ℕ) :
    (coeffPoly Q L a b).natDegree ≤ Q.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro γ hγ
  rw [coeff_coeffPoly]
  exact frameCoeff_eq_zero_of_lt Q L.pt (frame L) (by omega)

/-- Transverse order: least `a + b` with `coeffPoly Q L a b ≠ 0`.
Meaningful for `Q ≠ 0` (see `exists_coeffPoly_ne_zero`). -/
noncomputable def transverseOrder (Q : MvPolynomial (Fin 3) ℝ)
    (L : ParamLine) : ℕ :=
  sInf {n | ∃ a b, a + b = n ∧ coeffPoly Q L a b ≠ 0}

/-- Residual multiplicity of `Q` along `L` at a point `p` of `L`: least
root multiplicity, at the parameter of `p`, among the coefficient
polynomials of minimal transverse order. (The parameter is unique since
`L.dir ≠ 0`; the definition quantifies over it.) -/
noncomputable def residualMult (Q : MvPolynomial (Fin 3) ℝ)
    (L : ParamLine) (p : Pt) : ℕ :=
  sInf {n | ∃ t, p = L.pt + t • L.dir ∧ ∃ a b,
    a + b = transverseOrder Q L ∧ coeffPoly Q L a b ≠ 0 ∧
    Polynomial.rootMultiplicity t (coeffPoly Q L a b) = n}

theorem eval_framePoly (Q : MvPolynomial (Fin 3) ℝ) (o : Pt)
    (w : Fin 3 → Pt) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x (framePoly Q o w) =
      MvPolynomial.eval (o + ∑ i, x i • w i) Q := by
  have h : (MvPolynomial.aeval x).comp (MvPolynomial.aeval
      (fun j => MvPolynomial.C (o j) +
        ∑ i, MvPolynomial.C (w i j) * MvPolynomial.X i)) =
      MvPolynomial.aeval (o + ∑ i, x i • w i) := by
    rw [MvPolynomial.comp_aeval]
    congr 1
    funext j
    simp [Finset.sum_apply, mul_comm]
  exact AlgHom.congr_fun h Q

theorem framePoly_ne_zero {Q : MvPolynomial (Fin 3) ℝ} (hQ : Q ≠ 0)
    (o : Pt) {w : Fin 3 → Pt}
    (hw : Matrix.det (Matrix.of w) ≠ 0) : framePoly Q o w ≠ 0 := by
  intro hzero
  apply hQ
  apply MvPolynomial.funext
  intro y
  -- Solve `y = o + ∑ i, x i • w i`; the frame matrix is invertible.
  have hinj : Function.Injective (Matrix.toLin' (Matrix.of w).transpose) := by
    intro x₁ x₂ h
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at h
    apply Matrix.mulVec_injective_of_det_ne_zero _ h
    rwa [Matrix.det_transpose]
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hinj (y - o)
  have hsum : ∑ i, x i • w i = y - o := by
    rw [← hx, Matrix.toLin'_apply]
    ext j
    simp [Matrix.mulVec, (· ⬝ᵥ ·), Finset.sum_apply, mul_comm]
  have hy : y = o + ∑ i, x i • w i := by rw [hsum]; abel
  rw [hy, ← eval_framePoly, hzero]
  simp

theorem exists_coeffPoly_ne_zero {Q : MvPolynomial (Fin 3) ℝ}
    (hQ : Q ≠ 0) (L : ParamLine) :
    ∃ a b, coeffPoly Q L a b ≠ 0 := by
  have hne := framePoly_ne_zero hQ L.pt (frame_det L)
  obtain ⟨δ, hδ⟩ : ∃ δ, (framePoly Q L.pt (frame L)).coeff δ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (MvPolynomial.ext _ _ fun δ => by simp [h δ])
  refine ⟨δ 1, δ 2, ?_⟩
  intro hzero
  apply hδ
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff (δ 0)) hzero
  rw [coeff_coeffPoly] at hcoeff
  simp only [Polynomial.coeff_zero] at hcoeff
  have hexp : exp3 (δ 0) (δ 1) (δ 2) = δ := by
    ext i
    fin_cases i <;> rfl
  rwa [frameCoeff, hexp] at hcoeff

theorem exists_transverseOrder_attaining {Q : MvPolynomial (Fin 3) ℝ}
    (hQ : Q ≠ 0) (L : ParamLine) :
    ∃ a b, a + b = transverseOrder Q L ∧ coeffPoly Q L a b ≠ 0 := by
  obtain ⟨a, b, hab⟩ := exists_coeffPoly_ne_zero hQ L
  have hmem : transverseOrder Q L ∈
      {n | ∃ a b, a + b = n ∧ coeffPoly Q L a b ≠ 0} :=
    Nat.sInf_mem ⟨a + b, a, b, rfl, hab⟩
  exact hmem

theorem residualMult_le_rootMultiplicity (Q : MvPolynomial (Fin 3) ℝ)
    (L : ParamLine) {p : Pt} {t : ℝ} (hp : p = L.pt + t • L.dir)
    {a b : ℕ} (hab : a + b = transverseOrder Q L)
    (hq : coeffPoly Q L a b ≠ 0) :
    residualMult Q L p ≤
      Polynomial.rootMultiplicity t (coeffPoly Q L a b) :=
  Nat.sInf_le ⟨t, hp, a, b, hab, hq, rfl⟩

private theorem sum_count_le_card (m : Multiset ℝ) (S : Finset ℝ) :
    ∑ t ∈ S, m.count t ≤ m.card := by
  have htoFinset : ∑ t ∈ m.toFinset, m.count t = m.card := by
    induction m using Multiset.induction with
    | empty => simp
    | cons a m ih =>
      by_cases ha : a ∈ m
      · rw [Multiset.toFinset_cons,
          Finset.insert_eq_of_mem (Multiset.mem_toFinset.mpr ha)]
        rw [Finset.sum_congr rfl
          (g := fun t => m.count t + if t = a then 1 else 0) ?_]
        · rw [Finset.sum_add_distrib, ih]
          simp [Multiset.mem_toFinset.mpr ha]
        · intro t _
          by_cases ht : t = a
          · subst ht; simp [Multiset.count_cons_self]
          · simp [Multiset.count_cons_of_ne ht, ht]
      · rw [Multiset.toFinset_cons, Finset.sum_insert (by simpa using ha)]
        rw [Finset.sum_congr rfl (g := fun t => m.count t) ?_]
        · simp [ih, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha]
          omega
        · intro t ht
          have hta : t ≠ a := by
            rintro rfl; exact ha (Multiset.mem_toFinset.mp ht)
          simp [Multiset.count_cons_of_ne hta]
  calc ∑ t ∈ S, m.count t ≤ ∑ t ∈ S ∪ m.toFinset, m.count t :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => Nat.zero_le _)
    _ = ∑ t ∈ m.toFinset, m.count t := by
        apply Eq.symm
        apply Finset.sum_subset Finset.subset_union_right
        intro t _ ht
        exact Multiset.count_eq_zero.mpr
          (fun h => ht (Multiset.mem_toFinset.mpr h))
    _ = m.card := htoFinset

/-- Sum bound: residual multiplicities along a line sum to at most the
degree. -/
theorem sum_residualMult_le (Q : MvPolynomial (Fin 3) ℝ) (hQ : Q ≠ 0)
    (L : ParamLine) (T : Finset Pt) (hT : ∀ p ∈ T, p ∈ L.carrier) :
    ∑ p ∈ T, residualMult Q L p ≤ Q.totalDegree := by
  classical
  obtain ⟨a, b, hab, hq⟩ := exists_transverseOrder_attaining hQ L
  have hex : ∀ p, ∃ t : ℝ, p ∈ T → p = L.pt + t • L.dir := by
    intro p
    by_cases hp : p ∈ T
    · obtain ⟨t, ht⟩ := hT p hp
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose tOf htOf using hex
  calc ∑ p ∈ T, residualMult Q L p
      ≤ ∑ p ∈ T, Polynomial.rootMultiplicity (tOf p) (coeffPoly Q L a b) :=
        Finset.sum_le_sum fun p hp =>
          residualMult_le_rootMultiplicity Q L (htOf p hp) hab hq
    _ = ∑ t ∈ T.image tOf, Polynomial.rootMultiplicity t (coeffPoly Q L a b) := by
        rw [Finset.sum_image]
        intro p hp p' hp' h
        rw [htOf p hp, htOf p' hp', h]
    _ ≤ (coeffPoly Q L a b).roots.card := by
        have hcount : ∀ t, Polynomial.rootMultiplicity t (coeffPoly Q L a b) =
            (coeffPoly Q L a b).roots.count t :=
          fun t => (Polynomial.count_roots _).symm
        simp_rw [hcount]
        exact sum_count_le_card _ _
    _ ≤ (coeffPoly Q L a b).natDegree := Polynomial.card_roots' _
    _ ≤ Q.totalDegree := natDegree_coeffPoly_le Q L a b

/-- Coefficient polynomial of an arbitrary frame expansion `F`:
coefficient of `t^γ` is `F.coeff (exp3 γ a b)`. -/
noncomputable def coeffPolyOf (F : MvPolynomial (Fin 3) ℝ) (a b : ℕ) :
    Polynomial ℝ :=
  ∑ γ ∈ Finset.range (F.totalDegree + 1),
    Polynomial.monomial γ (F.coeff (exp3 γ a b))

theorem coeffPolyOf_eq_sum_range (F : MvPolynomial (Fin 3) ℝ) (a b N : ℕ)
    (hN : F.totalDegree ≤ N) :
    coeffPolyOf F a b = ∑ γ ∈ Finset.range (N + 1),
      Polynomial.monomial γ (F.coeff (exp3 γ a b)) := by
  apply Finset.sum_subset
  · exact Finset.range_mono (by omega)
  · intro γ hγ hγ'
    simp only [Finset.mem_range] at hγ hγ'
    have hcoeff : F.coeff (exp3 γ a b) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi => by simpa [exp3_apply] using
          Finsupp.notMem_support_iff.mp hi)]
      simp [Fin.sum_univ_three, exp3_apply]
      omega
    simp [hcoeff]

theorem coeffPoly_eq_coeffPolyOf (Q : MvPolynomial (Fin 3) ℝ)
    (L : ParamLine) (a b : ℕ) :
    coeffPoly Q L a b = coeffPolyOf (framePoly Q L.pt (frame L)) a b := by
  rw [coeffPolyOf_eq_sum_range _ a b Q.totalDegree
    (totalDegree_framePoly_le Q L.pt (frame L))]
  rfl

/-- Shifting the origin along the line direction shifts `x₀`. -/
theorem framePoly_add_dir (Q : MvPolynomial (Fin 3) ℝ) (L : ParamLine)
    (t : ℝ) :
    framePoly Q (L.pt + t • L.dir) (frame L) =
      MvPolynomial.aeval (fun i => if i = 0 then
        MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i)
        (framePoly Q L.pt (frame L)) := by
  rw [framePoly, framePoly, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1
  apply congrArg MvPolynomial.aeval
  funext j
  simp only [map_add, map_sum,
    MvPolynomial.aeval_C, map_mul, MvPolynomial.aeval_X]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have hp : (L.pt + t • L.dir) j = L.pt j + t * frame L 0 j := by
    simp [frame_zero]
  rw [hp]
  simp [map_add, map_mul]
  ring

theorem exp3_inj {β a b β' a' b' : ℕ}
    (h : exp3 β a b = exp3 β' a' b') : β = β' ∧ a = a' ∧ b = b' := by
  have h0 := congrFun (congrArg Finsupp.equivFunOnFinite h) 0
  have h1 := congrFun (congrArg Finsupp.equivFunOnFinite h) 1
  have h2 := congrFun (congrArg Finsupp.equivFunOnFinite h) 2
  exact ⟨by simpa [exp3] using h0, by simpa [exp3] using h1,
    by simpa [exp3] using h2⟩

/-- Coefficient of the `x₀`-shifted expansion is the Taylor coefficient
of the coefficient polynomial. -/
theorem coeff_aeval_shift (F : MvPolynomial (Fin 3) ℝ) (t : ℝ)
    (a b β : ℕ) :
    (MvPolynomial.aeval (fun i => if i = 0 then
        MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i) F).coeff
        (exp3 β a b) =
      (Polynomial.taylor t (coeffPolyOf F a b)).coeff β := by
  induction F using MvPolynomial.induction_on' with
  | add F G ihF ihG =>
    have hFG : coeffPolyOf (F + G) a b =
        coeffPolyOf F a b + coeffPolyOf G a b := by
      rw [coeffPolyOf_eq_sum_range _ a b (max F.totalDegree G.totalDegree)
          ((MvPolynomial.totalDegree_add F G).trans (le_refl _)),
        coeffPolyOf_eq_sum_range F a b _ (le_max_left _ _),
        coeffPolyOf_eq_sum_range G a b _ (le_max_right _ _),
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro γ _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      ext n
      simp [Polynomial.coeff_monomial]
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihF, ihG,
      hFG, map_add, Polynomial.coeff_add]
  | monomial δ r =>
    -- Right side: coefficient polynomial of a monomial.
    have hRHS : coeffPolyOf (MvPolynomial.monomial δ r) a b =
        if a = δ 1 ∧ b = δ 2 then Polynomial.monomial (δ 0) r else 0 := by
      rw [coeffPolyOf_eq_sum_range _ a b (δ 0 + δ 1 + δ 2) ?_]
      · by_cases hab : a = δ 1 ∧ b = δ 2
        · rw [ite_eq_left hab, Finset.sum_eq_single (δ 0)]
          · have hexp : exp3 (δ 0) a b = δ := by
              ext i
              fin_cases i <;> simp [exp3, hab.1, hab.2]
            rw [MvPolynomial.coeff_monomial, ite_eq_left hexp.symm]
          · intro γ _ hγ
            have hne : δ ≠ exp3 γ a b := by
              intro h
              apply hγ
              have := congrFun (congrArg Finsupp.equivFunOnFinite h) 0
              simpa [exp3] using this.symm
            simp [MvPolynomial.coeff_monomial, hne]
          · intro h
            simp only [Finset.mem_range, not_lt] at h
            omega
        · rw [ite_eq_right hab, Finset.sum_eq_zero]
          intro γ _
          have hne : δ ≠ exp3 γ a b := by
            intro h
            apply hab
            constructor
            · have := congrFun (congrArg Finsupp.equivFunOnFinite h) 1
              simpa [exp3] using this.symm
            · have := congrFun (congrArg Finsupp.equivFunOnFinite h) 2
              simpa [exp3] using this.symm
          simp [MvPolynomial.coeff_monomial, hne]
      · refine (MvPolynomial.totalDegree_monomial_le δ r).trans ?_
        rw [Finsupp.sum_fintype _ _ (fun i => by simp), Fin.sum_univ_three]
        simp
    -- Left side: expand the shifted monomial.
    have hLHS : (MvPolynomial.aeval (fun i => if i = 0 then
          MvPolynomial.X 0 + MvPolynomial.C t else MvPolynomial.X i)
          (MvPolynomial.monomial δ r)).coeff (exp3 β a b) =
        if a = δ 1 ∧ b = δ 2 then
          r * (t ^ (δ 0 - β) * ((δ 0).choose β : ℝ)) else 0 := by
      rw [MvPolynomial.aeval_monomial]
      simp only [MvPolynomial.algebraMap_apply]
      rw [Finsupp.prod_fintype _ _ (fun i => by simp), Fin.prod_univ_three]
      simp only [ite_true, show ¬((1 : Fin 3) = 0) by decide,
        show ¬((2 : Fin 3) = 0) by decide, ite_false]
      rw [add_pow]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ x : ℕ,
          (MvPolynomial.C ((algebraMap ℝ ℝ) r) * (MvPolynomial.X 0 ^ x *
              MvPolynomial.C t ^ (δ 0 - x) *
              ((δ 0).choose x : MvPolynomial (Fin 3) ℝ) *
              MvPolynomial.X 1 ^ δ 1 * MvPolynomial.X 2 ^ δ 2)).coeff
            (exp3 β a b) =
          if exp3 β a b = exp3 x (δ 1) (δ 2) then
            r * (t ^ (δ 0 - x) * ((δ 0).choose x : ℝ)) else 0 := by
        intro x
        simp only [Algebra.algebraMap_self, RingHom.id_apply,
          MvPolynomial.X_pow_eq_monomial]
        have hsum : Finsupp.single 0 x + Finsupp.single 1 (δ 1) +
            Finsupp.single 2 (δ 2) = exp3 x (δ 1) (δ 2) := by
          ext i
          fin_cases i <;> simp [exp3]
        have hrearr : MvPolynomial.C r *
              ((MvPolynomial.monomial (Finsupp.single 0 x)) 1 *
                MvPolynomial.C t ^ (δ 0 - x) *
                ((δ 0).choose x : MvPolynomial (Fin 3) ℝ) *
                (MvPolynomial.monomial (Finsupp.single 1 (δ 1))) 1 *
                (MvPolynomial.monomial (Finsupp.single 2 (δ 2))) 1) =
            MvPolynomial.C (r * (t ^ (δ 0 - x) * ((δ 0).choose x : ℝ))) *
              ((MvPolynomial.monomial (Finsupp.single 0 x)) 1 *
                (MvPolynomial.monomial (Finsupp.single 1 (δ 1))) 1 *
                (MvPolynomial.monomial (Finsupp.single 2 (δ 2))) 1) := by
          simp only [map_mul, map_pow, map_natCast]
          ring
        rw [hrearr, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial,
          hsum, MvPolynomial.coeff_monomial]
        simp [eq_comm]
      rw [Finset.sum_congr rfl (fun x _ => hterm x)]
      by_cases hab : a = δ 1 ∧ b = δ 2
      · rw [ite_eq_left hab, Finset.sum_eq_single β]
        · rw [ite_eq_left]
          ext i
          fin_cases i <;> simp [exp3, hab.1, hab.2]
        · intro x _ hx
          rw [ite_eq_right]
          intro h
          exact hx (exp3_inj h).1.symm
        · intro hβ
          simp only [Finset.mem_range, not_lt] at hβ
          rw [Nat.choose_eq_zero_of_lt (by omega : δ 0 < β)]
          simp
      · rw [ite_eq_right hab, Finset.sum_eq_zero]
        intro x _
        rw [ite_eq_right]
        intro h
        exact hab ⟨(exp3_inj h).2.1, (exp3_inj h).2.2⟩
    rw [hLHS, hRHS]
    by_cases hab : a = δ 1 ∧ b = δ 2
    · rw [ite_eq_left hab, ite_eq_left hab, Polynomial.taylor_monomial,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    · rw [ite_eq_right hab, ite_eq_right hab]
      simp

/-- Characterization for chunk 3: frame coefficient at the point
`L.pt + t • L.dir` is the Taylor coefficient of `coeffPoly`. In
particular it vanishes for `β < rootMultiplicity t (coeffPoly Q L a b)`
when `coeffPoly Q L a b ≠ 0`, and is nonzero at `β = rootMultiplicity`. -/
theorem frameCoeff_add_dir (Q : MvPolynomial (Fin 3) ℝ) (L : ParamLine)
    (t : ℝ) (a b β : ℕ) :
    frameCoeff Q (L.pt + t • L.dir) (frame L) β a b =
      (Polynomial.taylor t (coeffPoly Q L a b)).coeff β := by
  rw [frameCoeff, framePoly_add_dir, coeff_aeval_shift,
    coeffPoly_eq_coeffPolyOf]

/-- Total degree of a multiindex, as a sum over all coordinates. -/
noncomputable def wgt (μ : Fin 3 →₀ ℕ) : ℕ := ∑ k, μ k

/-- Transverse degree of a multiindex relative to coordinate `i`:
sum of exponents at coordinates other than `i`. -/
noncomputable def transW (i : Fin 3) (μ : Fin 3 →₀ ℕ) : ℕ :=
  ∑ k, if k = i then 0 else μ k

theorem wgt_add (μ ν : Fin 3 →₀ ℕ) : wgt (μ + ν) = wgt μ + wgt ν := by
  simp [wgt, Finset.sum_add_distrib]

theorem transW_add (i : Fin 3) (μ ν : Fin 3 →₀ ℕ) :
    transW i (μ + ν) = transW i μ + transW i ν := by
  simp only [transW, Finsupp.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = i <;> simp [hk]

theorem wgt_eq_transW_add (i : Fin 3) (μ : Fin 3 →₀ ℕ) :
    wgt μ = transW i μ + μ i := by
  have htrans : transW i μ = ∑ k ∈ Finset.univ.erase i, μ k := by
    rw [transW, ← Finset.sum_subset (Finset.erase_subset i Finset.univ)
      (fun k _ hk => by
        simp only [Finset.mem_erase, not_and] at hk
        have hki : k = i := by
          by_contra h
          exact hk h (Finset.mem_univ k)
        simp [hki])]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, true_and] at hk
    simp [hk]
  rw [wgt, htrans, ← Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i),
    add_comm]

theorem exists_coeff_mul_ne_zero {P Q : MvPolynomial (Fin 3) ℝ}
    {ξ : Fin 3 →₀ ℕ} (h : (P * Q).coeff ξ ≠ 0) :
    ∃ μ ν, μ + ν = ξ ∧ P.coeff μ ≠ 0 ∧ Q.coeff ν ≠ 0 := by
  rw [MvPolynomial.coeff_mul] at h
  obtain ⟨⟨μ, ν⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_antidiagonal] at hmem
  exact ⟨μ, ν, hmem, fun hc => hterm (by simp [hc]),
    fun hc => hterm (by simp [hc])⟩

theorem exists_coeff_prod_ne_zero (s : Finset (Fin 3))
    (P : Fin 3 → MvPolynomial (Fin 3) ℝ) {ξ : Fin 3 →₀ ℕ}
    (h : (∏ k ∈ s, P k).coeff ξ ≠ 0) :
    ∃ μ : Fin 3 → Fin 3 →₀ ℕ, (∑ k ∈ s, μ k) = ξ ∧
      ∀ k ∈ s, (P k).coeff (μ k) ≠ 0 := by
  induction s using Finset.induction generalizing ξ with
  | empty =>
    simp only [Finset.prod_empty] at h
    refine ⟨fun _ => 0, ?_, fun k hk => absurd hk (Finset.notMem_empty k)⟩
    simp only [Finset.sum_empty]
    by_contra hξ
    apply h
    rw [MvPolynomial.coeff_one, if_neg hξ]
  | insert a s has ih =>
    rw [Finset.prod_insert has] at h
    obtain ⟨μ, ν, hμν, hμ, hν⟩ := exists_coeff_mul_ne_zero h
    obtain ⟨μs, hsum, hcoeff⟩ := ih hν
    refine ⟨Function.update μs a μ, ?_, ?_⟩
    · have hupd : ∀ k ∈ s, Function.update μs a μ k = μs k :=
        fun k hk => Function.update_of_ne
          (fun hka : k = a => has (hka ▸ hk)) μ μs
      rw [Finset.sum_insert has, Function.update_self,
        Finset.sum_congr rfl hupd, hsum]
      exact hμν
    · intro k hk
      by_cases hka : k = a
      · subst hka
        rwa [Function.update_self]
      · rw [Function.update_of_ne hka]
        exact hcoeff k (Finset.mem_of_mem_insert_of_ne hk hka)

theorem transW_pow_ge (i : Fin 3) {P : MvPolynomial (Fin 3) ℝ} {a : ℕ}
    (hP : ∀ μ, P.coeff μ ≠ 0 → a ≤ transW i μ) :
    ∀ (n : ℕ) {ξ : Fin 3 →₀ ℕ}, (P ^ n).coeff ξ ≠ 0 →
      n * a ≤ transW i ξ := by
  intro n
  induction n with
  | zero =>
    intro ξ _
    simp
  | succ n ih =>
    intro ξ hξ
    rw [pow_succ] at hξ
    obtain ⟨μ, ν, hμν, hμ, hν⟩ := exists_coeff_mul_ne_zero hξ
    have h1 := ih hμ
    have h2 := hP ν hν
    rw [← hμν, transW_add]
    have : (n + 1) * a = n * a + a := by ring
    omega

theorem wgt_pow_eq {P : MvPolynomial (Fin 3) ℝ}
    (hP : ∀ μ, P.coeff μ ≠ 0 → wgt μ = 1) :
    ∀ (n : ℕ) {ξ : Fin 3 →₀ ℕ}, (P ^ n).coeff ξ ≠ 0 → wgt ξ = n := by
  intro n
  induction n with
  | zero =>
    intro ξ hξ
    simp only [pow_zero] at hξ
    rw [MvPolynomial.coeff_one] at hξ
    by_cases hξ0 : (0 : Fin 3 →₀ ℕ) = ξ
    · subst hξ0
      simp [wgt]
    · rw [if_neg hξ0] at hξ
      exact absurd rfl hξ
  | succ n ih =>
    intro ξ hξ
    rw [pow_succ] at hξ
    obtain ⟨μ, ν, hμν, hμ, hν⟩ := exists_coeff_mul_ne_zero hξ
    have h1 := ih hμ
    have h2 := hP ν hν
    rw [← hμν, wgt_add, h1, h2]

theorem exists_of_coeff_linearForm_ne_zero (c : Fin 3 → ℝ)
    {μ : Fin 3 →₀ ℕ}
    (h : (∑ k, MvPolynomial.C (c k) * MvPolynomial.X k).coeff μ ≠ 0) :
    ∃ k, c k ≠ 0 ∧ μ = Finsupp.single k 1 := by
  rw [MvPolynomial.coeff_sum] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hk
  by_cases hμ : Finsupp.single k 1 = μ
  · refine ⟨k, ?_, hμ.symm⟩
    simp [hμ] at hk
    exact hk
  · simp [hμ] at hk

theorem wgt_sum (s : Finset (Fin 3)) (μ : Fin 3 → Fin 3 →₀ ℕ) :
    wgt (∑ k ∈ s, μ k) = ∑ k ∈ s, wgt (μ k) := by
  simp only [wgt, Finsupp.finsetSum_apply]
  exact Finset.sum_comm

theorem transW_sum (i : Fin 3) (s : Finset (Fin 3))
    (μ : Fin 3 → Fin 3 →₀ ℕ) :
    transW i (∑ k ∈ s, μ k) = ∑ k ∈ s, transW i (μ k) := by
  simp only [transW, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = i <;> simp [hk]

theorem wgt_single (k : Fin 3) : wgt (Finsupp.single k 1) = 1 := by
  simp [wgt]

theorem transW_single_ne {i k : Fin 3} (h : k ≠ i) :
    transW i (Finsupp.single k 1) = 1 := by
  rw [transW, Finset.sum_eq_single k]
  · simp [h]
  · intro j _ hjk
    by_cases hji : j = i
    · simp [hji]
    · simp [Finsupp.single_apply, hjk]
  · simp

/-- Expansion in a frame with nonzero determinant exists. -/
theorem exists_expansion {w : Fin 3 → Pt}
    (hw : Matrix.det (Matrix.of w) ≠ 0) (y : Pt) :
    ∃ c : Fin 3 → ℝ, y = ∑ j, c j • w j := by
  have hinj : Function.Injective (Matrix.toLin' (Matrix.of w).transpose) := by
    intro x₁ x₂ h
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at h
    apply Matrix.mulVec_injective_of_det_ne_zero _ h
    rwa [Matrix.det_transpose]
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hinj y
  refine ⟨c, ?_⟩
  rw [← hc, Matrix.toLin'_apply]
  ext m
  simp [Matrix.mulVec, (· ⬝ᵥ ·), Finset.sum_apply, mul_comm]

/-- Expansion coefficients in a frame are unique. -/
theorem expansion_unique {w : Fin 3 → Pt}
    (hw : Matrix.det (Matrix.of w) ≠ 0) {c d : Fin 3 → ℝ}
    (h : ∑ j, c j • w j = ∑ j, d j • w j) : c = d := by
  have hmul : Matrix.mulVec (Matrix.of w).transpose c =
      Matrix.mulVec (Matrix.of w).transpose d := by
    ext m
    have hm := congrFun h m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm
    simp only [Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply,
      (· ⬝ᵥ ·)]
    calc ∑ i, w i m * c i = ∑ i, c i * w i m :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ∑ i, d i * w i m := hm
      _ = ∑ i, w i m * d i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
  apply Matrix.mulVec_injective_of_det_ne_zero _ hmul
  rwa [Matrix.det_transpose]

/-- Changing frames is a linear substitution in the Taylor expansion. -/
theorem framePoly_subst (Q : MvPolynomial (Fin 3) ℝ) (p : Pt)
    {w v : Fin 3 → Pt} {B : Fin 3 → Fin 3 → ℝ}
    (hB : ∀ k, v k = ∑ j, B j k • w j) :
    framePoly Q p v =
      MvPolynomial.aeval (fun j => ∑ k, MvPolynomial.C (B j k) *
        MvPolynomial.X k) (framePoly Q p w) := by
  rw [framePoly, framePoly, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1
  apply congrArg MvPolynomial.aeval
  funext m
  simp only [map_add, map_sum, MvPolynomial.aeval_C, map_mul,
    MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hvk : v k m = ∑ j, B j k * w j m := by
    have := congrFun (hB k) m
    simpa [Finset.sum_apply] using this
  rw [hvk, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul]
  ring

theorem coeff_aeval_monomial_eq_zero_of_transW_lt (i : Fin 3)
    (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ j, j ≠ 0 → B j i = 0)
    {δ : Fin 3 →₀ ℕ} {r : ℝ} {αbar : Fin 3 →₀ ℕ}
    (h : transW i αbar < δ 1 + δ 2) :
    (MvPolynomial.aeval (fun j => ∑ k, MvPolynomial.C (B j k) *
      MvPolynomial.X k) (MvPolynomial.monomial δ r)).coeff αbar = 0 := by
  by_contra hne
  rw [MvPolynomial.aeval_monomial] at hne
  simp only [MvPolynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply] at hne
  rw [MvPolynomial.coeff_C_mul] at hne
  have hprod : (δ.prod fun j e => (∑ k, MvPolynomial.C (B j k) *
      MvPolynomial.X k) ^ e).coeff αbar ≠ 0 :=
    fun hc => hne (by rw [hc, mul_zero])
  rw [Finsupp.prod_fintype _ _ (fun j => by simp)] at hprod
  obtain ⟨μ, hsum, hcoeff⟩ := exists_coeff_prod_ne_zero Finset.univ _ hprod
  have htrans : transW i αbar = ∑ k, transW i (μ k) := by
    rw [← hsum, transW_sum]
  have hge : ∀ k, δ k * (if k = 0 then 0 else 1) ≤ transW i (μ k) := by
    intro k
    refine transW_pow_ge i (a := if k = 0 then 0 else 1) ?_ (δ k)
      (hcoeff k (Finset.mem_univ k))
    intro ν hν
    by_cases hk : k = 0
    · simp [hk]
    · obtain ⟨m, hmB, rfl⟩ := exists_of_coeff_linearForm_ne_zero (B k) hν
      have hmi : m ≠ i := fun hmi => hmB (hmi ▸ hB k hk)
      simp [hk, transW_single_ne hmi]
  rw [Fin.sum_univ_three] at htrans
  have h0 := hge 0
  have h1 := hge 1
  have h2 := hge 2
  simp at h0 h1 h2
  omega

/-- If all frame coefficients of transverse degree `< T` vanish, so does
the witness coefficient `αbar` when its transverse degree is `< T`.
Here `B` expresses the witness frame in the line frame; `B j i = 0` for
`j ≠ 0` says the transverse frame coordinates do not see `X i`. -/
theorem coeff_aeval_eq_zero_of_transW_lt (i : Fin 3)
    (G : MvPolynomial (Fin 3) ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ j, j ≠ 0 → B j i = 0) {T : ℕ}
    (hG : ∀ γ, γ 1 + γ 2 < T → G.coeff γ = 0)
    {αbar : Fin 3 →₀ ℕ} (hα : transW i αbar < T) :
    (MvPolynomial.aeval (fun j => ∑ k, MvPolynomial.C (B j k) *
      MvPolynomial.X k) G).coeff αbar = 0 := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro γ hγ
  rw [MvPolynomial.mem_support_iff] at hγ
  have hγT : T ≤ γ 1 + γ 2 := by
    by_contra hlt
    exact hγ (hG γ (by omega))
  exact coeff_aeval_monomial_eq_zero_of_transW_lt i B hB (by omega)

/-- A nonzero coefficient after a linear substitution comes from a
nonzero coefficient of the same total degree before substitution. -/
theorem exists_coeff_of_coeff_aeval_linearForm_ne_zero
    (F : MvPolynomial (Fin 3) ℝ) (A : Fin 3 → Fin 3 → ℝ)
    {γ : Fin 3 →₀ ℕ}
    (h : (MvPolynomial.aeval (fun k => ∑ j, MvPolynomial.C (A k j) *
      MvPolynomial.X j) F).coeff γ ≠ 0) :
    ∃ α, F.coeff α ≠ 0 ∧ wgt α = wgt γ := by
  conv_lhs at h => rw [F.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum] at h
  obtain ⟨δ, hδmem, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.mem_support_iff] at hδmem
  refine ⟨δ, hδmem, ?_⟩
  rw [MvPolynomial.aeval_monomial] at hδ
  simp only [MvPolynomial.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply] at hδ
  rw [MvPolynomial.coeff_C_mul] at hδ
  have hprod : (δ.prod fun k e => (∑ j, MvPolynomial.C (A k j) *
      MvPolynomial.X j) ^ e).coeff γ ≠ 0 :=
    fun hc => hδ (by rw [hc, mul_zero])
  rw [Finsupp.prod_fintype _ _ (fun k => by simp)] at hprod
  obtain ⟨μ, hsum, hcoeff⟩ := exists_coeff_prod_ne_zero Finset.univ _ hprod
  have hwgt : wgt γ = ∑ k, wgt (μ k) := by
    rw [← hsum, wgt_sum]
  have heach : ∀ k, wgt (μ k) = δ k := by
    intro k
    refine wgt_pow_eq (P := ∑ j, MvPolynomial.C (A k j) *
      MvPolynomial.X j) ?_ (δ k) (hcoeff k (Finset.mem_univ k))
    intro ν hν
    obtain ⟨m, -, rfl⟩ := exists_of_coeff_linearForm_ne_zero (A k) hν
    exact wgt_single m
  rw [hwgt]
  simp only [heach]
  rfl

/-- Key lower bound (Zhang): if `αbar` is a lowest-total-degree nonzero
Taylor coefficient of `Q` at `p` in the witness frame `v`, and `v i` is
the direction of the line `L` through `p`, then the residual
multiplicity of `Q` along `L` at `p` is at least `αbar i`. -/
theorem le_residualMult_of_minimal (Q : MvPolynomial (Fin 3) ℝ)
    (hQ : Q ≠ 0) (L : ParamLine) (p : Pt) (hp : p ∈ L.carrier)
    (v : Fin 3 → Pt) (hv : Matrix.det (Matrix.of v) ≠ 0)
    (i : Fin 3) (hi : v i = L.dir)
    (αbar : Fin 3 →₀ ℕ)
    (hα : (framePoly Q p v).coeff αbar ≠ 0)
    (hmin : ∀ α : Fin 3 →₀ ℕ, (framePoly Q p v).coeff α ≠ 0 →
      αbar.sum (fun _ e => e) ≤ α.sum (fun _ e => e)) :
    αbar i ≤ residualMult Q L p := by
  obtain ⟨t, ht⟩ := hp
  -- Claim A: transverseOrder ≤ transW i αbar.
  have claimA : transverseOrder Q L ≤ transW i αbar := by
    by_contra hlt
    push Not at hlt
    -- Express the witness frame in the line frame.
    choose B hB using fun k => exists_expansion (frame_det L) (v k)
    -- B k j is the j-th line-frame coefficient of v k; transpose it.
    have hB' : ∀ k, v k = ∑ j, B k j • frame L j := hB
    have hBi : ∀ j, j ≠ 0 → B i j = 0 := by
      intro j hj
      have hexp : ∑ j, B i j • frame L j =
          ∑ j, (if j = 0 then (1 : ℝ) else 0) • frame L j := by
        rw [← hB' i, hi, ← frame_zero L, Fin.sum_univ_three]
        simp
      have huniq := expansion_unique (frame_det L) hexp
      have := congrFun huniq j
      simpa [hj] using this
    -- Frame coefficients of transverse degree < transverseOrder vanish at p.
    have hG : ∀ γ : Fin 3 →₀ ℕ, γ 1 + γ 2 < transverseOrder Q L →
        (framePoly Q p (frame L)).coeff γ = 0 := by
      intro γ hγ
      have hcoeff : coeffPoly Q L (γ 1) (γ 2) = 0 := by
        by_contra hne
        have hle : transverseOrder Q L ≤ γ 1 + γ 2 :=
          Nat.sInf_le ⟨γ 1, γ 2, rfl, hne⟩
        omega
      have hexp : exp3 (γ 0) (γ 1) (γ 2) = γ := by
        ext j
        fin_cases j <;> rfl
      have hfc : frameCoeff Q p (frame L) (γ 0) (γ 1) (γ 2) = 0 := by
        rw [ht, frameCoeff_add_dir, hcoeff]
        simp
      rwa [frameCoeff, hexp] at hfc
    apply hα
    rw [framePoly_subst Q p (w := frame L) (v := v)
      (B := fun j k => B k j) hB']
    exact coeff_aeval_eq_zero_of_transW_lt i _ (fun j k => B k j)
      (fun j hj => hBi j hj) hG hlt
  -- Claim B: some nonzero witness coefficient has total degree
  -- residualMult + transverseOrder.
  obtain ⟨α, hαne, hαwgt⟩ :
      ∃ α, (framePoly Q p v).coeff α ≠ 0 ∧
        wgt α = residualMult Q L p + transverseOrder Q L := by
    -- Residual multiplicity is attained.
    obtain ⟨a₀, b₀, hab₀, hq₀⟩ := exists_transverseOrder_attaining hQ L
    have hne : {n | ∃ t, p = L.pt + t • L.dir ∧ ∃ a b,
        a + b = transverseOrder Q L ∧ coeffPoly Q L a b ≠ 0 ∧
        Polynomial.rootMultiplicity t (coeffPoly Q L a b) = n}.Nonempty :=
      ⟨_, t, ht, a₀, b₀, hab₀, hq₀, rfl⟩
    obtain ⟨t', ht'p, a, b, hab, hq, hroot⟩ :
        residualMult Q L p ∈ {n | ∃ t, p = L.pt + t • L.dir ∧ ∃ a b,
          a + b = transverseOrder Q L ∧ coeffPoly Q L a b ≠ 0 ∧
          Polynomial.rootMultiplicity t (coeffPoly Q L a b) = n} :=
      Nat.sInf_mem hne
    -- The corresponding line-frame coefficient at p is nonzero.
    have hfc : frameCoeff Q p (frame L) (residualMult Q L p) a b ≠ 0 := by
      have hfc' := frameCoeff_add_dir Q L t' a b (residualMult Q L p)
      rw [← ht'p] at hfc'
      rw [hfc', Polynomial.taylor_apply,
        ← hroot, Polynomial.rootMultiplicity_eq_natTrailingDegree]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr
        (fun hc => hq (by
          have := congrArg (Polynomial.comp · (Polynomial.X +
            Polynomial.C (-t'))) hc
          simpa [Polynomial.comp_assoc] using this))
    -- Express the line frame in the witness frame and substitute back.
    choose A hA using fun j => exists_expansion hv (frame L j)
    have hsubst : framePoly Q p (frame L) =
        MvPolynomial.aeval (fun k => ∑ j, MvPolynomial.C (A j k) *
          MvPolynomial.X j) (framePoly Q p v) :=
      framePoly_subst Q p (w := v) (v := frame L)
        (B := fun k j => A j k) hA
    obtain ⟨α, hαne, hαwgt⟩ :=
      exists_coeff_of_coeff_aeval_linearForm_ne_zero (framePoly Q p v)
        (fun k j => A j k) (γ := exp3 (residualMult Q L p) a b)
        (by rwa [← hsubst])
    refine ⟨α, hαne, ?_⟩
    rw [hαwgt]
    simp only [wgt, Fin.sum_univ_three, exp3_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    omega
  -- Combine.
  have hsum : ∀ μ : Fin 3 →₀ ℕ, μ.sum (fun _ e => e) = wgt μ := by
    intro μ
    rw [wgt, Finsupp.sum_fintype _ _ (fun k => rfl)]
  have hmin' := hmin α hαne
  rw [hsum, hsum, hαwgt, wgt_eq_transW_add i αbar] at hmin'
  omega

/-- Counting helper: points assigned to lines of one family, each with
residual multiplicity at least the family size, are few. -/
private theorem assigned_card_mul_le {ι : Type*} (Q : MvPolynomial (Fin 3) ℝ)
    (hQ : Q ≠ 0) (s : Finset ι) (L : ι → ParamLine) (wit : Pt → ι)
    (A : Finset Pt)
    (hwit : ∀ p ∈ A, wit p ∈ s ∧ p ∈ (L (wit p)).carrier ∧
      s.card ≤ residualMult Q (L (wit p)) p) :
    A.card * s.card ≤ s.card * Q.totalDegree := by
  classical
  calc A.card * s.card = ∑ _p ∈ A, s.card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ p ∈ A, residualMult Q (L (wit p)) p :=
        Finset.sum_le_sum fun p hp => (hwit p hp).2.2
    _ = ∑ idx ∈ s, ∑ p ∈ A.filter (fun p => wit p = idx),
          residualMult Q (L (wit p)) p :=
        (Finset.sum_fiberwise_of_maps_to
          (f := fun p => residualMult Q (L (wit p)) p)
          (fun p hp => (hwit p hp).1)).symm
    _ ≤ ∑ _idx ∈ s, Q.totalDegree := by
        apply Finset.sum_le_sum
        intro idx _
        have hconv : ∑ p ∈ A.filter (fun p => wit p = idx),
              residualMult Q (L (wit p)) p =
            ∑ p ∈ A.filter (fun p => wit p = idx),
              residualMult Q (L idx) p :=
          Finset.sum_congr rfl fun p hp => by
            rw [(Finset.mem_filter.mp hp).2]
        rw [hconv]
        refine sum_residualMult_le Q hQ (L idx) _ ?_
        intro p hp
        have hpA := (Finset.mem_filter.mp hp).1
        have hEq := (Finset.mem_filter.mp hp).2
        have hcar := (hwit p hpA).2.1
        rwa [hEq] at hcar
    _ = s.card * Q.totalDegree := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Headline: `|J|² ≤ 729 * N₁ * N₂ * N₃`. -/
theorem multijoints_bound {ι₁ ι₂ ι₃ : Type*} (s₁ : Finset ι₁)
    (s₂ : Finset ι₂) (s₃ : Finset ι₃) (L₁ : ι₁ → ParamLine)
    (L₂ : ι₂ → ParamLine) (L₃ : ι₃ → ParamLine) (J : Finset Pt)
    (hJ : ∀ p ∈ J, IsMultijoint s₁ s₂ s₃ L₁ L₂ L₃ p) :
    J.card ^ 2 ≤ 729 * s₁.card * s₂.card * s₃.card := by
  classical
  by_cases hJ0 : J.card = 0
  · simp [hJ0]
  have hJpos : 0 < J.card := Nat.pos_of_ne_zero hJ0
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hJpos
  obtain ⟨i₀, hi₀, j₀, hj₀, k₀, hk₀, -, -, -, -⟩ := hJ p₀ hp₀
  -- Witness lines at each point of `J` (defaults outside `J`).
  have hex : ∀ p : Pt, ∃ i j k, p ∈ J →
      i ∈ s₁ ∧ j ∈ s₂ ∧ k ∈ s₃ ∧ p ∈ (L₁ i).carrier ∧
      p ∈ (L₂ j).carrier ∧ p ∈ (L₃ k).carrier ∧
      Matrix.det (Matrix.of ![ (L₁ i).dir, (L₂ j).dir, (L₃ k).dir ]) ≠ 0 := by
    intro p
    by_cases hp : p ∈ J
    · obtain ⟨i, hi, j, hj, k, hk, h1, h2, h3, hdet⟩ := hJ p hp
      exact ⟨i, j, k, fun _ => ⟨hi, hj, hk, h1, h2, h3, hdet⟩⟩
    · exact ⟨i₀, j₀, k₀, fun h => absurd h hp⟩
  choose iw jw kw hw using hex
  set v : Pt → Fin 3 → Pt :=
    fun p => ![ (L₁ (iw p)).dir, (L₂ (jw p)).dir, (L₃ (kw p)).dir ] with hv
  -- Minimal `m` with `|J| * N₁ * N₂ * N₃ < (m+1)³`.
  have hexm : ∃ m, J.card * s₁.card * s₂.card * s₃.card < (m + 1) ^ 3 :=
    ⟨J.card * s₁.card * s₂.card * s₃.card,
      lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_self_pow (by norm_num) _)⟩
  set m := Nat.find hexm with hmdef
  have hm : J.card * s₁.card * s₂.card * s₃.card < (m + 1) ^ 3 :=
    Nat.find_spec hexm
  have hm3 : m ^ 3 ≤ J.card * s₁.card * s₂.card * s₃.card := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hm']
      by_contra h
      push Not at h
      exact Nat.find_min hexm (show m' < Nat.find hexm by omega) h
  obtain ⟨Q, hQ, hQdeg, hvan⟩ :=
    exists_taylor_vanishing J v s₁.card s₂.card s₃.card m hm
  -- Lowest-degree nonzero Taylor coefficient at each `p ∈ J`.
  have hexα : ∀ p : Pt, ∃ α : Fin 3 →₀ ℕ, p ∈ J →
      (framePoly Q p (v p)).coeff α ≠ 0 ∧
      ∀ β : Fin 3 →₀ ℕ, (framePoly Q p (v p)).coeff β ≠ 0 →
        α.sum (fun _ e => e) ≤ β.sum (fun _ e => e) := by
    intro p
    by_cases hp : p ∈ J
    · have hdet : Matrix.det (Matrix.of (v p)) ≠ 0 := (hw p hp).2.2.2.2.2.2
      have hne := framePoly_ne_zero hQ p hdet
      obtain ⟨α₀, hα₀⟩ : ∃ α, (framePoly Q p (v p)).coeff α ≠ 0 := by
        by_contra h
        push Not at h
        apply hne
        ext α
        simp [h α]
      have hS : {n | ∃ α, (framePoly Q p (v p)).coeff α ≠ 0 ∧
          α.sum (fun _ e => e) = n}.Nonempty :=
        ⟨_, α₀, hα₀, rfl⟩
      obtain ⟨α, hα, hsum⟩ := Nat.sInf_mem hS
      refine ⟨α, fun _ => ⟨hα, fun β hβ => ?_⟩⟩
      rw [hsum]
      exact Nat.sInf_le ⟨β, hβ, rfl⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose αbar hαbar using hexα
  -- Some coordinate of `αbar p` reaches the family size.
  have hexc : ∀ p : Pt, ∃ c : Fin 3, p ∈ J →
      ![s₁.card, s₂.card, s₃.card] c ≤ αbar p c := by
    intro p
    by_cases hp : p ∈ J
    · by_contra h
      push Not at h
      have h0 : αbar p 0 < s₁.card := by
        have hlt := (h 0).2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons] at hlt
        omega
      have h1 : αbar p 1 < s₂.card := by
        have hlt := (h 1).2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons] at hlt
        omega
      have h2 : αbar p 2 < s₃.card := by
        have hlt := (h 2).2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons] at hlt
        omega
      exact (hαbar p hp).1 (hvan p hp (αbar p) h0 h1 h2)
    · exact ⟨0, fun h => absurd h hp⟩
  choose c hc using hexc
  -- Pigeonhole over the three families.
  set A : Fin 3 → Finset Pt := fun f => J.filter (fun p => c p = f) with hA
  have hsumA : ∑ f, (A f).card = J.card := by
    have h := Finset.sum_fiberwise_of_maps_to (s := J) (t := Finset.univ)
      (g := c) (f := fun _ => 1) (fun p _ => Finset.mem_univ (c p))
    simpa [hA] using h
  obtain ⟨f, hf⟩ : ∃ f, J.card ≤ 3 * (A f).card := by
    by_contra h
    push Not at h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [Fin.sum_univ_three] at hsumA
    omega
  -- Bound the chosen family.
  have hcount : (A f).card ≤ 3 * m := by
    fin_cases f
    · have hle := assigned_card_mul_le Q hQ s₁ L₁ iw (A 0) (by
        intro p hp
        have hpJ : p ∈ J := (Finset.mem_filter.mp hp).1
        have hcp : c p = 0 := (Finset.mem_filter.mp hp).2
        have hw' := hw p hpJ
        refine ⟨hw'.1, hw'.2.2.2.1, ?_⟩
        have hge : s₁.card ≤ αbar p 0 := by
          have := hc p hpJ
          rw [hcp] at this
          simpa using this
        refine hge.trans ?_
        exact le_residualMult_of_minimal Q hQ (L₁ (iw p)) p hw'.2.2.2.1
          (v p) hw'.2.2.2.2.2.2 0 rfl (αbar p) (hαbar p hpJ).1
          (hαbar p hpJ).2)
      have hspos : 0 < s₁.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
      refine le_of_mul_le_mul_left ?_ hspos
      calc s₁.card * (A 0).card = (A 0).card * s₁.card := by ring
        _ ≤ s₁.card * Q.totalDegree := hle
        _ ≤ s₁.card * (3 * m) := Nat.mul_le_mul_left _ hQdeg
    · have hle := assigned_card_mul_le Q hQ s₂ L₂ jw (A 1) (by
        intro p hp
        have hpJ : p ∈ J := (Finset.mem_filter.mp hp).1
        have hcp : c p = 1 := (Finset.mem_filter.mp hp).2
        have hw' := hw p hpJ
        refine ⟨hw'.2.1, hw'.2.2.2.2.1, ?_⟩
        have hge : s₂.card ≤ αbar p 1 := by
          have := hc p hpJ
          rw [hcp] at this
          simpa using this
        refine hge.trans ?_
        exact le_residualMult_of_minimal Q hQ (L₂ (jw p)) p hw'.2.2.2.2.1
          (v p) hw'.2.2.2.2.2.2 1 rfl (αbar p) (hαbar p hpJ).1
          (hαbar p hpJ).2)
      have hspos : 0 < s₂.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
      refine le_of_mul_le_mul_left ?_ hspos
      calc s₂.card * (A 1).card = (A 1).card * s₂.card := by ring
        _ ≤ s₂.card * Q.totalDegree := hle
        _ ≤ s₂.card * (3 * m) := Nat.mul_le_mul_left _ hQdeg
    · have hle := assigned_card_mul_le Q hQ s₃ L₃ kw (A 2) (by
        intro p hp
        have hpJ : p ∈ J := (Finset.mem_filter.mp hp).1
        have hcp : c p = 2 := (Finset.mem_filter.mp hp).2
        have hw' := hw p hpJ
        refine ⟨hw'.2.2.1, hw'.2.2.2.2.2.1, ?_⟩
        have hge : s₃.card ≤ αbar p 2 := by
          have := hc p hpJ
          rw [hcp] at this
          simpa using this
        refine hge.trans ?_
        exact le_residualMult_of_minimal Q hQ (L₃ (kw p)) p hw'.2.2.2.2.2.1
          (v p) hw'.2.2.2.2.2.2 2 rfl (αbar p) (hαbar p hpJ).1
          (hαbar p hpJ).2)
      have hspos : 0 < s₃.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
      refine le_of_mul_le_mul_left ?_ hspos
      calc s₃.card * (A 2).card = (A 2).card * s₃.card := by ring
        _ ≤ s₃.card * Q.totalDegree := hle
        _ ≤ s₃.card * (3 * m) := Nat.mul_le_mul_left _ hQdeg
  have h9 : J.card ≤ 9 * m := by omega
  -- Cube and cancel.
  have hcube : J.card ^ 3 ≤ 729 * m ^ 3 := by
    calc J.card ^ 3 ≤ (9 * m) ^ 3 := Nat.pow_le_pow_left h9 3
      _ = 729 * m ^ 3 := by ring
  have hmul : J.card * J.card ^ 2 ≤
      J.card * (729 * s₁.card * s₂.card * s₃.card) := by
    calc J.card * J.card ^ 2 = J.card ^ 3 := by ring
      _ ≤ 729 * m ^ 3 := hcube
      _ ≤ 729 * (J.card * s₁.card * s₂.card * s₃.card) :=
          Nat.mul_le_mul_left _ hm3
      _ = J.card * (729 * s₁.card * s₂.card * s₃.card) := by ring
  exact le_of_mul_le_mul_left hmul hJpos

/-- Non-vacuity: the origin is a multijoint of the three coordinate axes,
one family per axis. -/
theorem isMultijoint_origin_axes :
    IsMultijoint {0} {1} {2} axisLine axisLine axisLine 0 := by
  refine ⟨0, by simp, 1, by simp, 2, by simp, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, by simp [axisLine]⟩
  · exact ⟨0, by simp [axisLine]⟩
  · exact ⟨0, by simp [axisLine]⟩
  · simp [axisLine, Matrix.det_fin_three]

end Joints

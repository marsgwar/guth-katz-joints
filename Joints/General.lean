import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic

/-!
# The joints theorem in general dimension

Phase 3: indexed lines in `ℝ^d`, `d ≥ 2`, any finite set `J` of joints,
explicit integer bound `|J|^(d-1) ≤ d^d * N^d`. At `d = 3` this is the
phase 1 headline `|J|² ≤ 27 * N³` (see `Joints/Basic.lean`, untouched).

Design: `~/workspace/joints-phase3-design.md` (Dec 14, 2026).

Complete: all three steps are proved, no `sorry`s.
1. `exists_vanishing_monomial_box_gen` — dimension counting.
2. `exists_sparse_line_gen` — minimal-degree polynomial argument.
3. `joints_bound_gen` — removal counting.
Non-vacuity sanity check at the bottom is proved.
-/

namespace Joints.General

/-- Points of `ℝ^d`. -/
abbrev PtD (d : ℕ) := Fin d → ℝ

/-- A parametrized line in `ℝ^d`: a point and a nonzero direction. -/
structure ParamLineD (d : ℕ) where
  pt : PtD d
  dir : PtD d
  dir_ne : dir ≠ 0

/-- The carrier set of a parametrized line. -/
def ParamLineD.carrier {d : ℕ} (L : ParamLineD d) : Set (PtD d) :=
  {p | ∃ t : ℝ, p = L.pt + t • L.dir}

/-- `p` is a joint of the family `L` indexed by `s`: `d` distinct indices
in `s` whose lines pass through `p` with linearly independent directions,
witnessed by a nonzero determinant. -/
def IsJointD {d : ℕ} {ι : Type*} (s : Finset ι) (L : ι → ParamLineD d)
    (p : PtD d) : Prop :=
  ∃ f : Fin d → ι, Function.Injective f ∧ (∀ i, f i ∈ s) ∧
    (∀ i, p ∈ (L (f i)).carrier) ∧
    Matrix.det (Matrix.of fun i => (L (f i)).dir) ≠ 0

/-- Dimension counting: if `|J| < (m+1)^d` there is a nonzero polynomial of
total degree at most `d * m` vanishing on `J`. -/
theorem exists_vanishing_monomial_box_gen {d : ℕ} (J : Finset (PtD d))
    (m : ℕ) (hJ : J.card < (m + 1) ^ d) :
    ∃ P : MvPolynomial (Fin d) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d * m ∧
      ∀ p ∈ J, MvPolynomial.eval p P = 0 := by
  classical
  -- Exponent vectors in the box `a, b, c ≤ m`.
  set exp : (Fin d → Fin (m + 1)) → (Fin d →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i).val) with hexp
  have hexp_apply : ∀ (e : Fin d → Fin (m + 1)) (i : Fin d), exp e i = (e i).val :=
    fun e i => rfl
  have hexp_inj : Function.Injective exp := by
    intro e₁ e₂ h
    funext i
    apply Fin.ext
    have := congrFun (congrArg Finsupp.equivFunOnFinite h) i
    simpa [hexp] using this
  -- The polynomial with coefficient function `c`.
  set P : ((Fin d → Fin (m + 1)) → ℝ) → MvPolynomial (Fin d) ℝ :=
    fun c => ∑ e, c e • MvPolynomial.monomial (exp e) 1 with hP
  -- Evaluation at the points of `J`, as a linear map.
  set Φ : ((Fin d → Fin (m + 1)) → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun c p => MvPolynomial.eval p.1 (P c)
      map_add' := by
        intro c d
        funext p
        simp [hP, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := by
        intro a c
        funext p
        simp [hP, Pi.smul_apply, Finset.mul_sum, mul_assoc] } with hΦ
  -- Dimension count: domain dimension `(m+1)^d` exceeds codomain `|J|`.
  have hfin : Module.finrank ℝ (J → ℝ) <
      Module.finrank ℝ ((Fin d → Fin (m + 1)) → ℝ) := by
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
  · -- Total degree bound: each monomial has degree at most `d*m`.
    apply MvPolynomial.totalDegree_finsetSum_le
    intro e _
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
    calc ∑ i, (exp e) i = ∑ i, (e i).val := Finset.sum_congr rfl fun i _ => hexp_apply e i
      _ ≤ ∑ _i : Fin d, m :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (e i).isLt
      _ = d * m := by simp [Finset.sum_const, Finset.card_univ]
  · -- Vanishing on `J` is exactly kernel membership.
    intro p hp
    have := congrFun hc_ker ⟨p, hp⟩
    simpa [Φ] using this

/-- Partial differentiation drops total degree by at least one
(with truncated subtraction, so the constant case reads `0 ≤ 0`). -/
private theorem totalDegree_pderiv_le_gen {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [MvPolynomial.mem_support_iff] at hs
  rw [MvPolynomial.coeff_pderiv] at hs
  have hcoeff : P.coeff (s + Finsupp.single i 1) ≠ 0 :=
    fun h => hs (by rw [h, zero_mul])
  have hmem : s + Finsupp.single i 1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr hcoeff
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (s + Finsupp.single i 1).sum (fun _ e => e)
      = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),
      Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have : (∑ j, (s + Finsupp.single i 1 : Fin d →₀ ℕ) j)
        = (∑ j, s j) + ∑ j, Finsupp.single i 1 j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp [Finsupp.add_apply]
    rw [this]
    simp
  omega

/-- A polynomial over `ℝ` all of whose partial derivatives vanish is
constant. Characteristic zero is essential. -/
private theorem eq_C_of_forall_pderiv_eq_zero_gen {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (h : ∀ i, MvPolynomial.pderiv i P = 0) :
    P = MvPolynomial.C (P.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hm (Finsupp.ext hcon)
    have hsplit : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
      · simp [hji]
    have hcoeff := MvPolynomial.coeff_pderiv (i := i) P (m - Finsupp.single i 1)
    rw [h i, hsplit] at hcoeff
    simp at hcoeff
    have hcoeff0 : P.coeff m = 0 := by
      rcases hcoeff with h1 | h1
      · exact h1
      · have hnn : (0 : ℝ) ≤ ((m i - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    simp [hcoeff0, show ¬ (0 : Fin d →₀ ℕ) = m from fun h0 => hm h0.symm]

/-- Restriction of a multivariate polynomial to a parametrized line,
as a univariate polynomial in the parameter. -/
private noncomputable def lineRestrict_gen {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (L : ParamLineD d) :
    Polynomial ℝ :=
  MvPolynomial.aeval (fun i => Polynomial.C (L.pt i) + Polynomial.C (L.dir i) * Polynomial.X) P

private theorem lineRestrict_gen_C {d : ℕ} (a : ℝ) (L : ParamLineD d) :
    lineRestrict_gen (MvPolynomial.C a) L = Polynomial.C a := by
  simp [lineRestrict_gen]

private theorem lineRestrict_gen_X {d : ℕ} (i : Fin d) (L : ParamLineD d) :
    lineRestrict_gen (MvPolynomial.X i) L
      = Polynomial.C (L.pt i) + Polynomial.C (L.dir i) * Polynomial.X := by
  simp [lineRestrict_gen]

/-- Evaluating the restriction at `t` is evaluating `P` at the point
`L.pt + t • L.dir` on the line. -/
private theorem eval_lineRestrict_gen {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (L : ParamLineD d)
    (t : ℝ) :
    Polynomial.eval t (lineRestrict_gen P L)
      = MvPolynomial.eval (L.pt + t • L.dir) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [lineRestrict_gen_C]
  | add P Q ihP ihQ =>
      have h : lineRestrict_gen (P + Q) L = lineRestrict_gen P L + lineRestrict_gen Q L := by
        simp [lineRestrict_gen]
      rw [h]
      simp [ihP, ihQ]
  | mul_X P i ih =>
      have h : lineRestrict_gen (P * MvPolynomial.X i) L
          = lineRestrict_gen P L
            * (Polynomial.C (L.pt i) + Polynomial.C (L.dir i) * Polynomial.X) := by
        simp [lineRestrict_gen]
      rw [h]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, ih, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- The restriction to a line has degree at most the total degree.
Proof by monomial-add induction, since total degree can cancel under
plain addition. -/
private theorem natDegree_lineRestrict_le_gen {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (L : ParamLineD d) :
    (lineRestrict_gen P L).natDegree ≤ P.totalDegree := by
  classical
  induction P using MvPolynomial.monomial_add_induction_on with
  | C a =>
      rw [lineRestrict_gen_C, MvPolynomial.totalDegree_C]
      simp
  | monomial_add a b f ha hb ih =>
      -- Degree of the restricted monomial is at most `∑ i, a i`.
      have hmono : (lineRestrict_gen (MvPolynomial.monomial a b) L).natDegree
          ≤ a.sum (fun _ e => e) := by
        have h1 : lineRestrict_gen (MvPolynomial.monomial a b) L
            = Polynomial.C b * ∏ i ∈ a.support,
                (Polynomial.C (L.pt i) + Polynomial.C (L.dir i) * Polynomial.X)
                  ^ a i := by
          rw [MvPolynomial.monomial_eq]
          simp only [lineRestrict_gen, map_mul, Finsupp.prod, map_prod, map_pow]
          congr 1
          · simp
          · exact Finset.prod_congr rfl fun i _ => by simp
        rw [h1]
        refine Polynomial.natDegree_mul_le.trans ?_
        have h2 : (∏ i ∈ a.support,
              (Polynomial.C (L.pt i) + Polynomial.C (L.dir i) * Polynomial.X)
                ^ a i).natDegree ≤ ∑ i ∈ a.support, a i := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          apply Finset.sum_le_sum
          intro i _
          refine Polynomial.natDegree_pow_le.trans ?_
          have hlin : (Polynomial.C (L.pt i)
              + Polynomial.C (L.dir i) * Polynomial.X).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_add_le _ _).trans ?_
            have h3 : (Polynomial.C (L.pt i)).natDegree ≤ 1 := by simp
            have h4 : (Polynomial.C (L.dir i) * Polynomial.X).natDegree ≤ 1 :=
              Polynomial.natDegree_mul_le.trans (by simp)
            omega
          calc a i * (Polynomial.C (L.pt i)
                + Polynomial.C (L.dir i) * Polynomial.X).natDegree
              ≤ a i * 1 := Nat.mul_le_mul_left _ hlin
            _ = a i := mul_one _
        have h3 : (Polynomial.C b).natDegree = 0 := by simp
        have hsum_eq : (∑ i ∈ a.support, a i) = a.sum (fun _ e => e) := rfl
        omega
      -- Both pieces are bounded by the total degree of the sum:
      -- `a` is in its support, and `f.support` is contained in it.
      have hcoeff_a : (MvPolynomial.monomial a b + f).coeff a = b := by
        have hfa : f.coeff a = 0 := Finsupp.notMem_support_iff.mp ha
        simp [hfa]
      have ha_mem : a ∈ (MvPolynomial.monomial a b + f).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_a]; exact hb)
      have hsum_le := MvPolynomial.le_totalDegree ha_mem
      have hsupp : f.support ⊆ (MvPolynomial.monomial a b + f).support := by
        intro s hs
        rw [MvPolynomial.mem_support_iff] at hs ⊢
        by_cases hsa : s = a
        · subst hsa; exact (hs (Finsupp.notMem_support_iff.mp ha)).elim
        · simp [Ne.symm hsa, hs]
      have hf_le : f.totalDegree
          ≤ (MvPolynomial.monomial a b + f).totalDegree :=
        Finset.sup_mono hsupp
      have hadd : lineRestrict_gen (MvPolynomial.monomial a b + f) L
          = lineRestrict_gen (MvPolynomial.monomial a b) L + lineRestrict_gen f L := by
        simp [lineRestrict_gen]
      rw [hadd]
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      apply max_le
      · exact hmono.trans hsum_le
      · exact ih.trans hf_le

/-- Chain rule: derivative of the restriction at `t` is the directional
derivative of `P` along `L.dir` at the point `L.pt + t • L.dir`. -/
private theorem derivative_lineRestrict_eval_gen {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (L : ParamLineD d) (t : ℝ) :
    Polynomial.eval t (Polynomial.derivative (lineRestrict_gen P L))
      = ∑ i, L.dir i
          * MvPolynomial.eval (L.pt + t • L.dir) (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp [lineRestrict_gen_C]
  | add P Q ihP ihQ =>
      have h1 : lineRestrict_gen (P + Q) L = lineRestrict_gen P L + lineRestrict_gen Q L := by
        simp [lineRestrict_gen]
      rw [h1]
      simp only [Polynomial.eval_add, ihP, ihQ, map_add]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  | mul_X P i ih =>
      have hrestrict : lineRestrict_gen (P * MvPolynomial.X i) L
          = lineRestrict_gen P L
            * (Polynomial.C (L.pt i) + Polynomial.C (L.dir i) * Polynomial.X) := by
        simp [lineRestrict_gen]
      rw [hrestrict, Polynomial.derivative_mul]
      have hderiv_lin : Polynomial.derivative
          (Polynomial.C (L.pt i) + Polynomial.C (L.dir i) * Polynomial.X)
          = Polynomial.C (L.dir i) := by
        simp [Polynomial.derivative_add]
      rw [hderiv_lin]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      rw [ih, eval_lineRestrict_gen]
      -- Right side: split the sum via `pderiv_mul` and `pderiv_X`.
      have hsum : (∑ j, L.dir j * MvPolynomial.eval (L.pt + t • L.dir)
            (MvPolynomial.pderiv j (P * MvPolynomial.X i)))
          = (∑ j, L.dir j * MvPolynomial.eval (L.pt + t • L.dir)
              (MvPolynomial.pderiv j P)) * (L.pt i + t * L.dir i)
            + MvPolynomial.eval (L.pt + t • L.dir) P * L.dir i := by
        have hterm : ∀ j : Fin d, L.dir j * MvPolynomial.eval (L.pt + t • L.dir)
              (MvPolynomial.pderiv j (P * MvPolynomial.X i))
            = L.dir j * MvPolynomial.eval (L.pt + t • L.dir)
                (MvPolynomial.pderiv j P) * (L.pt i + t * L.dir i)
              + (if j = i then MvPolynomial.eval (L.pt + t • L.dir) P * L.dir i
                 else 0) := by
          intro j
          by_cases hji : j = i
          · subst hji
            simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hji),
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, hji]
            ring
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]
        simp [Finset.sum_mul]
      rw [hsum]
      ring

/-- Sparse line: some line of a nonempty family carries few joints, in the
form: every subset `T` of `J` lying on it satisfies `T.card ^ d ≤ d^d * J.card`. -/
theorem exists_sparse_line_gen {d : ℕ} {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (L : ι → ParamLineD d) (J : Finset (PtD d))
    (hJ : ∀ p ∈ J, IsJointD s L p) :
    ∃ i ∈ s, ∀ T ⊆ J, (∀ p ∈ T, p ∈ (L i).carrier) →
      T.card ^ d ≤ d ^ d * J.card := by
  classical
  -- `d = 0` is vacuous: there is no parametrized line in `ℝ^0`, since
  -- every direction vector is `0`, contradicting `dir_ne`.
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨i, _⟩ := hs
    exact absurd (funext fun j => Fin.elim0 j) (L i).dir_ne
  by_cases hJempty : J = ∅
  · obtain ⟨i, hi⟩ := hs
    refine ⟨i, hi, fun T hT _ => ?_⟩
    rw [hJempty] at hT
    simp [Finset.subset_empty.mp hT, hd0]
  have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJempty
  -- Minimal `m` with `|J| < (m+1)^d`; minimality gives `m^d ≤ |J|`.
  have hex : ∃ m : ℕ, J.card < (m + 1) ^ d :=
    ⟨J.card, lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_self_pow hd0 _)⟩
  set m := Nat.find hex with hm_def
  have hm : J.card < (m + 1) ^ d := Nat.find_spec hex
  have hm_d : m ^ d ≤ J.card := by
    by_cases hm0 : m = 0
    · simp [hm0, hd0]
    · have hmin := Nat.find_min hex (show m - 1 < m by omega)
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)] at hmin
      omega
  obtain ⟨P0, hP0ne, hP0deg, hP0van⟩ :=
    exists_vanishing_monomial_box_gen J m hm
  -- A nonzero polynomial vanishing on `J` of minimal total degree.
  have hexP : ∃ e : ℕ, ∃ P : MvPolynomial (Fin d) ℝ,
      P ≠ 0 ∧ P.totalDegree = e ∧ ∀ p ∈ J, MvPolynomial.eval p P = 0 :=
    ⟨P0.totalDegree, P0, hP0ne, rfl, hP0van⟩
  obtain ⟨P, hPne, hPdeg, hPvan⟩ := Nat.find_spec hexP
  have hPdeg_le : P.totalDegree ≤ d * m := by
    have hmin := Nat.find_min' hexP
      (m := P0.totalDegree) ⟨P0, hP0ne, rfl, hP0van⟩
    omega
  -- `P` is not constant: it is nonzero and vanishes on the nonempty `J`.
  have hPdeg_pos : 0 < P.totalDegree := by
    by_contra h
    have hdeg0 : P.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    obtain ⟨p0, hp0⟩ := hJne
    have hvan := hPvan p0 hp0
    rw [hdeg0] at hvan
    simp at hvan
    exact hPne (by rw [hdeg0, hvan]; simp)
  -- Key claim: some line contains at most `totalDegree P` points of `J`.
  have key : ∃ i ∈ s, ∀ T : Finset (PtD d), T ⊆ J →
      (∀ p ∈ T, p ∈ (L i).carrier) → T.card ≤ P.totalDegree := by
    by_contra hcon
    push Not at hcon
    -- Directional derivative of `P` along every line vanishes everywhere:
    -- the restriction to each line has more roots than its degree.
    have hdir : ∀ i ∈ s, ∀ t : ℝ,
        ∑ j, (L i).dir j
          * MvPolynomial.eval ((L i).pt + t • (L i).dir)
              (MvPolynomial.pderiv j P) = 0 := by
      intro i hi t
      obtain ⟨T, hTJ, hTline, hTcard⟩ := hcon i hi
      have hexg : ∀ p : PtD d, ∃ t : ℝ, p ∈ T → p = (L i).pt + t • (L i).dir := by
        intro p
        by_cases hp : p ∈ T
        · obtain ⟨t, ht⟩ := hTline p hp
          exact ⟨t, fun _ => ht⟩
        · exact ⟨0, fun h => absurd h hp⟩
      choose g hg using hexg
      have hinj : Set.InjOn g (↑T : Set (PtD d)) := by
        intro p hp q hq hgg
        rw [hg p hp, hg q hq, hgg]
      have hQ : lineRestrict_gen P (L i) = 0 := by
        by_contra hQne
        have hsub : T.image g
            ⊆ (lineRestrict_gen P (L i)).roots.toFinset := by
          intro x hx
          simp only [Finset.mem_image] at hx
          obtain ⟨p, hp, rfl⟩ := hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne,
            Polynomial.IsRoot.def, eval_lineRestrict_gen, ← hg p hp]
          exact hPvan p (hTJ hp)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj] at hcard
        have hroots := Polynomial.card_roots' (lineRestrict_gen P (L i))
        have hdeg := natDegree_lineRestrict_le_gen P (L i)
        have htoFin := Multiset.toFinset_card_le (lineRestrict_gen P (L i)).roots
        omega
      have hchain := derivative_lineRestrict_eval_gen P (L i) t
      rw [hQ] at hchain
      simpa using hchain.symm
    -- Hence the gradient of `P` vanishes at every joint.
    have hgrad : ∀ p ∈ J, ∀ j,
        MvPolynomial.eval p (MvPolynomial.pderiv j P) = 0 := by
      intro p hp j
      obtain ⟨f, _hfinj, hfs, hfcarrier, hdet⟩ := hJ p hp
      have hsum : ∀ i ∈ s, p ∈ (L i).carrier →
          ∑ j, (L i).dir j * MvPolynomial.eval p (MvPolynomial.pderiv j P)
            = 0 := by
        intro i hi hpi
        obtain ⟨t, ht⟩ := hpi
        have h := hdir i hi t
        rwa [← ht] at h
      set g : Fin d → ℝ := fun j => MvPolynomial.eval p (MvPolynomial.pderiv j P)
        with hg_def
      have hmul : Matrix.mulVec (Matrix.of fun i => (L (f i)).dir) g = 0 := by
        funext r
        simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply,
          hg_def]
        exact hsum (f r) (hfs r) (hfcarrier r)
      have hg0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
      exact congrFun hg0 j
    -- Every partial derivative vanishes on `J` with smaller degree,
    -- so by minimality every partial derivative is zero.
    have hpderiv : ∀ j, MvPolynomial.pderiv j P = 0 := by
      intro j
      by_contra hj
      have hlt : (MvPolynomial.pderiv j P).totalDegree < P.totalDegree :=
        lt_of_le_of_lt (totalDegree_pderiv_le_gen P j) (by omega)
      have hmin := Nat.find_min' hexP
        (m := (MvPolynomial.pderiv j P).totalDegree)
        ⟨MvPolynomial.pderiv j P, hj, rfl, fun p hp => hgrad p hp j⟩
      omega
    -- So `P` is constant, and vanishing on nonempty `J` forces `P = 0`.
    have hC := eq_C_of_forall_pderiv_eq_zero_gen P hpderiv
    obtain ⟨p0, hp0⟩ := hJne
    have hvan := hPvan p0 hp0
    rw [hC] at hvan
    simp at hvan
    exact hPne (by rw [hC, hvan]; simp)
  obtain ⟨i, hi, hkey⟩ := key
  refine ⟨i, hi, fun T hTJ hTline => ?_⟩
  calc T.card ^ d ≤ (d * m) ^ d :=
        Nat.pow_le_pow_left ((hkey T hTJ hTline).trans hPdeg_le) d
    _ = d ^ d * m ^ d := mul_pow d m d
    _ ≤ d ^ d * J.card := Nat.mul_le_mul_left _ hm_d

/-- Headline: `|J|^(d-1) ≤ d^d * N^d` for `N` indexed lines in `ℝ^d`. -/
theorem joints_bound_gen {d : ℕ} (hd : 2 ≤ d) {ι : Type*} (s : Finset ι)
    (L : ι → ParamLineD d) (J : Finset (PtD d))
    (hJ : ∀ p ∈ J, IsJointD s L p) :
    J.card ^ (d - 1) ≤ d ^ d * s.card ^ d := by
  classical
  -- Removal counting with a fixed cap `M = |J|`: any joint set of size
  -- at most `M` formed by `N` lines has `|J'|^d ≤ d^d * N^d * M`.
  have key : ∀ N : ℕ, ∀ s : Finset ι, s.card = N → ∀ J' : Finset (PtD d),
      (∀ p ∈ J', IsJointD s L p) → J'.card ≤ J.card →
      J'.card ^ d ≤ d ^ d * N ^ d * J.card := by
    intro N
    induction N with
    | zero =>
        intro s hs J' hJ' _
        have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
        have hJ'0 : J' = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          obtain ⟨f, -, hfs, -, -⟩ := hJ' p hp
          have h0 := hfs ⟨0, by omega⟩
          rw [hs0] at h0
          exact Finset.notMem_empty _ h0
        simp [hJ'0, show d ≠ 0 by omega]
    | succ n ih =>
        intro s hs J' hJ' hcap
        have hsne : s.Nonempty := by
          rw [← Finset.card_pos, hs]
          exact Nat.succ_pos n
        obtain ⟨i, hi, hsparse⟩ := exists_sparse_line_gen s hsne L J' hJ'
        -- Split `J'` into joints surviving removal of line `i` and the rest.
        set J'' := J'.filter (fun p => IsJointD (s.erase i) L p) with hJ''_def
        set T := J'.filter (fun p => ¬ IsJointD (s.erase i) L p) with hT_def
        have hcard : J''.card + T.card = J'.card :=
          Finset.card_filter_add_card_filter_not (s := J') _
        have hJ''sub : J'' ⊆ J' := Finset.filter_subset _ _
        have hTsub : T ⊆ J' := Finset.filter_subset _ _
        -- Every point of `T` lies on line `i`: otherwise its witness
        -- avoids `i` and it stays a joint after removal.
        have hTline : ∀ p ∈ T, p ∈ (L i).carrier := by
          intro p hp
          by_contra hpi
          have hpJ' : p ∈ J' := hTsub hp
          have hpT : ¬ IsJointD (s.erase i) L p := (Finset.mem_filter.mp hp).2
          obtain ⟨f, hfinj, hfs, hfcarrier, hdet⟩ := hJ' p hpJ'
          have hfi : ∀ k, f k ≠ i := fun k h => hpi (h ▸ hfcarrier k)
          exact hpT ⟨f, hfinj,
            fun k => Finset.mem_erase.mpr ⟨hfi k, hfs k⟩, hfcarrier, hdet⟩
        have hb : T.card ^ d ≤ d ^ d * J.card :=
          (hsparse T hTsub hTline).trans
            (Nat.mul_le_mul_left _ hcap)
        have ha : J''.card ^ d ≤ d ^ d * n ^ d * J.card := by
          refine ih (s.erase i) ?_ J'' ?_ ?_
          · rw [Finset.card_erase_of_mem hi, hs]
            rfl
          · intro p hp
            exact (Finset.mem_filter.mp hp).2
          · exact (Finset.card_le_card hJ''sub).trans hcap
        -- Integer Minkowski step: cross terms by `d`-th powers.
        have cross : ∀ k ≤ d,
            J''.card ^ k * T.card ^ (d - k) ≤ d ^ d * n ^ k * J.card := by
          intro k hk
          apply (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp
          calc (J''.card ^ k * T.card ^ (d - k)) ^ d
              = (J''.card ^ d) ^ k * (T.card ^ d) ^ (d - k) := by ring
            _ ≤ (d ^ d * n ^ d * J.card) ^ k * (d ^ d * J.card) ^ (d - k) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left ha k)
                  (Nat.pow_le_pow_left hb _)
            _ = (d ^ d * n ^ k * J.card) ^ d := by
                have h1 : (d ^ d * n ^ d * J.card) ^ k
                      * (d ^ d * J.card) ^ (d - k)
                    = ((d ^ d) ^ k * (d ^ d) ^ (d - k)) * (n ^ d) ^ k
                      * (J.card ^ k * J.card ^ (d - k)) := by
                  rw [mul_pow, mul_pow, mul_pow]; ring
                rw [h1, ← pow_add, ← pow_add, Nat.add_sub_cancel' hk,
                  ← pow_mul n d k, mul_comm d k, pow_mul, mul_pow, mul_pow]
        calc J'.card ^ d = (J''.card + T.card) ^ d := by rw [← hcard]
          _ ≤ d ^ d * (n + 1) ^ d * J.card := by
              rw [add_pow]
              calc ∑ k ∈ Finset.range (d + 1),
                    J''.card ^ k * T.card ^ (d - k) * d.choose k
                  ≤ ∑ k ∈ Finset.range (d + 1),
                      (d ^ d * n ^ k * J.card) * d.choose k := by
                    apply Finset.sum_le_sum
                    intro k hk
                    exact Nat.mul_le_mul_right _
                      (cross k (by have := Finset.mem_range.mp hk; omega))
                _ = d ^ d * (n + 1) ^ d * J.card := by
                    have h : (∑ k ∈ Finset.range (d + 1),
                          (d ^ d * n ^ k * J.card) * d.choose k)
                        = (d ^ d * J.card) * ∑ k ∈ Finset.range (d + 1),
                          n ^ k * 1 ^ (d - k) * d.choose k := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro k _
                      ring
                    have h2 := add_pow n 1 d
                    simp only [Nat.cast_id] at h2
                    rw [h, ← h2]; ring
  have h := key s.card s rfl J hJ le_rfl
  by_cases hJ0 : J.card = 0
  · simp [hJ0, show d - 1 ≠ 0 by omega]
  · -- Cancel one factor of `|J|`.
    apply Nat.le_of_mul_le_mul_right (a := J.card ^ (d - 1))
      (b := d ^ d * s.card ^ d) (c := J.card) _ (Nat.pos_of_ne_zero hJ0)
    calc J.card ^ (d - 1) * J.card = J.card ^ d := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      _ ≤ d ^ d * s.card ^ d * J.card := h

/-- Non-vacuity: the origin is a joint of the `d` coordinate axes. -/
theorem isJointD_origin_axes (d : ℕ) :
    IsJointD Finset.univ
      (fun i : Fin d => (⟨0, Pi.single i 1, by
        simp⟩ : ParamLineD d)) 0 := by
  refine ⟨id, Function.injective_id, fun _ => Finset.mem_univ _, fun i => ?_, ?_⟩
  · exact ⟨0, by simp⟩
  · have h : (Matrix.of fun i : Fin d => Pi.single i (1 : ℝ)) = 1 := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    show Matrix.det (Matrix.of fun i : Fin d => Pi.single i (1 : ℝ)) ≠ 0
    rw [h]
    simp

end Joints.General

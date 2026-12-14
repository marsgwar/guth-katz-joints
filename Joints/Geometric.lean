import Joints.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Guth–Katz joints — phase 2: geometric bridge

Restates the phase 1 bound (`Joints.joints_bound`, indexed parametrized
lines) for a finite set of affine lines in `ℝ³`: affine subspaces whose
direction has finrank 1. The full set of geometric joints is finite and
satisfies `|J|² ≤ 27 * N³`.

Proof: choose a parametrization of each affine line, turning a geometric
joint into a phase 1 joint of the indexed family. Finiteness and the bound
then follow from `joints_bound` applied to finite subsets.
-/

namespace Joints

/-- An affine line in `ℝ³`: an affine subspace with 1-dimensional direction. -/
def IsAffineLine (l : AffineSubspace ℝ Pt) : Prop :=
  Module.finrank ℝ l.direction = 1

/-- `p` is a geometric joint of the family `ℒ`: three distinct lines of `ℒ`
pass through `p` with direction vectors of nonzero determinant. -/
def IsGeomJoint (ℒ : Finset (AffineSubspace ℝ Pt)) (p : Pt) : Prop :=
  ∃ l₁ ∈ ℒ, ∃ l₂ ∈ ℒ, ∃ l₃ ∈ ℒ, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
    p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧
    ∃ v₁ ∈ l₁.direction, ∃ v₂ ∈ l₂.direction, ∃ v₃ ∈ l₃.direction,
      Matrix.det (Matrix.of ![v₁, v₂, v₃]) ≠ 0

/-- Every affine line has a parametrization whose direction spans the
affine direction. -/
private theorem exists_rep (l : AffineSubspace ℝ Pt) (hl : IsAffineLine l) :
    ∃ L : ParamLine, L.pt ∈ l ∧ l.direction = ℝ ∙ L.dir := by
  -- Direction is not `⊥` (finrank 1), so `l` is not a subsingleton, hence nonempty.
  have hdir : l.direction ≠ ⊥ := by
    intro h
    unfold IsAffineLine at hl
    rw [h] at hl
    simp at hl
  have hne : (l : Set Pt).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hdir
    rw [AffineSubspace.direction_eq_bot_iff]
    rw [h]
    exact Set.subsingleton_empty
  obtain ⟨pt, hpt⟩ := hne
  -- A nonzero direction vector exists since the direction is not `⊥`.
  obtain ⟨dir, hdir_mem, hdir_ne⟩ : ∃ v ∈ l.direction, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hdir
    ext v
    constructor
    · intro hv
      rw [h v hv]
      exact Submodule.zero_mem _
    · intro hv
      rw [Submodule.mem_bot] at hv
      rw [hv]
      exact Submodule.zero_mem _
  exact ⟨⟨pt, dir, hdir_ne⟩, hpt,
    eq_span_singleton_of_mem_of_finrank_eq_one hl hdir_mem hdir_ne⟩

/-- A geometric joint is a phase 1 joint of chosen parametrizations, so every
finite set of geometric joints satisfies the bound. -/
private theorem finset_geom_joints_bound (ℒ : Finset (AffineSubspace ℝ Pt))
    (hℒ : ∀ l ∈ ℒ, IsAffineLine l) (J : Finset Pt)
    (hJ : ∀ p ∈ J, IsGeomJoint ℒ p) :
    J.card ^ 2 ≤ 27 * ℒ.card ^ 3 := by
  classical
  -- Choose a parametrization of each line.
  set rep : ℒ → ParamLine :=
    fun l => Classical.choose (exists_rep l.1 (hℒ l.1 l.2)) with hrep
  have hrep_spec : ∀ l : ℒ, (rep l).pt ∈ l.1 ∧ l.1.direction = ℝ ∙ (rep l).dir :=
    fun l => Classical.choose_spec (exists_rep l.1 (hℒ l.1 l.2))
  have hbound := joints_bound Finset.univ rep J (fun p hp => ?_)
  · simpa using hbound
  -- Convert the geometric joint at `p` into a phase 1 joint.
  obtain ⟨l₁, hl₁, l₂, hl₂, l₃, hl₃, h₁₂, h₁₃, h₂₃, hp₁, hp₂, hp₃,
    v₁, hv₁, v₂, hv₂, v₃, hv₃, hdet⟩ := hJ p hp
  -- Each direction vector is a scalar multiple of the chosen direction.
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c • (rep ⟨l₁, hl₁⟩).dir = v₁ := by
    have : v₁ ∈ ℝ ∙ (rep ⟨l₁, hl₁⟩).dir := (hrep_spec ⟨l₁, hl₁⟩).2 ▸ hv₁
    rwa [Submodule.mem_span_singleton] at this
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c • (rep ⟨l₂, hl₂⟩).dir = v₂ := by
    have : v₂ ∈ ℝ ∙ (rep ⟨l₂, hl₂⟩).dir := (hrep_spec ⟨l₂, hl₂⟩).2 ▸ hv₂
    rwa [Submodule.mem_span_singleton] at this
  obtain ⟨c₃, hc₃⟩ : ∃ c : ℝ, c • (rep ⟨l₃, hl₃⟩).dir = v₃ := by
    have : v₃ ∈ ℝ ∙ (rep ⟨l₃, hl₃⟩).dir := (hrep_spec ⟨l₃, hl₃⟩).2 ▸ hv₃
    rwa [Submodule.mem_span_singleton] at this
  -- Points of a line lie on the carrier of its parametrization.
  have hcarrier : ∀ (l : ℒ), p ∈ l.1 → p ∈ (rep l).carrier := by
    intro l hpl
    have hsub : p - (rep l).pt ∈ l.1.direction := by
      have := AffineSubspace.vsub_mem_direction hpl (hrep_spec l).1
      simpa using this
    rw [(hrep_spec l).2, Submodule.mem_span_singleton] at hsub
    obtain ⟨t, ht⟩ := hsub
    exact ⟨t, (sub_eq_iff_eq_add.mp ht.symm).trans (add_comm _ _)⟩
  refine ⟨⟨l₁, hl₁⟩, Finset.mem_univ _, ⟨l₂, hl₂⟩, Finset.mem_univ _,
    ⟨l₃, hl₃⟩, Finset.mem_univ _, ?_, ?_, ?_,
    hcarrier ⟨l₁, hl₁⟩ hp₁, hcarrier ⟨l₂, hl₂⟩ hp₂, hcarrier ⟨l₃, hl₃⟩ hp₃, ?_⟩
  · exact fun h => h₁₂ (Subtype.ext_iff.mp h)
  · exact fun h => h₁₃ (Subtype.ext_iff.mp h)
  · exact fun h => h₂₃ (Subtype.ext_iff.mp h)
  -- Determinant of the chosen directions: row scaling.
  intro hzero
  apply hdet
  have hmat : Matrix.of ![v₁, v₂, v₃] =
      Matrix.diagonal ![c₁, c₂, c₃] *
        Matrix.of ![(rep ⟨l₁, hl₁⟩).dir, (rep ⟨l₂, hl₂⟩).dir, (rep ⟨l₃, hl₃⟩).dir] := by
    ext i j
    fin_cases i <;> simp [← hc₁, ← hc₂, ← hc₃, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, hzero, mul_zero]

/-- The set of geometric joints of finitely many affine lines is finite. -/
theorem geom_joints_finite (ℒ : Finset (AffineSubspace ℝ Pt))
    (hℒ : ∀ l ∈ ℒ, IsAffineLine l) :
    {p | IsGeomJoint ℒ p}.Finite := by
  classical
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨t, ht_sub, ht_card⟩ :=
    hinf.exists_subset_card_eq (27 * ℒ.card ^ 3 + 1)
  have hbound := finset_geom_joints_bound ℒ hℒ t (fun p hp => ht_sub (by simpa using hp))
  rw [ht_card] at hbound
  nlinarith [hbound]

/-- Geometric joints bound: `N` affine lines in `ℝ³` form at most
`√(27 N³)` joints, in integer form `|J|² ≤ 27 N³`. -/
theorem geom_joints_bound (ℒ : Finset (AffineSubspace ℝ Pt))
    (hℒ : ∀ l ∈ ℒ, IsAffineLine l) :
    {p | IsGeomJoint ℒ p}.ncard ^ 2 ≤ 27 * ℒ.card ^ 3 := by
  classical
  have hfin := geom_joints_finite ℒ hℒ
  have hbound := finset_geom_joints_bound ℒ hℒ hfin.toFinset
    (fun p hp => by simpa using hp)
  rwa [Set.ncard_eq_toFinset_card _ hfin]

/-! ## Non-vacuity: the three coordinate axes -/

/-- The `i`-th coordinate axis as an affine subspace. -/
def geomAxisLine (i : Fin 3) : AffineSubspace ℝ Pt :=
  AffineSubspace.mk' 0 (ℝ ∙ Pi.single i 1)

theorem isAffineLine_geomAxisLine (i : Fin 3) : IsAffineLine (geomAxisLine i) := by
  unfold IsAffineLine geomAxisLine
  rw [AffineSubspace.direction_mk']
  exact finrank_span_singleton (by intro h; have := congrFun h i; simp at this)

theorem geomAxisLine_ne {i j : Fin 3} (hij : i ≠ j) : geomAxisLine i ≠ geomAxisLine j := by
  intro h
  have hdir : (ℝ ∙ (Pi.single i (1 : ℝ) : Pt)) = ℝ ∙ (Pi.single j (1 : ℝ) : Pt) := by
    have := congrArg AffineSubspace.direction h
    simpa [geomAxisLine] using this
  have hmem : (Pi.single j (1 : ℝ) : Pt) ∈ ℝ ∙ (Pi.single i (1 : ℝ) : Pt) := by
    rw [hdir]
    exact Submodule.mem_span_singleton_self _
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have := congrFun hc j
  simp [Ne.symm hij] at this

attribute [local instance] Classical.propDecidable

/-- The origin is a geometric joint of the three coordinate axes. -/
theorem isGeomJoint_origin_axes :
    IsGeomJoint {geomAxisLine 0, geomAxisLine 1, geomAxisLine 2} 0 := by
  refine ⟨geomAxisLine 0, by simp, geomAxisLine 1, by simp, geomAxisLine 2, by simp,
    geomAxisLine_ne (by decide), geomAxisLine_ne (by decide), geomAxisLine_ne (by decide),
    AffineSubspace.self_mem_mk' _ _, AffineSubspace.self_mem_mk' _ _,
    AffineSubspace.self_mem_mk' _ _,
    Pi.single 0 1, ?_, Pi.single 1 1, ?_, Pi.single 2 1, ?_, ?_⟩
  · simp [geomAxisLine]
  · simp [geomAxisLine]
  · simp [geomAxisLine]
  · have hmat : Matrix.of ![Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1, Pi.single 2 1]
        = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hmat]
    simp

end Joints

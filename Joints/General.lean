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

Skeleton status: definitions and headline statement fixed; three step
theorems are `sorry`s to be proved in chunks:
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
  sorry

/-- Sparse line: some line of a nonempty family carries few joints, in the
form: every subset `T` of `J` lying on it satisfies `T.card ^ d ≤ d^d * J.card`. -/
theorem exists_sparse_line_gen {d : ℕ} {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (L : ι → ParamLineD d) (J : Finset (PtD d))
    (hJ : ∀ p ∈ J, IsJointD s L p) :
    ∃ i ∈ s, ∀ T ⊆ J, (∀ p ∈ T, p ∈ (L i).carrier) →
      T.card ^ d ≤ d ^ d * J.card := by
  sorry

/-- Headline: `|J|^(d-1) ≤ d^d * N^d` for `N` indexed lines in `ℝ^d`. -/
theorem joints_bound_gen {d : ℕ} (hd : 2 ≤ d) {ι : Type*} (s : Finset ι)
    (L : ι → ParamLineD d) (J : Finset (PtD d))
    (hJ : ∀ p ∈ J, IsJointD s L p) :
    J.card ^ (d - 1) ≤ d ^ d * s.card ^ d := by
  sorry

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

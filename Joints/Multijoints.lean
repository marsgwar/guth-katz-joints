import Joints.Basic
import Mathlib.Tactic

/-!
# The multijoints theorem in `ℝ³`

Three indexed families of lines in `ℝ³`, sizes `N₁, N₂, N₃`. A multijoint
is a point on one line from each family with independent directions.
Headline, explicit integer form: `|J|² ≤ 729 * N₁ * N₂ * N₃` for any
finite set `J` of multijoints.

Proof route: Zhang, arXiv:1612.05717. Design:
`~/workspace/multijoints-design.md` (Dec 14, 2026).

Skeleton status: definitions and headline statement fixed, headline is a
`sorry`. Non-vacuity sanity check at the bottom is proved.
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

/-- Headline: `|J|² ≤ 729 * N₁ * N₂ * N₃`. -/
theorem multijoints_bound {ι₁ ι₂ ι₃ : Type*} (s₁ : Finset ι₁)
    (s₂ : Finset ι₂) (s₃ : Finset ι₃) (L₁ : ι₁ → ParamLine)
    (L₂ : ι₂ → ParamLine) (L₃ : ι₃ → ParamLine) (J : Finset Pt)
    (hJ : ∀ p ∈ J, IsMultijoint s₁ s₂ s₃ L₁ L₂ L₃ p) :
    J.card ^ 2 ≤ 729 * s₁.card * s₂.card * s₃.card := by
  sorry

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

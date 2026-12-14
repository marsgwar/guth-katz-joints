# Guth–Katz joints theorem in Lean 4

A Lean 4 / Mathlib formalization of the joints theorem of Guth and Katz:
$N$ lines in $\mathbb{R}^3$ form $O(N^{3/2})$ joints, where a joint is a
point lying on three of the lines whose directions are linearly
independent.

Headline statement, explicit integer form (`Joints.joints_bound` in
`Joints/Basic.lean`): for any finite set $J$ of joints formed by $N$
indexed lines,

$$|J|^2 \le 27 N^3.$$

Lines are parametrized (point plus nonzero direction) and indexed by an
arbitrary type; duplicates are allowed. The proof follows the classical
minimal-degree polynomial argument: a nonzero polynomial of minimal degree
vanishing on all joints, a line containing few joints, removal counting.

Status: in progress. Definitions and headline statement are fixed and compile.
Dimension counting and the sparse-line step (`exists_sparse_line`) are proved.
One theorem remains a `sorry`: removal counting (`joints_bound`). See `DESIGN.md`.

No complete Lean formalization of the joints theorem was found as of
December 14, 2026 (GitHub and Palomar searches). This project is written
from the classical argument and Mathlib only.

Build: Lean/Mathlib v4.36.0, `lake build`.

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

Status: complete, including the geometric bridge, general dimension, and
multijoints.
`Joints/Basic.lean` proves the bound for indexed parametrized lines in
$\mathbb{R}^3$; `Joints/Geometric.lean` extends it to a finite set of
unparametrized affine lines (`geom_joints_finite`, `geom_joints_bound`);
`Joints/General.lean` proves $|J|^{d-1} \le d^d N^d$ for indexed lines in
$\mathbb{R}^d$, $d \ge 2$ (`joints_bound_gen`); `Joints/Multijoints.lean`
proves $|J|^2 \le 729 N_1 N_2 N_3$ for three families of lines in
$\mathbb{R}^3$ (`multijoints_bound`, following Zhang, arXiv:1612.05717).
Zero `sorry`s; headline
theorems depend only on the standard axioms
`[propext, Classical.choice, Quot.sound]`. See `DESIGN.md`,
`DESIGN-PHASE3.md`, and `DESIGN-MULTIJOINTS.md` for the plans followed.

No complete Lean formalization of the joints or multijoints theorem was
found as of December 14, 2026 (GitHub and Palomar searches). This project is written
from the classical argument and Mathlib only.

Build: Lean/Mathlib v4.36.0, `lake build`.

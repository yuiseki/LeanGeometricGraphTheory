# LeanGeometricGraphTheory

Lean foundations for the rectilinear crossing number of `K_28`, reusing
[LeanComputationalGeometry](https://github.com/yuiseki/LeanComputationalGeometry)
for planar predicates, order types, crossing counts, and `(<= k)`-edges.

This repository is developed under the approved
[`rectilinear-crossing-k28-M0` mission](https://github.com/yuiseki/LeanYuisekinLeftToSolve/blob/main/problems/rectilinear-crossing-k28/missions/M0-foundations.md).
It does not decide whether the rectilinear crossing number is 7233 or 7234.

## Toolchain and dependencies

- Lean `v4.35.0`
- Mathlib `v4.35.0`
- LeanComputationalGeometry pinned at `4b1c929238ea582d956a5de8214277f9c467db0a`
- The Leaps in Bounds statements are copied with provenance; Leaps itself is
  not a dependency because it uses Lean `v4.36.0`.

Milestones A and B of Stage 0 are complete. Milestone C is in progress: the
`k = 0` C1 base case is formalized. The halfperiod interface now also has
proved adjacent-swap relabeling and monotonicity of the cumulative critical
swap count. The 2008 Ábrego et al. Theorem 2 proof, including the bounds
`L₀,...,L₁₁`, remains in progress; the 2011 strengthening `L₁₂=314` is out of
scope.
In particular,
`LeanGeometricGraphTheory.upperBound_28_7234` proves the pinned Aichholzer
28-point witness has general position and at most 7,234 crossings. The exact
checker uses split kernel computations, with no `native_decide` or extra
axioms. The remaining recorded `(<= k)`-edge inequalities remain assumptions
for the M1/M3 interfaces.
This repository still does not determine whether the crossing number is 7,233
or 7,234.

See [`docs/design.md`](docs/design.md) for the module boundary and status.

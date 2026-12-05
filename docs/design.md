# Design and Stage 0 record

## Approved scope

This library implements only the reductions needed to turn outcomes of the
K28 M1/M2/M3 investigations into Lean statements. The approved mission is
`rectilinear-crossing-k28-M0` in LeanYuisekinLeftToSolve, approved by the
independent Audit Agent in PR #4 and marked READY at source commit
`af53ac140616000be7f7573a59d430d3c8dda630`. The mission's dependent-document
hash was checked by `scripts/check_ready.py check` (8 missions checked, no
errors) on 2026-12-05.

This repository does not decide between 7233 and 7234. Only one-way
reductions from realizable point sets to combinatorial objects are required;
realizability of abstract objects and general oriented-matroid theory are
out of scope.

## Dependency boundary

- LeanComputationalGeometry owns `Point2D`, `orient`, `NoThreeCollinear`,
  `orderType`, point-set crossings, `ek`, `ekLe`, the crossing identity,
  hulls, and triangulations. This library consumes these APIs and does not
  modify that repository.
- This library owns the bridges to the copied Leaps statements, acyclic
  uniform rank-3 sign maps, the point-set-to-sign-map reduction, lower-bound
  hypotheses and uniqueness arithmetic, and M1/M2/M3 interfaces.
- Leaps in Bounds is not a Lake dependency: its trusted statements are at
  `962d70e853bd153cf2ac43e1d198bb0f1b79c2c0` and use Lean `v4.36.0`, while
  LeanComputationalGeometry is pinned to `4b1c929238ea582d956a5de8214277f9c467db0a`
  and Lean `v4.35.0`. The declarations will be copied verbatim with file and
  commit provenance. A small separate v4.36.0 compatibility project will
  compare expanded propositions with `Iff.rfl`.

## Mathematical representation

For each finite `n`, an abstract order type is a sign map on triples of
indices satisfying alternation, uniformity, the three-term
Grassmann--Plucker relations, and acyclicity. Acyclicity excludes positive
circuits; in rank 3 and the uniform case it is stated on every four-element
subset as in the approved mission. Isomorphisms are relabellings and global
sign negation only. Single-element reorientation is excluded.

The proof direction is from a point placement in general position to its
order type. No converse or abstract realizability result is assumed.

## Stage 0 tasks and stopping rules

1. Formalize the GP/crossing bridge and check copied Leaps statements on
   their original toolchain.
2. Define the acyclic uniform sign-map object, prove that a point-set order
   type satisfies its axioms, and connect its edge counts to the existing
   point-set `ek`/`ekLe` definitions.
3. Prove the uniqueness arithmetic for the vector `b` from the recorded
   `L_0,...,L_12` hypotheses and `crossings_add_sum_ek`.
4. State and prove the M1/M2/M3 interfaces without `axiom` or `sorry`.
5. Time the exact point-count/checking computation on a small configuration
   (`n=12` or `13`); do not start the `n=28` computation until the requester
   approves an extrapolation.

Stage 0 is capped at 10 CPU-hours. Every computational/build command is run
under `MemoryMax=8G`, `MemorySwapMax=0`, `CPUQuota=400%`. If the uniqueness
arithmetic does not match the sourced bounds, stop. If the full-count kernel
computation appears infeasible, report the measurement; do not use
`native_decide` or an unverified oracle.

## Status

Stage 0 is in progress and incomplete. No result about
`LowerBound 28 7233`, `LowerBound 28 7234`, or `UpperBound 28 7234` is claimed.
The current state and exact proved declarations are recorded below.

### Bootstrap verification (2026-12-05)

- `lake update` resolved the declared dependency to LeanComputationalGeometry
  `4b1c929238ea582d956a5de8214277f9c467db0a` and Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- The default `lake build` succeeded from this clean package bootstrap (2,907
  jobs, including the pinned library's imported modules).
- The copied Leaps statement file currently has the same SHA-256 as the source
  at the recorded Leaps commit: `442eefac4cf7425b1e095101c0184b6b803e721fc99c50bc69c103d0b149bdea`.
- No new mathematical theorem is claimed by this bootstrap.

### Milestone A, item 1

Proved in `LeanGeometricGraphTheory/LeapsBridge.lean`:

- `pairToPoint` identifies `ℝ × ℝ` with the existing `Point2D` coordinates;
  `pairToPointAffine` preserves affine combinations and segments.
- `leaps_generalPosition_iff` proves the external `GeneralPosition` predicate
  iff injectivity and the existing `NoThreeCollinear` predicate.
- `leaps_mem_crossingPairs_iff` identifies the segment-intersection
  predicates, including endpoint semantics from the source definition.
- `leaps_crossings_eq` proves equality of the two finite crossing counts.

The focused target and `Axioms.lean` pass. Their exact axiom lists are recorded
by the `#print axioms` commands in `LeanGeometricGraphTheory/Axioms.lean`.
The separate v4.36 compatibility check also passes all five `Iff.rfl` checks
against the byte-identical Leaps statement snapshot, after building the
official statement module at the pinned source commit. Its reproducible
command and axiom output are in `compat/leaps-in-bounds-v4.36/README.md`.

### Milestone A, items 2–5

Defined an acyclic uniform rank-3 sign system and proved that every
`NoThreeCollinear` point set induces one. Its abstract left-side counts,
edge levels, `e_k`, and `E_{<=k}` agree with the corresponding
LeanComputationalGeometry definitions on realized configurations. Global
sign negation and relabelling preserve abstract `e_k` and `E_{<=k}`. The
relabel proof counts each undirected edge in both orientations. For realized
point sets, `k28_pointSet_unique_edge_vector` derives the exact weighted sum
from `crossings_add_sum_ek`, `sum_ek`, and the cumulative sum identity; the
positive coefficients in `k28_unique_edge_vector` then force `b`. The same
edge bounds imply `k28_pointSet_crossings_lower_bound`. `K28Interfaces.lean`
provides the decidable `IsVectorB` predicate and proved M1, M2, and M3
interfaces. The M1/M3 conclusions are conditional on the recorded `L_k`
hypotheses; those hypotheses are not proved here (that is Milestone C).

### Milestone A, item 4

Recorded the lower-bound vector `(3, 9, 18, 30, 45, 63, 84, 108, 135, 167,
205, 249, 314)` and proved in Lean that its weighted sum under coefficients
`25 - 2k` is `9690`. The paper's cumulative-edge identity adds the constant
`-2457`, giving `7233`; the arithmetic uniqueness lemma proves that these
lower bounds plus weighted sum `9690` force the vector exactly. The source is
Ábrego et al., arXiv:1102.5065: inequality (2), p. 2 for `k ≤ 11`; Theorem 2,
§5 (pp. 10–11) for `k = 12`; and identity (3), p. 3 for the cumulative-edge
coefficients and constant. `k28_cumulative_summation_identity` formalizes the
conversion from the point-set crossing identity to the cumulative counts.

### Stage 0, item 6 timing

`research/SmallWitnessTiming.lean` checks the general-position predicate and
the exact crossing count for 12 integer points on the parabola, using the
pinned `gpI` and `countI` checker with kernel `decide` (no `native_decide`).
`lake env lean research/SmallWitnessTiming.lean`, under the mandated cgroup
limits, completed in 14.95 seconds wall time, 13.08 seconds user CPU, and
3,855,852 KiB peak RSS. The first run hit Lean's default recursion-depth limit
after 3.32 seconds; raising `maxRecDepth` to 10,000 allowed the proof to finish.
Scaling only the observed CPU time by `C(28,4)/C(12,4) = 20475/495` gives a
rough estimate of 619 seconds (about 10.3 minutes) for the crossing-count
part, before general-position checking. This is a polynomial extrapolation,
not a measurement. Memory growth is uncertain; a naive same-factor estimate
would exceed the 8 GiB cap, so the `n=28` computation has not been started.
Under the mission's stop condition, it awaits the requester's approval after
review of this estimate.

## Stage 0 milestone status (2026-12-05)

Completed work includes the following:

- A1 bridge: `leaps_generalPosition_iff`,
  `leaps_mem_crossingPairs_iff`, and `leaps_crossings_eq`.
- A1 external snapshot check: the source SHA matches `962d70e`; the separate
  Lean v4.36.0 check proves five `Iff.rfl` equalities and prints their axiom
  dependencies.
- A2: `AbstractOrderType.ofPointSet` and its `leftCount`, `edgeLevel`, `ek`,
  and `ekLe` agreements with LeanComputationalGeometry.
- A3 symmetry: reflection and relabelling preserve abstract `ek`/`ekLe`;
  point-set count agreements are given by `ek_ofPointSet` and `ekLe_ofPointSet`.
- A4: `k28_pointSet_unique_edge_vector` connects the point-set crossing
  identity to cumulative counts and proves uniqueness from the componentwise
  lower bounds. `k28_pointSet_crossings_lower_bound` proves the conditional
  7233 lower bound.
- A5: `IsVectorB`, `m1_lowerBound_7234`, `m2_target_iff_euclidean`, and
  `m3_lowerBound_7234` provide the requested interfaces. M1 and M3 retain the
  explicit assumption that all `L_k` point-set inequalities hold.
- Item 6 n=12 exact `gpI` and `countI` checker timing, with extrapolation above.

`lake build` succeeds locally (2,913 jobs); `Axioms.lean` records all added
headline declarations and their dependencies, limited to `[propext,
Classical.choice, Quot.sound]` (the final numeric subtraction lemma has no
axiom dependencies). The v4.36 compatibility script and timing source are
reproducible using the commands in their adjacent documentation. All milestone
commits are pushed to `origin/main`.

Milestone A is complete. Milestones B and C remain unstarted: the n=28
certificate computation and the proof of the `L_k` point-set inequalities
have not been run or attempted. Stage 0 remains within its 10 CPU-hour cap;
this work did not run the n=28 computation or begin Milestone C.

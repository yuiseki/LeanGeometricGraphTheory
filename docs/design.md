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

Stage 0 remains incomplete because Milestone C has not started. Milestones A
and B are complete. The result `UpperBound 28 7234` is proved below; no result
about `LowerBound 28 7233` or `LowerBound 28 7234` is claimed.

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

### Stage 0, item 6 timing before Milestone B approval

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
not a measurement. This estimate was recorded before the requester approved
the `n=28` run. The approved run used the split computation documented under
Milestone B below.

## Milestone A status at completion (2026-12-05)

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

### Milestone B, item 6 (2026-12-05)

Completed `UpperBound 28 7234` in
`LeanGeometricGraphTheory/K28UpperBound.lean` using the points in the fixed
Leaps in Bounds certificate at commit
`962d70e853bd153cf2ac43e1d198bb0f1b79c2c0`. The certificate is preserved as
`research/rectilinear-crossing-28-upper-7234.yml`; its SHA-256 is
`145a342b86b07a43c4eed3011772a9bd7bc0eeb40a4efc96e416fa49e4e4e955`.
The archived source file is
[`best028.asc`](https://web.archive.org/web/2022id_/http://www.ist.tugraz.at/staff/aichholzer/research/rp/triangulations/crossing/data/best028.asc),
from Aichholzer's [Rectilinear Crossing Number project page](http://www.ist.tugraz.at/staff/aichholzer/research/rp/triangulations/crossing/).

`Best028Data.lean` proves the integer checker accepts general position and
proves injectivity before translating the witness to Leaps' coordinate type.
For the crossing count, `countI_eq_sum_by_first_two` partitions the verified
`countI` over the first two indices of each increasing quadruple. The 28
`Best028PairRowXX.lean` modules each prove one first-index row; each row checks
its second-index chunks with kernel `decide`. `K28UpperBound.lean` adds the
row values and connects the exact result `countI best028 = 7234` through
`crossings_eq_countI` and `leaps_crossings_eq` to the copied statement
`UpperBound 28 7234`. This uses neither `native_decide` nor an unverified
computation.

The independent checker `research/recount_k28.py` uses integer orientation
determinants, first confirms the coordinates match both the preserved YAML
and the Lean witness source, checks all 3,276 triples for non-collinearity,
and tests the three possible crossing pairings for all 20,475 four-element
subsets. It reports 28 distinct points and exactly 7,234 crossings; its
output is saved in `research/K28IndependentRecount.txt`.

All commands ran inside the configured 8 GiB, no-swap, 400% CPU cgroup. The
successful row-module build used 386.43 seconds user CPU and 100.89 seconds
system CPU (7:46.71 elapsed), with 4,697,256 KiB maximum RSS. The complete
Milestone B work is well below the additional 10 CPU-hour allowance. A
monolithic expansion approached the memory limit and was stopped before the
cap; the split kernel proof completed under the limit.

The `Axioms` target prints `upperBound_28_7234` dependencies as
`[propext, Classical.choice, Quot.sound]`, within the approved standard axiom
set. The same target continues to audit the Milestone A declarations.

Reproduce the split kernel checks and independent recount from the repository
root with:

```sh
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  bash -c 'python3 research/generate_k28_row_modules.py && python3 research/generate_k28_upper.py && bash research/build_k28_rows.sh && lake build'
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  python3 research/recount_k28.py
```

`lake build` also builds `Axioms`, which prints the new declaration's axiom
dependencies.

## Stage 0 status

Milestones A and B are complete. Milestone C is in progress: the new
`k28_c1_zero` theorem proves only the `k = 0` instance of C1. The finite
`SimpleHalfperiod` combinatorial type and its critical-swap count are now
defined, but no halfperiod C1 inequality or point-set-to-halfperiod map has
been proved. No proof of the point-set `L_1, ..., L_12` inequalities and no
lower-bound theorem is claimed.
The repository proves the upper bound 7,234 only and does not decide whether
the rectilinear crossing number is 7,233 or 7,234. The Stage 0 cap remains 10
CPU-hours total; the separately authorized Milestone B computation stayed
within its additional 10 CPU-hour limit.

### Milestone C1 proof survey (updated 2026-12-06)

The target range from the approved M0 is `k = 0, ..., 8`: at `n = 28`,
`floor(n / 3) = 9`, so the correction terms in inequality (2) of Ábrego et
al. vanish through `k = 8`. The intended Lean statement is
`3 * Nat.choose (k + 2) 2 ≤ ComputationalGeometry.ekLe x k` for every
`x : Fin 28 → Point2D` with `NoThreeCollinear x` and every `k ≤ 8`.

Three sources give related proofs, with different formalization costs:

| Source | Result and correspondence | Proof structure | Formalization implication |
|---|---|---|---|
| Lovász, Vesztergombi, Wagner, Welzl (2004), [Theorem 10, pp. 5–7 of the technical report](https://citeseerx.ist.psu.edu/document?doi=0bfbffbd6cbef3142ad587cb44014502&repid=rep1&type=pdf) | For a circular sequence, at least `3 * choose(k+1, 2)` `(≤ k)`-critical transpositions; each `(i-1)`-edge corresponds to an `i`-critical transposition, so `E_{≤k} = N_{≤k+1}` gives C1. | Gate crossings for the first/last `k` wires; count `4 * choose(k+1,2)` necessary events, subtract a savings digraph whose edge count is at most `choose(k+1,2)`. | Directly combinatorial, but requires wire trajectories, first gate events, a liberation order, and the savings-digraph injection/count. |
| Ábrego et al. (2008), [Theorem 2 and its proof, §2–3, pp. 2–5](https://www.ifisica.uaslp.br/~gsalazar/RESEARCH/kedgescrkn.pdf) | For any `n`-halfperiod, `N_{≤k} ≥ 3 * choose(k+1,2) + 3 * choose(k-floor(n/3)+1,2) - (k-floor(n/3))*(n mod 3)`. The point-set edge bound follows via pseudoedge/critical-transposition correspondence. | Minimize the whole cumulative vector among halfperiods; prove a minimal sequence has exactly three extreme elements; delete those three to get an `(n-3)`-halfperiod; use Proposition 5 to count the three intervening blocks. | This is the best shared foundation for C1, later C2, and a finite combinatorial M1 encoding. It is discrete and avoids geometric point motion. For `n=28, k≤8`, its correction terms are zero and yield C1. |
| Ábrego et al. (2011), [Theorem 9, §3, pp. 7–8](https://arxiv.org/pdf/math/0608610v2) | Same classical bound in the rectilinear setting, as the zero-correction range of inequality (2). | Lemma 8 reduces by halving-ray motion to triangular convex hull; count `3+6k` hull-incident edges and induct after deleting the hull triangle. | Geometrically transparent, but requires a continuous-motion/order-type mutation theory and a comparison of cumulative edge vectors across each mutation. The combinatorial route avoids these obligations. |

The implementation priority is therefore the full 2008 Theorem 2, not only
the zero-correction C1 range. For `n=28`, its recurrence gives the classical
range through halfperiod index `k=11`, corresponding to point-set values
`L₀,...,L₁₁`; it does not give the 2011 strengthening `L₁₂=314`. The 2004
Theorem 10 is an independent proof of the classical base inequality and a
cross-check of indexing; the 2011 Theorem 9 gives the geometric alternative,
but will not be the initial formalization route.

`LeanGeometricGraphTheory/AllowableSequence.lean` now defines
`SimpleHalfperiod n` as a finite sequence of permutation lists of length
`choose n 2 + 1`, with the identity and reverse endpoints, adjacent swaps,
and each unordered label pair crossed exactly once. It also defines
`SimpleHalfperiod.criticalCountLE` using the paper's two end ranges of swap
positions. These definitions introduce no geometric realization and do not
yet imply any lower bound. In particular, the `every_pair_swaps_once` field is
part of the reduced-word halfperiod specification; the adjacent-swap and
endpoint properties are not yet used to derive it.

The exact halfperiod proof obligations for the 2008 Theorem 2 are:

1. Define a finite `n`-halfperiod as a sequence of `choose n 2 + 1`
   permutations, with identity/reversal endpoints, adjacent swaps, and each
   unordered pair swapped exactly once. Prove the adjacent-swap data and the
   pair-indexed data agree; no realizability is part of this definition.
2. Define a `k`-transposition by the swap position, and `N_{≤k}` as the finite
   count at positions `≤ k` or `≥ n-k`. Make the paper's indexing conversion
   to nonoriented point-set `j`-edges explicit (`j`-edge ↔ `(j+1)`-critical
   swap; hence `E_{≤k}` ↔ `N_{≤k+1}`).
3. Define the componentwise preorder on halfperiod cumulative vectors and
   prove a minimal halfperiod exists. Prove the 2008 Lemma 4: every such
   minimal halfperiod has exactly three extreme elements, by the adjacent
   swap reorderings in its proof.
4. Remove the three extreme labels and their incident transpositions. Prove
   the remaining states form an `(n-3)`-halfperiod, establish the exact
   `6k-3` critical-transposition contribution, and prove the block-counting
   inequality of Proposition 5.
5. Induct on `n` and finish the arithmetic, including the small/base and
   boundary cases needed to instantiate `n=28, k=1,...,9` in halfperiod
   indexing (point-set `k=0,...,8`).
6. For point-set application, construct a halfperiod from the projection
   sweep of a finite point configuration and prove a bijection between its
   unordered point pairs and swaps, preserving smaller-side counts. Handle
   simultaneous projection ties: under `NoThreeCollinear`, tied pairs are
   disjoint and their swaps commute, so they can be linearly ordered without
   changing any pair's smaller-side count. This is the required one-way
   reduction; do not prove a halfperiod-to-point-set realization theorem.

### Theorem 2 implementation status (updated 2026-12-06)

The halfperiod interface remains a specification: `every_pair_swaps_once` is
currently a structure field, and the projection-sweep construction from a
point set has not been implemented. This update adds two proved helper
results in `AllowableSequence.lean`: applying any label map to both sides of
an adjacent swap preserves the adjacent-swap relation, and
`criticalCountLE` is monotone in its threshold. These are local facts only;
they do not prove start-position change, deletion of labels, or a lower
bound.

The following core 2008 arguments remain unformalized and are the immediate
work queue: (i) a cyclic/start-position representation and its reindexing
lemmas, (ii) deletion of three labels with the induced `(n-3)`-halfperiod
and exact critical-swap accounting, (iii) Proposition 5's three-block
inequality, (iv) the cumulative-vector minimality argument and Lemma 4's
exactly-three-extremes conclusion, (v) the recurrence and induction proving
Theorem 2, and (vi) a one-way projection-sweep construction from a point set
with proof that point-set edge levels correspond to critical swaps. No
Theorem 2 bound `L₀,...,L₁₁` is claimed proved by this repository yet. The
2011 `L₁₂=314` strengthening remains explicitly out of scope.

### Halfperiod start rotation (partial, updated 2026-12-06)

The start-rotation proof has been started without changing the existing
Proposition 5 declaration. `AdjacentSwap.reverse` reflects a swap at
zero-based position `p` in a length-`n` list to position `n - 2 - p`.
`SimpleHalfperiod.extendedStates` extends the path through two halfperiods by
following the original states and then the reversed states. The midpoint
agrees, every transition in the extended path is an adjacent swap, and a
window beginning at any `u ≤ choose n 2` ends at the reverse of its initial
state (`rotatedStates_endpoint`).

This does not yet construct a normalized `SimpleHalfperiod` from the window.
The label bijection, event reindexing and crossed-pair uniqueness, and
`criticalCountLE` invariance under rotation remain unproved. Consequently no
start-rotation theorem or critical-count preservation is claimed complete.

### Proposition 5 potential proof (completed 2026-12-06)

The source uses one-based swap position `k` and counts a swap in a permutation
subsequence by its final permutation index. Thus the three intervals in
Proposition 5 correspond to event indices `0 ≤ i < s`, `s ≤ i < t`, and
`t ≤ i < choose n 2`, respectively. In `AdjacentSwap`, the same boundary is
the zero-based list position `k-1`. `AdjacentSwap.prefix_at_boundary` proves
that the length-`k` prefix changes from `pre ++ [a]` to `pre ++ [b]`;
`suffix_at_boundary` proves that the complementary suffix changes from
`b :: suffix` to `a :: suffix`.

The formal proof uses `SimpleHalfperiod.prefixPotential`, which counts a
chosen label set in a state's prefix, and `boundarySwapCount`, the sum of
zero/one weights over the half-open event interval `[a,b)`. The one-event
potential inequality is telescoped by induction on the interval length.
Changing the prefix length by `R-r` changes the potential by at most `R-r`.
For the tail labels `x.val ≥ n-k`, the identity endpoint has potential zero
and the reverse endpoint has potential `k`. These facts prove
`SimpleHalfperiod.proposition5`:

```lean
3 * k ≤ n + H.boundarySwapCount k 0 s
  + H.boundarySwapCount (n-k) s t
  + H.boundarySwapCount k t (Nat.choose n 2)
```

under `2*k<n` and `s≤t≤choose n 2`. The equivalent natural-subtraction form
`3*k - n ≤ C₁+C₂+C₃` is recorded by
`proposition5_iff_subtraction_form`, matching the paper's displayed
`C₁+C₂+C₃ ≥ 3k-n`. The main theorem and supporting results are in the axiom
audit. This proves Proposition 5 only; Lemma 4, label deletion, projection
sweep, and Theorem 2 remain unformalized.

The 2008 paper states its circular-sequence/halfperiod correspondence as
Goodman–Pollack's theorem and then uses generalized configurations. Our Lean
interface should work directly with finite halfperiods; the only geometric
construction required here is point set → halfperiod. A reverse realization
or a general oriented-matroid representation theorem is not needed for C1 or
C2.

The previous geometric source proof (Aichholzer et al., arXiv:math/0608610v2,
Theorem 9, §3, pp. 7–8) remains a correctness cross-check. Its steps are:

1. Lemma 8 reduces to a point set with triangular convex hull by moving
   nonconsecutive hull vertices along halving rays; Lemma 5 controls the
   cumulative edge vector at each mutation.
2. For a triangular hull, rotating rays at its three vertices gives `3 + 6k`
   hull-incident `(≤ k)`-edges.
3. Remove the three hull vertices. Each `(≤ k-2)`-edge among the remaining
   points is an `(≤ k)`-edge in the original set. Induction on `n` gives
   `E_{≤k}(S) ≥ 3 * choose(k, 2) + 3 + 6k = 3 * choose(k+2, 2)`.

For the actual point-set bridge, `LeanComputationalGeometry` already provides the
definitions of `ekLe`, `ek`, `NoThreeCollinear`, hull edges, and
`ek_zero_eq_hullCount` / `three_le_ek_zero`. The new
`LeanGeometricGraphTheory/C1LowerBound.lean` records the formal correspondence
for the base case `k = 0` as `k28_c1_zero`; its axiom dependencies are standard.
The current library does not provide the mutation/halving-ray reduction, the
triangle-hull `3 + 6k` count, or the three-vertex deletion comparison of
`ekLe`. Consequently C1 is not complete; the accepted target `k = 1, ..., 8`
remains unproved. This partial formalization does not justify the K28 lower
bound.

### Milestone C2 implementation gap (survey only; not implemented)

For `n = 28`, the stronger bounds `L_9, ..., L_12` use Theorem 2 of Ábrego et
al., §5, pp. 10–14. In the paper's notation `m = ceil((4n - 11)/9) = 12`;
the recurrence starts from `u_{m-1} = u_{11}` and defines `u_k` using a ceiling of a
rational expression in `E_{≤k-1}`. Its proof is for simple allowable
sequences: Theorem 1 bounds the number of high-level transpositions using
`E_k` and the number of `(k+1)`-critical transpositions, then induction
transfers this to `E_{≤k}`. The source also needs its two real-valued estimates
(Lemmas 1 and 2) to evaluate the recurrence. The 2008 Theorem 2 already gives
the point-set C1 bound and the `L_9`, `L_10`, and `L_11` values for `n=28`,
once the same halfperiod-to-edge correspondence is available; `L_12=314`
still requires the 2011 Theorem 2 machinery. This reuse is a future target,
not a theorem currently claimed by this repository.

The existing point-set layer supplies `leftCount`, `edgeLevel`, `ek`, `ekLe`,
the crossing identity, and a point-set-to-abstract-order-type map. It has no
allowable-sequence/halfperiod type, no point-set-to-halfperiod construction
with a proved edge-count correspondence, and no analogue of the paper's
Theorem 1 or its critical-transposition statistic. Those interfaces and
geometric/combinatorial lemmas are the C2 gap. No C2 implementation was
started in this milestone.

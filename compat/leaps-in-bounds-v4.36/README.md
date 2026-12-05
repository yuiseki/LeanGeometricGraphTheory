# Leaps in Bounds statement compatibility check

This check uses the fixed Leaps in Bounds source at
`962d70e853bd153cf2ac43e1d198bb0f1b79c2c0` and Lean `v4.36.0`. It is kept
outside the main Lake package because the latter is pinned to Lean `v4.35.0`
for LeanComputationalGeometry compatibility.

From the repository root, with the sibling `leaps-in-bounds` checkout at that
commit, run:

```sh
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
  -p CPUQuota=400% -- compat/leaps-in-bounds-v4.36/run.sh
```

The script verifies the source commit and SHA-256, builds the official
statement module on its own toolchain, compiles both the byte-identical source
snapshot and a namespace-renamed copy, then checks `Iff.rfl` for the general
position predicate, crossing pairs, crossing count, and lower/upper bound
statements. The `#print axioms` output is emitted for all five checks.

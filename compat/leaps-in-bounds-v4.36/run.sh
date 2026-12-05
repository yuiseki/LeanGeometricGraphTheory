#!/usr/bin/env bash
set -euo pipefail

compat_dir="$(cd "$(dirname "$0")" && pwd)"
formal_dir="${LEAPS_FORMAL_DIR:-$(cd "$compat_dir/../../../leaps-in-bounds/formal" && pwd)}"
expected_commit=962d70e853bd153cf2ac43e1d198bb0f1b79c2c0
expected_sha=442eefac4cf7425b1e095101c0184b6b803e721fc99c50bc69c103d0b149bdea
source_file="$formal_dir/LeapsInBounds/Statements/RectilinearCrossing.lean"
copy_file="$compat_dir/LeapsInBounds/Statements/RectilinearCrossing.lean"

actual_commit="$(git -C "$formal_dir" rev-parse HEAD)"
actual_sha="$(sha256sum "$source_file" | cut -d ' ' -f 1)"
copy_sha="$(sha256sum "$copy_file" | cut -d ' ' -f 1)"
[[ "$actual_commit" == "$expected_commit" ]]
[[ "$actual_sha" == "$expected_sha" ]]
[[ "$copy_sha" == "$expected_sha" ]]

(cd "$formal_dir" && lake build LeapsInBounds.Statements.RectilinearCrossing)

lean_path="$(cd "$formal_dir" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$compat_dir:$lean_path"
# Compile the verbatim statement snapshot and a namespace-renamed copy in the
# v4.36 environment, then compare their expanded propositions by Iff.rfl.
elan run leanprover/lean4:v4.36.0 lean --root "$compat_dir" \
  "$copy_file" -o "$compat_dir/LeapsInBounds/Statements/RectilinearCrossing.olean"
elan run leanprover/lean4:v4.36.0 lean --root "$compat_dir" \
  "$compat_dir/LeapsInBounds/Statements/RectilinearCrossingCopy.lean" \
  -o "$compat_dir/LeapsInBounds/Statements/RectilinearCrossingCopy.olean"
elan run leanprover/lean4:v4.36.0 lean --root "$compat_dir" \
  "$compat_dir/Check.lean"

printf 'Leaps commit: %s\nStatement SHA-256: %s\nIff.rfl checks: passed\n' \
  "$actual_commit" "$actual_sha"

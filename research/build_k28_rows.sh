#!/usr/bin/env bash
set -euo pipefail

for row in {00..27}; do
  lake build "LeanGeometricGraphTheory.Best028PairRow${row}"
done

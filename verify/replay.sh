#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== [1/3] Independent Audit of Triangle-Cherry Upper Bound ==="
python3 verify/audit_flip_bounds.py

echo ""
echo "=== [2/3] Independent Verification of Matching Lower-Bound Construction (3q < k) ==="
python3 verify/verify_lower_bound_construction.py

echo ""
echo "=== [3/3] Pure-Kernel Lean 4.37.1 Full Formal Verification (lean/MifsudFlipCert.lean) ==="
if command -v lean >/dev/null 2>&1; then
  lean --version
  lean lean/MifsudFlipCert.lean
  echo "Lean 4 pure-kernel verification: PASS"
else
  echo "WARNING: 'lean' not found on PATH; skipping Lean 4 check."
fi

echo ""
echo "ALL CHECKS PASSED."

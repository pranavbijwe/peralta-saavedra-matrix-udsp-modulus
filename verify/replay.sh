#!/usr/bin/env bash
# Exact replay for Peralta & Saavedra Problem 10.1 (optimal UDSP modulus for M_n(C)).
# Exits 0 iff the Lean 4 audit and the exact Q(i)/SymPy verifier both pass.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
if ! command -v lean >/dev/null 2>&1; then
  if [ -x "$HOME/.elan/bin/lean" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
  fi
fi
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
echo "[replay] Lean 4 standalone audit (strict warnings, autoImplicit false)"
python3 verify/audit_lean.py lean/PeraltaMatrixUDSP.lean --strict-warnings --require-autoimplicit-false > "$TMP/audit.json"
python3 - "$TMP/audit.json" <<'PY'
import json, sys
res = json.load(open(sys.argv[1]))
print(f"[replay] audit verdict={res['verdict']} theorems={res['theorems_checked']} warnings={res['compiler_warnings_count']}")
if res["verdict"] != "PASS" or res["compiler_warnings_count"] != 0 or res["errors"]:
    print(json.dumps(res, indent=2))
    sys.exit(1)
PY
echo "[replay] Exact Q(i)/SymPy verifier"
python3 verify/verify_peralta_10_1.py > "$TMP/verify.log"
tail -n 4 "$TMP/verify.log"
echo "[replay] OK"

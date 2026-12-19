#!/usr/bin/env bash
# Full check: build everything, then fail on any escape hatch the audit cannot see.
# `#audit_nltax` (run during the build) covers named theorems and definitions;
# this script also covers `example`s, which Lean does not keep in the environment.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
(cd "$here" && lake build 2>&1) | tee "$log" | grep -E 'audit:|error|Build completed' || true
grep -q 'Build completed successfully' "$log" || { echo "build failed"; exit 1; }
if grep -q "declaration uses 'sorry'\|declaration uses \`sorry\`" "$log"; then echo "found sorry"; exit 1; fi
if grep -rnwE 'sorry|admit|native_decide|axiom|implemented_by|extern' "$here/NlTax" --include=*.lean \
     | grep -v '/NlTax/Meta/'; then
  echo "escape hatch found in sources"; exit 1
fi
echo "check passed"

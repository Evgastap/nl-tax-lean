#!/usr/bin/env bash
# Full check: every module listed in NlTax/Audit.lean, then build everything, then fail on any
# escape hatch the audit cannot see. `#audit_nltax` (run during the build) covers every
# definition and theorem of the modules NlTax/Audit.lean imports; this script also covers
# `example`s, which Lean does not keep in the environment.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
missing="$(cd "$here" && comm -23 \
  <(find NlTax -name '*.lean' ! -path 'NlTax/Meta/*' ! -path NlTax/Audit.lean \
      | sed 's/\.lean$//; s#/#.#g' | sort) \
  <(sed -n 's/^import //p' NlTax/Audit.lean | sort))"
if [ -n "$missing" ]; then echo "not imported by NlTax/Audit.lean, so not audited: $missing"; exit 1; fi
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

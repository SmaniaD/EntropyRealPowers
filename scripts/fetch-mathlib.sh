#!/usr/bin/env bash
# Request only our direct Mathlib imports. Mathlib adds their dependencies.
# No compiled file from this proof library is downloaded.
set -euo pipefail
imports=$(find EntropyRealPowers -type f -name '*.lean' -exec \
  awk '$1 == "import" && $2 ~ /^Mathlib(\.[a-zA-Z0-9_]+)*$/ {print $2}' {} + | sort -u)
test -n "$imports"
modules=()
while IFS= read -r mod; do
  modules+=("$mod")
done <<< "$imports"
MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get "${modules[@]}"

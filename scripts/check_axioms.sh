#!/usr/bin/env bash
# check_axioms.sh <build log>
# Fails unless every `#print axioms` line in the log names only the three standard axioms,
# every Lean file contributes at least one such line, and no source file uses `sorry`,
# `native_decide` or an `axiom` declaration.
set -euo pipefail
log="$1"
shift || true
if [ "$#" -gt 0 ]; then files=("$@"); else files=(Proofs/*.lean); fi

ok='^(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*$'
fail=0

# The axiom list may be wrapped over several lines: join each report into one line first.
reports="$(awk '
  /depends on axioms:/ { if (buf != "") print buf; buf = $0; open = ($0 !~ /\]/); next }
  open { buf = buf " " $0; if ($0 ~ /\]/) open = 0; next }
  END { if (buf != "") print buf }' "$log")"

count=0
while IFS= read -r line; do
  [ -z "$line" ] && continue
  count=$((count + 1))
  list="$(printf '%s' "$line" | sed -E 's/.*depends on axioms: *\[(.*)\].*/\1/' | tr -s ' ')"
  if ! printf '%s' "$list" | grep -Eq "$ok"; then
    echo "NON-STANDARD AXIOMS: $line"
    fail=1
  fi
done <<< "$reports"
# A theorem that needs no axiom at all is reported differently; it counts as fine.
count=$((count + $(grep -c "does not depend on any axioms" "$log" || true)))

if grep -n -E "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|declaration uses .sorry." "$log"; then
  echo "The build log mentions sorry or a compiler-trusting axiom."
  fail=1
fi

for f in "${files[@]}"; do
  # Strip comments roughly (line comments and one-line doc/block comments) before searching.
  if sed -E 's/--.*$//' "$f" | grep -n -E "\b(sorry|native_decide|admit)\b|^[[:space:]]*axiom[[:space:]]" ; then
    echo "Forbidden construct in $f"
    fail=1
  fi
  if ! grep -q "^#print axioms" "$f"; then
    echo "No #print axioms in $f"
    fail=1
  fi
done

need=0
for f in "${files[@]}"; do
  need=$((need + $(grep -c "^#print axioms" "$f")))
done
echo "axiom reports in the log: $count (expected $need)"
if [ "$count" -ne "$need" ]; then
  echo "Number of axiom reports does not match the number of #print axioms commands."
  fail=1
fi

exit "$fail"

#!/bin/sh
set -eu
cd "$1"
checks="--bounds-check --pointer-check --signed-overflow-check --unsigned-overflow-check --conversion-check --div-by-zero-check"
for harness in *__harness.c; do
  name=${harness%__harness.c}
  echo "== $name"
  goto-cc -DCUTE_CBMC --function "${name}__harness" "$harness" "$name.c" -o "$name.goto"
  replaced=""
  for called in $(sed -n 's|^/\* calls: \(.*\) \*/$|\1|p' "$harness"); do
    replaced="$replaced --replace-call-with-contract $called"
  done
  enforce=--enforce-contract
  if grep -q '^/\* recursive \*/$' "$harness"; then enforce=--enforce-contract-rec; fi
  goto-instrument --dfcc "${name}__harness" "$enforce" "$name" $replaced --apply-loop-contracts "$name.goto" "$name.contracts.goto"
  cbmc "$name.contracts.goto" $checks --verbosity 4 || {
    cbmc "$name.contracts.goto" $checks --stop-on-fail --compact-trace --verbosity 4 | grep -v "__CPROVER\|write_set\|dfcc" | tail -80
    exit 1
  }
done

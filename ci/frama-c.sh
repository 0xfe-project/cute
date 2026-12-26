#!/bin/sh
set -eu
sources=$(cd "$1" && pwd)
work=$(mktemp -d)
cp "$sources"/* "$work"
cd "$work"
for source in *.c; do
  echo "== $source"
  frama-c -wp -wp-rte -warn-unsigned-overflow -wp-model Typed -wp-prover alt-ergo -wp-timeout 30 -wp-status-all -wp-fct "${source%.c}" "$source" | tee log
  grep -Eq "Proved goals: +([0-9]+) / \1$" log
done

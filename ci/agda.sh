#!/bin/sh
set -eu
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
imported=$(sed -n 's/^\(open \)*import \([^ ]*\).*$/\2/p' "$@" | tr . / | sort -u)
count=0
for file in "$@"; do
  module=${file#*/}
  if printf '%s\n' "$imported" | grep -qxF "${module%.ct}"; then continue; fi
  name=$(basename "$file" .ct)
  directory="$out/$(dirname "$file")"
  mkdir -p "$directory"
  .heff/bin/cute agda "$file" "$directory/$name.agda"
  (cd "$directory" && agda +RTS -M4G -RTS "$name.agda")
  count=$((count + 1))
done
echo "$count files, which use the rest of $#, hold in Agda"

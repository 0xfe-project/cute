#!/bin/sh
set -eu
made=test/Pages
trap 'rm -rf "$made"' EXIT
mkdir "$made"
for page in docs/tutorial/*.md docs/reference/*.md; do
  code=$made/$(basename "$page" .md | tr - _).ct
  awk '/^```cute$/ { inside = 1; next } /^```/ { if (inside) print ""; inside = 0 } inside' "$page" > "$code"
  if [ -s "$code" ]; then echo "$page"; .heff/bin/cute check "$code"; fi
done

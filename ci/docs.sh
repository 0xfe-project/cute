#!/bin/sh
set -eu
.heff/bin/cute check docs/tutorial/*.md docs/reference/*.md test/Prose/*.md
awk '/^```agda/{f=1;next}/^```/{f=0}f' README.md > .heff/Double.ct
.heff/bin/cute check .heff/Double.ct | grep "Double.ct:16:1: 42$"
rm -rf .heff/pages
.heff/bin/cute doc .heff/pages $(find lib -name '*.ct') docs/tutorial/*.md docs/reference/*.md
node ci/doc-links.mjs .heff/pages

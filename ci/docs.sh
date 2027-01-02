#!/bin/sh
set -eu
.heff/bin/cute check docs/tutorial/*.md docs/reference/*.md test/Prose/*.md
awk '/^```agda/{f=1;next}/^```/{f=0}f' README.md > .heff/Double.ct
.heff/bin/cute check .heff/Double.ct | grep "Double.ct:16:1: 42$"
rm -rf .heff/pages
.heff/bin/cute doc --link Cute=https://0xfe-project.github.io/cute-std/api .heff/pages builtin/Builtin/*.ct docs/tutorial/*.md docs/reference/*.md
node ci/doc-links.mjs .heff/pages
awk '/^```agda/{f=1;next}/^```/{f=0}f' README.md | node ci/doc-home.mjs docs/home/index.html
HOME=$(mktemp -d) sh docs/home/install.sh

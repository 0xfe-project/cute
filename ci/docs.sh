#!/bin/sh
set -eu
.heff/bin/cute check docs/tutorial/*.md docs/reference/*.md
awk '/^```agda/{f=1;next}/^```/{f=0}f' README.md > .heff/Double.ct
.heff/bin/cute check .heff/Double.ct | grep "Double.ct:16:1: 42$"

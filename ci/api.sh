#!/bin/sh
set -eu
heff build
.heff/bin/cute doc docs/api $(find lib -name '*.ct') docs/tutorial/*.md docs/reference/*.md

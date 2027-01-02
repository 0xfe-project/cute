#!/bin/sh
set -eu
heff build
.heff/bin/cute sync
.heff/bin/cute doc --link Cute=https://0xfe-project.github.io/cute-std/api docs/api builtin/Builtin/*.ct docs/tutorial/*.md docs/reference/*.md

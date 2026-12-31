#!/bin/sh
set -eu
required=$(sed -n 's/^require std \([^ ]*\) from \(.*\)$/\2@\1/p' cute.mod)
cd "${CUTE_MODCACHE:-$HOME/.cache/cute/mod}/$required/lib"
modules=$(find . -name '*.ct' | sed 's,^\./,,; s/\.ct$//; s,/,.,g; s/^/import /' | sort)
cd "$OLDPWD"
echo "$modules" > .heff/Library.ct
.heff/bin/cute check --times .heff/Library.ct

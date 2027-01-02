#!/bin/sh
set -eu

cute=$PWD/.heff/bin/cute
library=$PWD/builtin/Builtin
version=$("$cute" version | sed 's/^cute //')
work=$(mktemp -d)
trap 'chmod -R u+w "$work"; rm -rf "$work"' EXIT

export CUTE_MODCACHE="$work/cache"
export GIT_CONFIG_GLOBAL="$work/gitconfig" GIT_CONFIG_NOSYSTEM=1
git config --global "url.file://$work/.insteadOf" https://
git config --global user.name test
git config --global user.email test@example.org
git config --global init.defaultBranch main

says() {
  wanted=$1
  shift
  said=$("$@" 2>&1) || true
  case $said in
    *"$wanted"*) ;;
    *) echo "wanted: $wanted"; echo "said: $said"; exit 1 ;;
  esac
}

release() {
  git -C "$1" add -A
  git -C "$1" commit -q -m "$2"
  git -C "$1" tag -f "v$2" > /dev/null
}

bottom=$work/example.org/bottom
middle=$work/example.org/middle
beside=$work/example.org/beside
mkdir -p "$bottom/lib" "$middle/lib" "$beside/lib" "$work/top/lib"

git init -q "$bottom"
printf 'package example.org/bottom\ncute %s\n' "$version" > "$bottom/cute.mod"
printf 'data One : Type 0 where\n  one : One\n' > "$bottom/lib/Bottom.ct"
release "$bottom" 0.9.0
printf 'data Two : Type 0 where\n  two : Two\n' >> "$bottom/lib/Bottom.ct"
release "$bottom" 0.10.0

git init -q "$middle"
printf 'package example.org/middle\ncute %s\n\nrequire example.org/bottom 0.9.0\n' "$version" > "$middle/cute.mod"
printf 'open import Bottom\n\nfirst : One\nfirst => one\n' > "$middle/lib/Middle.ct"
release "$middle" 0.1.0

git init -q "$beside"
printf 'package example.org/beside\ncute %s\n\nrequire example.org/bottom 0.10.0\n' "$version" > "$beside/cute.mod"
printf 'open import Bottom\n' > "$beside/lib/Beside.ct"
release "$beside" 0.1.0

cd "$work/top"
says 'error[C1006]: there is no cute.mod in this directory or above it' "$cute" sync
printf 'package example.org/top\ncute %s\n' "$version" > cute.mod
printf 'open import Bottom\nopen import Middle\n\none-again : One\none-again => first\n\nsecond : Two\nsecond => two\n' > lib/Top.ct

"$cute" get example.org/middle@0.1.0
cd lib
"$cute" get example.org/bottom
cd ..
grep -qx 'require example.org/bottom 0.10.0' cute.mod
says '3 files hold' "$cute" check lib/Top.ct
says '3 files hold' "$cute" check
"$cute" fmt
(cd lib && says '3 files hold' "$cute" check)
says 'wrote 2 pages' "$cute" doc "$work/pages"
(cd "$work" && says 'so name the files' "$cute" check)

cp cute.mod kept.mod
cp cute.sum kept.sum

mv "$work/example.org" "$work/away.org"
"$cute" sync
cmp cute.sum kept.sum
mv "$work/away.org" "$work/example.org"

printf 'package example.org/top\ncute %s\n\nrequire example.org/middle 0.1.0\nrequire example.org/beside 0.1.0\n' "$version" > cute.mod
chmod -R u+w "$CUTE_MODCACHE"
rm -rf "$CUTE_MODCACHE"
"$cute" sync
test ! -e "$CUTE_MODCACHE/example.org/bottom@0.9.0"
printf 'open import Middle\n' > lib/Again.ct
says '3 files hold' "$cute" check lib/Again.ct
cp kept.mod cute.mod
says 'error[C1009]: example.org/top requires example.org/bottom 7.0.0, which cannot be fetched' "$cute" get example.org/bottom@7.0.0
says 'error[C1009]: the versions of example.org/nothing cannot be listed' "$cute" get example.org/nothing
says 'error[C1002]: ../bottom is not a valid package' "$cute" get ../bottom
cmp cute.mod kept.mod

echo 'data Three : Type 0 where' >> "$bottom/lib/Bottom.ct"
release "$bottom" 0.10.0
chmod -R u+w "$CUTE_MODCACHE"
rm -rf "$CUTE_MODCACHE"
says 'error[C1007]: example.org/top requires' "$cute" check lib/Top.ct
says 'error[C1008]: example.org/bottom 0.10.0 does not match cute.sum: its tag was moved' "$cute" sync

printf 'package example.org/bottom\ncute 1000.0.0\n' > "$bottom/cute.mod"
release "$bottom" 0.11.0
says 'cute.mod:2:1: error[C1005]: this package is for cute 1000.0.0 or newer' "$cute" get example.org/bottom
cmp cute.mod kept.mod

named=$work/example.org/cute-named
other=$work/example.org/other
for at in "$named" "$other"; do
  mkdir -p "$at/lib"
  git init -q "$at"
  printf 'package named\ncute %s\n' "$version" > "$at/cute.mod"
  printf 'data Four : Type 0 where\n  four : Four\n' > "$at/lib/Four.ct"
  release "$at" 0.1.0
done
release_again() {
  echo '-- again' >> "$named/lib/Four.ct"
  release "$named" "$1"
}
release_again 0.2.0
clash=$work/example.org/clash
mkdir -p "$clash/lib"
git init -q "$clash"
printf 'package example.org/clash\ncute %s\n\nrequire named 0.1.0 from example.org/other\n' "$version" > "$clash/cute.mod"
release "$clash" 0.1.0

mkdir -p "$work/new/lib"
cd "$work/new"
printf 'package new\ncute %s\n' "$version" > cute.mod
"$cute" get example.org/cute-named@0.1.0
grep -qx 'require named 0.1.0 from example.org/cute-named' cute.mod
grep -q '^example.org/cute-named 0.1.0 tree:' cute.sum
printf 'open import Four\n' > lib/New.ct
says '2 files hold' "$cute" check lib/New.ct
"$cute" get named
grep -qx 'require named 0.2.0 from example.org/cute-named' cute.mod
says '2 files hold' "$cute" check lib/New.ct
cp cute.mod kept.mod
says 'error[C1010]: example.org/clash requires named from example.org/other, but another package requires it from example.org/cute-named' "$cute" get example.org/clash
cmp cute.mod kept.mod
printf 'package new\ncute %s\n\nrequire example.org/cute-named 0.1.0\n' "$version" > cute.mod
says 'error[C1011]: new requires example.org/cute-named, but the package is named named' "$cute" sync
printf 'package new\ncute %s\n\nrequire named 0.1.0 from example.org/nowhere\n\nreplace named ../example.org/other\n' "$version" > cute.mod
"$cute" sync
says '2 files hold' "$cute" check lib/New.ct

standard=$work/github.com/0xfe-project/cute-std
mkdir -p "$standard/lib/Cute" "$work/begun"
git init -q "$standard"
printf 'package std\ncute %s\n' "$version" > "$standard/cute.mod"
printf 'open import Builtin.Nat\n\nfive : ℕ\nfive => 5\n' > "$standard/lib/Cute/Five.ct"
cd "$work/begun"
says 'run cute sync' "$cute" init
release "$standard" "$(sed -n 's/^require std \([^ ]*\) from .*/\1/p' cute.mod)"
says 'there is already a cute.mod here' "$cute" init
grep -qx 'package begun' cute.mod
says 'run cute sync in proofs' "$cute" init example.org/proofs
grep -qx 'package example.org/proofs' proofs/cute.mod
test -d proofs/lib
says 'there is already a proofs/cute.mod here' "$cute" init proofs
grep -qx 'package begun' cute.mod
rm -r proofs
printf 'open import Cute.Five\n' > lib/Uses.ct
says 'which is not fetched' "$cute" check
"$cute" sync
mkdir -p builtin/Builtin
cp "$library"/*.ct builtin/Builtin/
says 'files hold' "$cute" check lib/Uses.ct
printf 'package begun\ncute %s\n' "$version" > cute.mod
says 'which cute get github.com/0xfe-project/cute-std adds' "$cute" check lib/Uses.ct

echo 'packages are fetched, kept and checked'

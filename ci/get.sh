#!/bin/sh
set -eu

cute=$PWD/.heff/bin/cute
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
says 'there is no cute.mod in this directory or above it' "$cute" get
printf 'package example.org/top\ncute %s\n' "$version" > cute.mod
printf 'open import Bottom\nopen import Middle\n\none-again : One\none-again => first\n\nsecond : Two\nsecond => two\n' > lib/Top.ct

"$cute" get example.org/middle@0.1.0
cd lib
"$cute" get example.org/bottom
cd ..
grep -qx 'require example.org/bottom 0.10.0' cute.mod
says '3 files hold' "$cute" check lib/Top.ct

cp cute.mod kept.mod
cp cute.sum kept.sum

mv "$work/example.org" "$work/away.org"
"$cute" get
cmp cute.sum kept.sum
mv "$work/away.org" "$work/example.org"

printf 'package example.org/top\ncute %s\n\nrequire example.org/middle 0.1.0\nrequire example.org/beside 0.1.0\n' "$version" > cute.mod
chmod -R u+w "$CUTE_MODCACHE"
rm -rf "$CUTE_MODCACHE"
"$cute" get
test ! -e "$CUTE_MODCACHE/example.org/bottom@0.9.0"
printf 'open import Middle\n' > lib/Again.ct
says '3 files hold' "$cute" check lib/Again.ct
cp kept.mod cute.mod
says 'cannot be fetched' "$cute" get example.org/bottom@7.0.0
says 'cannot be listed' "$cute" get example.org/nothing
says 'is not a valid package' "$cute" get ../bottom
cmp cute.mod kept.mod

echo 'data Three : Type 0 where' >> "$bottom/lib/Bottom.ct"
release "$bottom" 0.10.0
chmod -R u+w "$CUTE_MODCACHE"
rm -rf "$CUTE_MODCACHE"
says 'which is not fetched: run cute get' "$cute" check lib/Top.ct
says 'its tag was moved' "$cute" get

printf 'package example.org/bottom\ncute 1000.0.0\n' > "$bottom/cute.mod"
release "$bottom" 0.11.0
says 'this package is for cute 1000.0.0 or newer' "$cute" get example.org/bottom
cmp cute.mod kept.mod

echo 'packages are fetched, kept and checked'

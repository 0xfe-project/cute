#!/bin/sh
set -eu

platform=$1
out=$2
version=$(sed -n 's/^version = "\(.*\)"$/\1/p' src/cute/version.hf)
name=cute-$version-$platform
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

mkdir -p "$work/$name/bin" "$work/$name/builtin" "$work/c" "$out"
heff build
heff compile app/cute/main.hf "$work/c/" --name main --backend=c
zig cc -mcpu=baseline -O2 -w "$work"/c/*.c -o "$work/$name/bin/cute" -lm

cp -R builtin/Builtin "$work/$name/builtin/"
cp LICENSE README.md CHANGELOG.md "$work/$name/"
sed '/^require /d' cute.mod > "$work/$name/cute.mod"
tar -czf "$out/$name.tar.gz" -C "$work" "$name"

mkdir "$work/away"
tar -xzf "$out/$name.tar.gz" -C "$work/away"
awk '/^```agda/{f=1;next}/^```/{f=0}f' README.md > "$work/away/Double.ct"
cd "$work/away"
"$name/bin/cute" version | grep -qx "cute $version"
"$name/bin/cute" check Double.ct | grep -qx 'Double.ct:16:1: 42'
ln -s "$name/bin/cute" linked
./linked check Double.ct | grep -qx '3 files hold'
"$name/bin/cute" check $(find "$name/builtin" -name '*.ct') &
library=$!
(cd "$name/builtin" && find Builtin -name '*.ct') | sed 's/\.ct$//; s,/,.,g; s/^/import /' > All.ct
"$name/bin/cute" check All.ct
wait "$library"
echo "$name.tar.gz"

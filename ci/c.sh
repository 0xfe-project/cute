#!/bin/sh
set -eu
work=$(mktemp -d)
for test in test/c/*.c; do
  name=$(basename "$test" .c)
  for level in 0 2; do
    cc -std=c11 -O$level -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all \
      -I"$1" "$test" "$1/$name.c" -o "$work/$name"
    "$work/$name"
  done
done

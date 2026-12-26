#!/bin/sh
set -eu
for source in "$1"/*/*.c; do
  case $source in *__harness.c) continue ;; esac
  cc -std=c11 -Wall -Wextra -Werror -c "$source" -o /dev/null
  echo "$source compiles"
done
for test in test/c/*.c; do
  name=$(basename "$test" .c)
  test -f "$1/acsl/$name.c" || continue
  for level in 0 2; do
    cc -std=c11 -O$level -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all \
      -I"$1/acsl" "$test" "$1"/acsl/*.c -o "$1/$name"
    "$1/$name"
  done
done

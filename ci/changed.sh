#!/bin/sh
set -eu

affects() {
  part=$1 pattern=$2
  if [ -z "$files" ] || ! echo "$files" | grep -qvE "$pattern"; then value=false; else value=true; fi
  echo "$part=$value"
}

if ! files=$(git diff --name-only --no-renames "$1" HEAD 2> /dev/null); then
  files=unknown
fi

site='^docs/(src/|astro\.config\.mjs$|package(-lock)?\.json$|tsconfig\.json$|site\.json$)'
workflows='^\.github/workflows/(docs|release)\.yml$|^ci/(api|release)\.sh$|^ci/doc-(moved|versions)\.mjs$'
unread="$site|$workflows|^(CHANGELOG\.md|LICENSE|\.gitignore|\.pre-commit-config\.yaml)$"
pages='^docs/home/|^docs/(index|tutorial/[^/]+)\.md$|^docs/reference/([^e]|e[^r])[^/]*\.md$|^README\.md$|^ci/(docs|get)\.sh$|^ci/doc-(links|home)\.mjs$'

affects emit "$unread"
affects test "$unread|$pages|^ci/(c|frama-c)\.sh$"
affects c "$unread|$pages"

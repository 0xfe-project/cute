#!/bin/sh
set -eu

releases=https://github.com/0xfe-project/cute/releases
home=$HOME/.cute

fail() {
  echo "install: $1" >&2
  exit 1
}

install() {
  case "$(uname -s) $(uname -m)" in
    'Darwin arm64') platform=macos-arm64 ;;
    'Linux x86_64') platform=linux-x64 ;;
    'Linux aarch64' | 'Linux arm64') platform=linux-arm64 ;;
    *) fail "there is no release of cute for $(uname -s) $(uname -m)" ;;
  esac

  version=${CUTE_VERSION:-}
  if [ -z "$version" ]; then
    latest=$(curl -fsSL -o /dev/null -w '%{url_effective}' "$releases/latest") || fail "cannot find the newest release"
    version=${latest##*/v}
  fi

  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  name=cute-$version-$platform

  echo "Installing cute $version in $home"
  for file in "$name.tar.gz" SHA256SUMS; do
    curl -fsSL -o "$work/$file" "$releases/download/v$version/$file" || fail "cannot download $file of cute $version"
  done

  cd "$work"
  grep " $name.tar.gz\$" SHA256SUMS > expected || fail "there is no checksum for $name.tar.gz"
  if command -v sha256sum > /dev/null; then sha256sum -c expected > /dev/null; else shasum -a 256 -c expected > /dev/null; fi ||
    fail "$name.tar.gz does not match its checksum"
  tar -xzf "$name.tar.gz"

  mkdir -p "$home"
  for part in bin lib builtin; do
    rm -rf "$home/$part"
    if [ -d "$name/$part" ]; then mv "$name/$part" "$home/$part"; fi
  done
  cp "$name/cute.mod" "$home/cute.mod"
  "$home/bin/cute" version

  case ":$PATH:" in
    *":$home/bin:"*) ;;
    *)
      echo
      echo "To run cute, add it to your PATH:"
      case "${SHELL:-}" in
        */fish) echo "  fish_add_path $home/bin" ;;
        */zsh) echo "  echo 'export PATH=\"$home/bin:\$PATH\"' >> ~/.zshrc" ;;
        *) echo "  echo 'export PATH=\"$home/bin:\$PATH\"' >> ~/.profile" ;;
      esac
      ;;
  esac
}

install

#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
while read -r name; do
  lean -j1 -o "$name.olean" "$name.lean"
done < modules.txt

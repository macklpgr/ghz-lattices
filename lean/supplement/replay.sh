#!/bin/sh
set -eu
cd "$(dirname "$0")"
packages=${1:-.lake/packages}
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
if [ ! -x "$lean" ] || [ ! -r "$packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/InnerProductSpace/Basic.olean" ]; then
  echo "Expected Lean 4.37.1 and built mathlib packages. See README.md." >&2
  exit 1
fi
LEAN_PATH=
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$lib"; fi
done
version=$(nice -n 10 "$lean" -j1 --version)
printf "%s\n" "$version"
case "$version" in
  "Lean (version 4.37.1,"*) ;;
  *) echo "Expected Lean 4.37.1." >&2; exit 1 ;;
esac
build=$(mktemp -d ./.replay.XXXXXXXX)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
nice -n 10 "$lean" -j1 -DwarningAsError=true -o "$build/Representatives.olean" Representatives.lean
nice -n 10 "$lean" -j1 -DwarningAsError=true Periods.lean

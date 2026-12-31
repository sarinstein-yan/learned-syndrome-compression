#!/usr/bin/env bash
# Build and recheck every local module against the pinned Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake env lean --version
lake build
report="$(lake env lean Predecoder.lean)"
printf '%s\n' "$report"
printf '%s\n' "$report" | awk '
  /depends on axioms/ {
    sub(/^.*depends on axioms: /,"")
    if ($0!="[propext]" && $0!="[propext, Classical.choice, Quot.sound]" && $0!="[propext, Quot.sound]") exit 1
    ++seen
  }
  END { if (seen!=expected) exit 1 }
' expected="$(grep -c '^alias T' Predecoder.lean)"
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' Predecoder/*.lean Predecoder.lean; then
  exit 1
fi
modules=(Predecoder/*.lean)
modules=("${modules[@]%.lean}")
printf '%s\n' "${modules[@]//\//.}" |
  LEAN_NUM_THREADS=1 lake env xargs -n 1 -P "${REPLAY_JOBS:-2}" leanchecker --verbose
printf 'Standalone kernel replay succeeded for %s library modules. The public index was re-elaborated.\n' "${#modules[@]}"
if [[ "${1:-}" == "--fresh" ]]; then
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose --fresh Predecoder
  printf 'Fresh replay of the public index and imported declarations passed.\n'
fi

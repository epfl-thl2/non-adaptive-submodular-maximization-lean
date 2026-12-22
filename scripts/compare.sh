#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --local ) ]]; then
  echo "Usage: scripts/compare.sh [--local]" >&2
  exit 2
fi
if [[ $# -eq 0 ]] && ! command -v landrun >/dev/null; then
  echo "Install Landrun on Linux, or use --local for a trusted checkout without sandboxing." >&2
  exit 1
fi

tools="$PWD/.lake/comparator"
if [[ ! -d "$tools" ]]; then
  git clone --depth 1 --branch v4.30.0-rc1 https://github.com/leanprover/comparator.git "$tools"
fi
if [[ $(git -C "$tools" rev-parse HEAD) != 0ff36dde148dfea82dbdcf3baf91d6e1a8195554 ]]; then
  echo "Expected Comparator v4.30.0-rc1 in $tools." >&2
  exit 1
fi
cmp lean-toolchain "$tools/lean-toolchain"
(cd "$tools" && lake build comparator lean4export/lean4export)
tool_path=$(cd "$tools" && lake env printenv PATH)
export PATH="$tool_path"

if [[ $# -eq 0 ]]; then
  exec lake env comparator comparator.json
fi

echo "Running Comparator on a trusted checkout without sandboxing."
export LEAN_ABORT_ON_PANIC=1
lake build Reference OneRound.Solution
project_path=$(lake env printenv LEAN_PATH)
tool_libs=$(cd "$tools" && lake env printenv LEAN_PATH)
# Both Comparator and lean4export have a module named Main.
LEAN_PATH="$tools/.lake/build/lib/lean:$tool_libs" PROJECT_LEAN_PATH="$project_path" \
  exec lean scripts/Compare.lean

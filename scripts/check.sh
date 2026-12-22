#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean scripts/Check.lean
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}" lake env leanchecker -v OneRound

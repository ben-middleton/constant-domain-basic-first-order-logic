#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake --wfail build
out=.lake/build/lib/lean/Audit
mkdir -p "$out"
set --
# List every required check explicitly. Compile the dependencies first.
for name in Statements Schemes Calculi AllWorlds Stabilization Arithmetic Theory
do
  echo "Checking Audit/$name.lean"
  lake env lean --trust=0 -DwarningAsError=true -o "$out/$name.olean" "Audit/$name.lean"
  set -- "$@" "Audit.$name"
done
lake env lean --trust=0 -DwarningAsError=true --run Audit/Replay.lean "$@"

#!/bin/bash
# Checks the three files, then builds build/idb.node from Commit.lean. Needs elan, gcc and Node's headers.
set -euo pipefail
cd "$(dirname "$0")"; mkdir -p build
pids=(); for f in GetAll Keys; do lean "$f.lean" & pids+=($!); done
lean -c build/Commit.c Commit.lean
for p in "${pids[@]}"; do wait "$p"; done
prefix=$(lean --print-prefix)
init=$(grep -oE 'initialize_[A-Za-z0-9_]*Commit\b' build/Commit.c | head -1)
gcc -O2 -fPIC -shared -I"$prefix/include" -I/usr/include/node -DINIT_FN="$init" addon.c build/Commit.c \
  -L"$prefix/lib/lean" -lleanshared -Wl,-rpath,"$prefix/lib/lean" -o build/idb.node

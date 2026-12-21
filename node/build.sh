#!/bin/bash
# Checks and compiles the Lean engine, then links it with addon.cc into build/idb.node.
# Needs elan, gcc and Node's headers (/usr/include/node).
set -euo pipefail
cd "$(dirname "$0")"; mkdir -p build
[ -f ~/.elan/env ] && . ~/.elan/env
(cd ../lean && lake build Engine)
prefix=$(cd ../lean && lean --print-prefix)
ir=../lean/.lake/build/ir
objects=()
for m in Idb/Tx Idb/Data Idb/Connections Engine; do
  o=build/${m//\//_}.o; objects+=("$o")
  gcc -O2 -fPIC -w -I"$prefix/include" -c "$ir/$m.c" -o "$o" &
done
wait
init=$(grep -oE 'initialize_[A-Za-z0-9_]*Engine\b' "$ir/Engine.c" | tail -1)
g++ -O2 -fPIC -shared -std=c++20 -I"$prefix/include" -I/usr/include/node -DINIT_FN="$init" -DNODE_GYP_MODULE_NAME=idb \
  addon.cc "${objects[@]}" -L"$prefix/lib/lean" -lleanshared -Wl,-rpath,"$prefix/lib/lean" -o build/idb.node
echo "Built $(pwd)/build/idb.node"

#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.8.0,' >/dev/null
sha256sum --check --quiet SHA256SUMS
mods=(TuringMachine/Types TuringMachine/TapeNumber TuringMachine/TM59 DYCP Core59 DYR2 DYR5 DBLX Search59 Audit)
run=$(mktemp -d "$PWD/run-XXXXXXXX")
mkdir "$run/TuringMachine"
for mod in "${mods[@]}"; do cp "$mod.lean" "$run/$mod.lean"; done
cp lean-toolchain "$run"
reference="$PWD/reference-axioms.log"
cd "$run"
export LEAN_PATH="$PWD"
{
  lean --version
  for mod in "${mods[@]}"; do
    echo "Checking $mod"
    lean -j 1 -M 2048 -o "$mod.olean" "$mod.lean"
  done
} 2>&1 | tee TM59-check.log
grep -E 'depends on axioms:|does not depend on any axioms' TM59-check.log >axioms.log
test "$(wc -l <axioms.log)" -eq 120
cmp "$reference" axioms.log
echo "PASS: TM59 blank-tape halting iff not S; 120 axiom reports match. Log: $PWD/TM59-check.log"

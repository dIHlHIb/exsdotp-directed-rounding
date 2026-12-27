#!/bin/sh
set -eu
cd lean
export LEAN_PATH="../$1"
lean=${LEAN:-lean}
"$lean" --version
for unit in Sticky Window Operands Alignment AlignmentChecks FP32Ranges Packer FinitePack Neighbours PackerChecks RawFinite FiniteSort FiniteDispatch FiniteInputs FiniteInputChecks RawSpecials SpecialDispatch SpecialChecks; do
    "$lean" -j1 -DwarningAsError=true -o "$LEAN_PATH/$unit.olean" "$unit.lean"
    echo "checked $unit"
done

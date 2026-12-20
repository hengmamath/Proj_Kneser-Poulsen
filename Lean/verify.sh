#!/bin/sh
# Run from any directory with sh /path/to/Lean/verify.sh.
set -eu

usage() {
    printf '%s\n' 'Usage: sh verify.sh [--verbose] [--kernel] [--paranoid] [--independent] [--lean4lean] [--all-theorems] [--replay]'
}

verbose=no
kernel=no
paranoid=no
lean4lean=no
independent=no
all_theorems=no
replay=no
for mode in "$@"; do
    case "$mode" in
        --verbose) verbose=yes ;;
        --kernel) kernel=yes ;;
        --paranoid) paranoid=yes ;;
        --lean4lean) lean4lean=yes ;;
        --independent) independent=yes ;;
        --all-theorems) all_theorems=yes ;;
        --replay) replay=yes ;;
        --help|-h) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done

cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
lake build KneserPoulsen CheckStatements CheckManuscript

# Keep errors visible. By default show the dependency summary and final types.
if report=$(lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean 2>&1); then
    if [ "$verbose" = yes ]; then
        printf '%s\n' "$report"
    else
        printf '%s\n' "$report" | tail -n 5
    fi
else
    printf '%s\n' "$report" >&2
    exit 1
fi
lake env lean -DautoImplicit=false -DwarningAsError=true CheckStatements.lean
lake env lean -DautoImplicit=false -DwarningAsError=true CheckManuscript.lean
printf '%s\n' 'Expanded statements, normalizations, and manuscript comparisons passed.'

if [ "$kernel" = yes ] || [ "$paranoid" = yes ] ||
   [ "$independent" = yes ] || [ "$lean4lean" = yes ] || [ "$all_theorems" = yes ]; then
    # Run the selected checkers one at a time.
    # Use Bash for pipefail so a failed export cannot pass silently.
    lake env bash -euo pipefail -c '
        export_checked_theorems() {
            leanexport CheckStatements CheckManuscript -- \
              KneserPoulsen.kneser_poulsen KneserPoulsen.theoremA KneserPoulsen.theoremB \
              CheckStatements.euclidean CheckStatements.spherical \
              CheckStatements.volume_normalization CheckStatements.area_normalization \
              CheckStatements.finite_volumes CheckStatements.positive_finite_area \
              CheckStatements.coordinates CheckStatements.spherical_distance \
              CheckStatements.euclidean_product CheckStatements.area_product \
              CheckStatements.invariant_area CheckStatements.spherical_invariant \
              KneserPoulsen.StrictSupport.contact_measure KneserPoulsen.StrictSupport.proposition_6_1 \
              KneserPoulsen.StrictSupport.obstacle_inputs \
              KneserPoulsen.StrictSupport.norm_at_positive_density \
              KneserPoulsen.StrictSupport.lemma_8_3 KneserPoulsen.StrictSupport.boundary_comparison \
              KneserPoulsen.StrictSupport.lemma_8_4 KneserPoulsen.StrictSupport.proposition_8_1 \
              KneserPoulsen.StrictSupport.proposition_9_1 KneserPoulsen.lemma_10_1 \
              KneserPoulsen.StrictSupport.proposition_6_1_expansion \
              KneserPoulsen.StrictSupport.compact_and_greatest \
              KneserPoulsen.StrictSupport.approximation_and_order \
              KneserPoulsen.StrictSupport.proposition_8_1_expansion \
              KneserPoulsen.Radial.Proximal.second_order KneserPoulsen.Radial.lowerTests_of_expansion \
              KneserPoulsen.StrictSupport.admissible_of_all_shifts \
              KneserPoulsen.StrictSupport.expansion_iff_right \
              KneserPoulsen.StrictSupport.expansion_iff_of_barrier \
              KneserPoulsen.StrictSupport.closed_iff_expansion \
              KneserPoulsen.StrictSupport.closed_iff_annular
        }
        check_with_nanoda() {
            if [ "$1" = yes ]; then
                nanoda_bin nanoda.json
            else
                nanoda_bin nanoda.json | tail -n 1
            fi
        }
        if [ "$1" = yes ]; then
            echo "Replaying the exported proofs in an empty Lean environment..."
            export_checked_theorems | leanchecker --from-export /dev/stdin
        fi
        if [ "$4" = yes ]; then
            echo "Replaying the exported proofs with leanchecker-paranoid..."
            export_checked_theorems | leanchecker-paranoid --from-export /dev/stdin
        fi
        if [ "$2" = yes ]; then
            echo "Checking the exported proofs with Nanoda..."
            export_checked_theorems | check_with_nanoda "$3"
        fi
        if [ "$5" = yes ]; then
            echo "Checking the exported proofs with Lean4Lean..."
            export_checked_theorems | lean4lean --import /dev/stdin
        fi
        if [ "$6" = yes ]; then
            # Use the leanexport API to avoid command-line length limits.
            # Start from every theorem and follow its dependencies, just as in Audit.lean.
            lean -j1 -DwarningAsError=true --run /dev/stdin <<\LEAN | check_with_nanoda "$3"
import LeanExport.Basic
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `KneserPoulsen},
    {module := `CheckStatements}, {module := `CheckManuscript}] {}
  let kernel := env.checked.get
  let mut names : Std.HashSet Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`KneserPoulsen).isPrefixOf mod || mod == `CheckStatements || mod == `CheckManuscript then
      for n in data.constNames do
        let some ci := kernel.find? n | throw <| IO.userError s!"Missing {n}"
        if ci.isTheorem then names := names.insert n
  for n in [`KneserPoulsen.kneser_poulsen, `KneserPoulsen.theoremA, `KneserPoulsen.theoremB] do
    unless names.contains n do throw <| IO.userError s!"Missing theorem {n}"
  IO.eprintln s!"Exporting {names.size} distinct project theorems and their dependencies."
  LeanExport.dumpEnv env (some (names.toArray.qsort Name.lt).toList)
LEAN
        fi
    ' verify "$kernel" "$independent" "$verbose" "$paranoid" "$lean4lean" "$all_theorems"
fi

if [ "$replay" = yes ]; then
    # One module per process to limit peak memory on laptops.
    lake env sh -ec '
        for path in KneserPoulsen/*.lean; do
            name=${path##*/}
            leanchecker -v "KneserPoulsen.${name%.lean}"
        done
        leanchecker -v CheckStatements
        leanchecker -v CheckManuscript
    '
    printf '%s\n' 'Module replay passed.'
fi

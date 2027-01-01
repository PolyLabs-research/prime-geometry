#!/usr/bin/env bash
# Run from the analytic package. Check the explicit theorem exports, including
# dependencies, independently of any currently loaded Lean environment.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$(dirname "$(elan which lean)"):$PATH"
ulimit -s unlimited
lake build
output=$(mktemp)
config=$(mktemp)
trap 'rm -f "$output" "$config"' EXIT
lake env leanexport StaircaseAnalysis StripSigns PairDensity PairMoment -- \
  PrimeGeometry.Layers.staircase_psi_error \
  PrimeGeometry.Layers.staircase_iff_RH \
  PrimeGeometry.Layers.staircase_isBigO_iff_RH \
  PrimeGeometry.Layers.staircase_unit_iff_RH \
  PrimeGeometry.Layers.staircase_start_iff \
  PrimeGeometry.Layers.staircase_record_iff_RH \
  PrimeGeometry.Layers.staircase_squares_iff_RH \
  PrimeGeometry.Layers.staircase_square_unit_iff_RH \
  PrimeGeometry.Layers.stripChange_two_negative \
  PrimeGeometry.Layers.stripChange_four_positive \
  PrimeGeometry.Layers.stripChange_sum_gt_ten \
  PrimeGeometry.Layers.sum_stripChange_error \
  PrimeGeometry.Layers.alt_stair_identity \
  PrimeGeometry.Layers.oddRows_count \
  PrimeGeometry.Layers.oddRows_bound \
  PrimeGeometry.Layers.strips_minus_evenRows \
  PrimeGeometry.Layers.paired_split \
  PrimeGeometry.Layers.pair_support_density \
  PrimeGeometry.Layers.pairedRows_eq \
  PrimeGeometry.Layers.paired_lower_third \
  PrimeGeometry.Layers.strips_minus_paired \
  PrimeGeometry.Layers.paired_squares_iff_RH \
  PrimeGeometry.Layers.band_tail \
  PrimeGeometry.Layers.shortPairs_error \
  PrimeGeometry.Layers.shortPairs_iff_RH \
  PrimeGeometry.Layers.pairMass_sq_le \
  PrimeGeometry.Layers.RH_of_pairMass \
  PrimeGeometry.Layers.RH_of_pairMoment > "$output"
# Run the bundled binaries directly on a data file. This script is for
# trusted local source and is not an isolated build of an untrusted repo.
python3 - "$output" > "$config" <<'PY'
import json, sys
print(json.dumps(dict(export_file_path=sys.argv[1], use_stdin=False,
    permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
    unpermitted_axiom_hard_error=True, num_threads=4,
    nat_extension=True, string_extension=True)))
PY
echo "Checking the export with Nanoda"
nanoda_bin "$config"
echo "Checking the export with con-ron"
con-ron "$output"
echo "Checking the export with Lean"
leanchecker --from-export "$output"
echo "All three checks passed."

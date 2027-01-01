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
lake env leanexport StaircaseAnalysis StripSigns PairDensity PrimeSigned -- \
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
  PrimeGeometry.Layers.RH_of_pairMoment \
  PrimeGeometry.Layers.stair_jump_dvd \
  PrimeGeometry.Layers.stair_jump_log \
  PrimeGeometry.Layers.band_endpoints \
  PrimeGeometry.Layers.band_width \
  PrimeGeometry.Layers.pairMoment_blocks \
  PrimeGeometry.Layers.RH_of_blockMoment \
  PrimeGeometry.Layers.stair_step_le \
  PrimeGeometry.Layers.bandPair_width_bound \
  PrimeGeometry.Layers.index_mass_bound \
  PrimeGeometry.Layers.index_moment_bound \
  PrimeGeometry.Layers.blockMoment_width_bound \
  PrimeGeometry.Layers.blockMoment_edge \
  PrimeGeometry.Layers.late_moment_le \
  PrimeGeometry.Layers.block_mass_sq_le \
  PrimeGeometry.Layers.late_mass_le \
  PrimeGeometry.Layers.earlyPairs_error \
  PrimeGeometry.Layers.earlyPairs_iff_RH \
  PrimeGeometry.Layers.RH_of_early_signed \
  PrimeGeometry.Layers.RH_of_early_block_mass \
  PrimeGeometry.Layers.RH_of_early_blocks \
  PrimeGeometry.Layers.block_abs_sq_le \
  PrimeGeometry.Layers.powerGap_mono \
  PrimeGeometry.Layers.powerGap_nonneg \
  PrimeGeometry.Layers.powerGap_bound \
  PrimeGeometry.Layers.contrast_sub \
  PrimeGeometry.Layers.contrast_variation_Ico \
  PrimeGeometry.Layers.contrast_variation \
  PrimeGeometry.Layers.loss_contrast_step \
  PrimeGeometry.Layers.loss_contrast_bound \
  PrimeGeometry.Layers.bandPair_sub_primePair \
  PrimeGeometry.Layers.powerGap_moment \
  PrimeGeometry.Layers.loss_moment \
  PrimeGeometry.Layers.prime_block_error \
  PrimeGeometry.Layers.prime_blocks_iff \
  PrimeGeometry.Layers.RH_of_prime_blocks \
  PrimeGeometry.Layers.earlyPrimePairs_abs_error \
  PrimeGeometry.Layers.earlyPrimePairs_error \
  PrimeGeometry.Layers.earlyPrimePairs_iff_RH > "$output"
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

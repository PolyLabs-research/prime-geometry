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
lake env leanexport StaircaseAnalysis StripSigns PairDensity PrimeSigned FirstIntervals FirstSeparation FirstDilation OverlapCore NeighbourTarget StretchCriterion -- \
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
  PrimeGeometry.Layers.earlyPrimePairs_iff_RH \
  PrimeGeometry.Layers.first_linear_gap \
  PrimeGeometry.Layers.first_weight_gap \
  PrimeGeometry.Layers.firstTest_iff \
  PrimeGeometry.Layers.tilted_step \
  PrimeGeometry.Layers.tilted_sampling \
  PrimeGeometry.Layers.tilted_four_iff \
  PrimeGeometry.Layers.theta_linear \
  PrimeGeometry.Layers.theta_step \
  PrimeGeometry.Layers.theta_steps \
  PrimeGeometry.Layers.theta_scale_iff_RH \
  PrimeGeometry.Layers.primeError_eq \
  PrimeGeometry.Layers.prime_scale_iff_RH \
  PrimeGeometry.Layers.first_pair_iff \
  PrimeGeometry.Layers.tilted_first \
  PrimeGeometry.Layers.first_theta_iff_RH \
  PrimeGeometry.Layers.first_prime_iff_RH \
  PrimeGeometry.Layers.first_stair_iff_RH \
  PrimeGeometry.Layers.intervalLog_eq \
  PrimeGeometry.Layers.first_rounding_bounds \
  PrimeGeometry.Layers.first_rounding_sharp \
  PrimeGeometry.Layers.first_intervals_eq \
  PrimeGeometry.Layers.first_intervals_iff_RH \
  PrimeGeometry.Layers.firstPhase_half \
  PrimeGeometry.Layers.firstPhase_one \
  PrimeGeometry.Layers.firstPhase_zero \
  PrimeGeometry.Layers.first_complex_root \
  PrimeGeometry.Layers.wave_lipschitz \
  PrimeGeometry.Layers.wave_continuous \
  PrimeGeometry.Layers.wave_rounded \
  PrimeGeometry.Layers.first_equal_obstruction \
  PrimeGeometry.Layers.first_monotone_obstruction \
  PrimeGeometry.Layers.first_pair_separation \
  PrimeGeometry.Layers.alt_mono_bound \
  PrimeGeometry.Layers.alt_power_gap \
  PrimeGeometry.Layers.alt_theta_error \
  PrimeGeometry.Layers.alt_div \
  PrimeGeometry.Layers.alt_tilted \
  PrimeGeometry.Layers.alt_first \
  PrimeGeometry.Layers.first_theta_cancellation \
  PrimeGeometry.Layers.first_prime_cancellation \
  PrimeGeometry.Layers.overlapMask_bound \
  PrimeGeometry.Layers.overlapMask_period \
  PrimeGeometry.Layers.overlapMask_minimal \
  PrimeGeometry.Layers.overlapMask_sum \
  PrimeGeometry.Layers.overlapMask_zeros \
  PrimeGeometry.Layers.alt_tilted_rows \
  PrimeGeometry.Layers.alt_tilted_split \
  PrimeGeometry.Layers.deepMask_period \
  PrimeGeometry.Layers.deepMask_minimal \
  PrimeGeometry.Layers.deepMask_bound \
  PrimeGeometry.Layers.deepMask_gap \
  PrimeGeometry.Layers.overlap_coverage \
  PrimeGeometry.Layers.overlap_isolation \
  PrimeGeometry.Layers.overlap_cancellation \
  PrimeGeometry.Layers.overlap_absolute_lower \
  PrimeGeometry.Layers.overlap_deep_lower \
  PrimeGeometry.Layers.overlap_transfer \
  PrimeGeometry.Layers.overlap_iff_RH \
  PrimeGeometry.Layers.overlap_tail_absolute \
  PrimeGeometry.Layers.overlap_window_quotient \
  PrimeGeometry.Layers.drop_bottom_rows \
  PrimeGeometry.Layers.overlap_window_error \
  PrimeGeometry.Layers.overlap_window_iff_RH \
  PrimeGeometry.Layers.alt_at_multiple \
  PrimeGeometry.Layers.totalCost_le \
  PrimeGeometry.Layers.depthWeight_bound \
  PrimeGeometry.Layers.overlap_depth_bound \
  PrimeGeometry.Layers.overlap_depth \
  PrimeGeometry.Layers.overlap_growing_coverage \
  PrimeGeometry.Layers.overlapCut_bound \
  PrimeGeometry.Layers.overlap_growing_error \
  PrimeGeometry.Layers.overlap_growing_iff_RH \
  PrimeGeometry.Layers.weighted_rows \
  PrimeGeometry.Layers.rowWeight_eq \
  PrimeGeometry.Layers.rowWeight_bound \
  PrimeGeometry.Layers.growingTail_rows \
  PrimeGeometry.Layers.overlap_core_coverage \
  PrimeGeometry.Layers.overlap_core_drop \
  PrimeGeometry.Layers.overlap_core_error \
  PrimeGeometry.Layers.overlap_core_iff_RH \
  PrimeGeometry.Layers.overlap_prefix \
  PrimeGeometry.Layers.rows_to_bands \
  PrimeGeometry.Layers.overlapCore_bands \
  PrimeGeometry.Layers.overlapMask_prefix_bounds \
  PrimeGeometry.Layers.overlapMask_discrepancy \
  PrimeGeometry.Layers.overlapMask_discrepancy_sharp \
  PrimeGeometry.Layers.rowWeight_discrepancy_cost \
  PrimeGeometry.Layers.rowWeight_discrepancy \
  PrimeGeometry.Layers.decreasing_band_bound \
  PrimeGeometry.Layers.smooth_band_bound \
  PrimeGeometry.Layers.bandLength_pos \
  PrimeGeometry.Layers.blockLength_pos \
  PrimeGeometry.Layers.blockDensity_bound \
  PrimeGeometry.Layers.centredPrefix_end \
  PrimeGeometry.Layers.neighbour_identity \
  PrimeGeometry.Layers.bandLength_rounding \
  PrimeGeometry.Layers.blockDrift_bound \
  PrimeGeometry.Layers.blockLoss_late \
  PrimeGeometry.Layers.blockLoss_sum \
  PrimeGeometry.Layers.bandTotal_last \
  PrimeGeometry.Layers.neighbourTest_error \
  PrimeGeometry.Layers.neighbourTest_iff_RH \
  PrimeGeometry.Layers.fullBlocks_log_bound \
  PrimeGeometry.Layers.fullBlocks_dyadic_bound \
  PrimeGeometry.Layers.fullBlocks_local_bound \
  PrimeGeometry.Layers.RH_of_neighbour_blocks \
  PrimeGeometry.Layers.runValue_weighted \
  PrimeGeometry.Layers.runMass_weighted \
  PrimeGeometry.Layers.runMass_lower \
  PrimeGeometry.Layers.runMass_dual \
  PrimeGeometry.Layers.run_step_bound \
  PrimeGeometry.Layers.run_abel_bound \
  PrimeGeometry.Layers.runMass_upper \
  PrimeGeometry.Layers.stretchMass_lower \
  PrimeGeometry.Layers.centredPrefix_step \
  PrimeGeometry.Layers.stretchMass_upper \
  PrimeGeometry.Layers.stretchMass_band_errors \
  PrimeGeometry.Layers.runMass_sharp \
  PrimeGeometry.Layers.groupedMass_lower \
  PrimeGeometry.Layers.groupedMass_upper \
  PrimeGeometry.Layers.pairedStretchMass_lower \
  PrimeGeometry.Layers.pairedStretchMass_upper \
  PrimeGeometry.Layers.blockReading_le_pairedCost \
  PrimeGeometry.Layers.neighbourTest_le_totalPairedCost \
  PrimeGeometry.Layers.RH_of_totalPairedCost \
  PrimeGeometry.Layers.RH_of_paired_stretches \
  PrimeGeometry.Layers.totalPairedCost_le_totalSeparateCost \
  PrimeGeometry.Layers.RH_of_totalSeparateCost > "$output"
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

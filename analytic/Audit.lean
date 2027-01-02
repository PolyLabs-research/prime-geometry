import StaircaseAnalysis
import StripSigns
import PairDensity
import PrimeSigned
import FirstIntervals
import FirstSeparation
import FirstDilation
import OverlapCore
import NeighbourTarget
import StretchCriterion
import CombinedBarrier
import ShiftWindow
import ShiftLimit
import ShiftBarrier
import FrontBound
import MixBoundary
import ReversalWindow
import UpperSaving
import UpperWeights
import CommonCentre
import ClassTest
import ClassSufficient
import RepeatWitness
import NestTerminal
import NestSharp
import DirectCriterion
import RowStrip
import FoldJumps

open PrimeGeometry PrimeGeometry.Layers
#print axioms staircase_psi_error
#print axioms staircase_iff_RH
#print axioms staircase_isBigO_iff_RH
#print axioms staircase_unit_iff_RH
#print axioms staircase_start_iff
#print axioms staircase_record_iff_RH
#print axioms staircase_squares_iff_RH
#print axioms staircase_square_unit_iff_RH
#check staircase_start_iff
#check staircase_square_unit_iff_RH
#print stairPeriod
#print RiemannHypothesis

#print axioms stripChange_two_negative
#print axioms stripChange_four_positive
#print axioms stripChange_sum_gt_ten
#print axioms sum_stripChange_error
#print axioms alt_stair_identity
#print axioms oddRows_count
#print axioms oddRows_bound
#print axioms strips_minus_evenRows
#print axioms paired_split
#print axioms pair_support_density
#print axioms pairedRows_eq
#print axioms paired_lower_third
#print axioms strips_minus_paired
#print axioms paired_squares_iff_RH
#print axioms band_tail
#print axioms shortPairs_error
#print axioms shortPairs_iff_RH
#check oddRows_bound
#check shortPairs_iff_RH
#print bandPair
#print shortPairs

#print axioms pairMass_sq_le
#print axioms RH_of_pairMass
#print axioms RH_of_pairMoment
#check RH_of_pairMoment

#print axioms stair_jump_dvd
#print axioms stair_jump_log
#print axioms band_endpoints
#print axioms band_width
#print axioms pairMoment_blocks
#print axioms RH_of_blockMoment
#print axioms stair_step_le
#print axioms bandPair_width_bound
#print axioms index_mass_bound
#print axioms index_moment_bound
#print axioms blockMoment_width_bound
#print axioms blockMoment_edge
#print axioms late_moment_le
#print axioms block_mass_sq_le
#print axioms late_mass_le
#print axioms earlyPairs_error
#print axioms earlyPairs_iff_RH
#print axioms RH_of_early_signed
#print axioms RH_of_early_block_mass
#print axioms RH_of_early_blocks
#check earlyPairs_iff_RH
#print earlyPairs
#check RH_of_early_blocks
#print blockMoment

#print axioms block_abs_sq_le
#print axioms powerGap_mono
#print axioms powerGap_nonneg
#print axioms powerGap_bound
#print axioms contrast_sub
#print axioms contrast_variation_Ico
#print axioms contrast_variation
#print axioms loss_contrast_step
#print axioms loss_contrast_bound
#print axioms bandPair_sub_primePair
#print axioms powerGap_moment
#print axioms loss_moment
#print axioms prime_block_error
#print axioms prime_blocks_iff
#print axioms RH_of_prime_blocks
#print axioms earlyPrimePairs_abs_error
#print axioms earlyPrimePairs_error
#print axioms earlyPrimePairs_iff_RH
#check prime_block_error
#print EarlyMomentBound
#check earlyPrimePairs_iff_RH
#print earlyPrimePairs
#print primePair
#print primeError

#print axioms first_linear_gap
#print axioms first_weight_gap
#print axioms firstTest_iff
#print axioms tilted_step
#print axioms tilted_sampling
#print axioms tilted_four_iff
#print axioms theta_linear
#print axioms theta_step
#print axioms theta_steps
#print axioms theta_scale_iff_RH
#print axioms primeError_eq
#print axioms prime_scale_iff_RH
#print axioms first_pair_iff
#print axioms tilted_first
#print axioms first_theta_iff_RH
#print axioms first_prime_iff_RH
#print axioms first_stair_iff_RH
#print axioms intervalLog_eq
#print axioms first_rounding_bounds
#print axioms first_rounding_sharp
#print axioms first_intervals_eq
#print axioms first_intervals_iff_RH
#print axioms firstPhase_half
#print axioms firstPhase_one
#print axioms firstPhase_zero
#print axioms first_complex_root
#print axioms wave_lipschitz
#print axioms wave_continuous
#print axioms wave_rounded
#print axioms first_equal_obstruction
#print axioms first_monotone_obstruction
#print axioms first_pair_separation
#print FirstSquareBound
#print tilted
#print intervalLog
#check first_intervals_iff_RH
#check first_pair_separation

#print axioms alt_mono_bound
#print axioms alt_power_gap
#print axioms alt_theta_error
#print axioms alt_div
#print axioms alt_tilted
#print axioms alt_first
#print axioms first_theta_cancellation
#print axioms first_prime_cancellation
#check first_theta_cancellation
#check first_prime_cancellation

#print axioms overlapMask_bound
#print axioms overlapMask_period
#print axioms overlapMask_minimal
#print axioms overlapMask_sum
#print axioms overlapMask_zeros
#print axioms alt_tilted_rows
#print axioms alt_tilted_split
#print axioms deepMask_period
#print axioms deepMask_minimal
#print axioms deepMask_bound
#print axioms deepMask_gap
#print axioms overlap_coverage
#print axioms overlap_isolation
#print axioms overlap_cancellation
#print axioms overlap_absolute_lower
#print axioms overlap_deep_lower
#print axioms overlap_transfer
#print axioms overlap_iff_RH
#print axioms overlap_tail_absolute
#print axioms overlap_window_quotient
#print axioms drop_bottom_rows
#print axioms overlap_window_error
#print axioms overlap_window_iff_RH
#print axioms alt_at_multiple
#print axioms totalCost_le
#print axioms depthWeight_bound
#print axioms overlap_depth_bound
#print axioms overlap_depth
#print axioms overlap_growing_coverage
#print axioms overlapCut_bound
#print axioms overlap_growing_error
#print axioms overlap_growing_iff_RH
#print axioms weighted_rows
#print axioms rowWeight_eq
#print axioms rowWeight_bound
#print axioms growingTail_rows
#print axioms overlap_core_coverage
#print axioms overlap_core_drop
#print axioms overlap_core_error
#print axioms overlap_core_iff_RH
#print overlapMask
#print deepMask
#print overlapTail
#check overlap_isolation
#check overlap_iff_RH
#check overlap_tail_absolute
#print overlapLevel
#print overlapCut
#print depthWeight
#print rowWeight
#print overlapCore
#check overlap_core_coverage
#check overlap_core_error
#check overlap_core_iff_RH

#print axioms overlap_prefix
#print axioms rows_to_bands
#print axioms overlapCore_bands
#print axioms overlapMask_prefix_bounds
#print axioms overlapMask_discrepancy
#print axioms overlapMask_discrepancy_sharp
#print axioms rowWeight_discrepancy_cost
#print axioms rowWeight_discrepancy
#print axioms decreasing_band_bound
#print axioms smooth_band_bound
#print axioms bandLength_pos
#print axioms blockLength_pos
#print axioms blockDensity_bound
#print axioms centredPrefix_end
#print axioms neighbour_identity
#print axioms bandLength_rounding
#print axioms blockDrift_bound
#print axioms blockLoss_late
#print axioms blockLoss_sum
#print axioms bandTotal_last
#print axioms neighbourTest_error
#print axioms neighbourTest_iff_RH
#print axioms fullBlocks_log_bound
#print axioms fullBlocks_dyadic_bound
#print axioms fullBlocks_local_bound
#print axioms RH_of_neighbour_blocks
#print bandLength
#print bandDensity
#print meanWeight
#print centredPrefix
#print neighbourComparison
#print blockReading
#print neighbourTest
#check neighbour_identity
#check blockLoss_sum
#check neighbourTest_error
#check neighbourTest_iff_RH
#check RH_of_neighbour_blocks

#print axioms runValue_weighted
#print axioms runMass_weighted
#print axioms runMass_lower
#print axioms runMass_dual
#print axioms run_step_bound
#print axioms run_abel_bound
#print axioms runMass_upper
#print axioms stretchMass_lower
#print axioms centredPrefix_step
#print axioms stretchMass_upper
#print axioms stretchMass_band_errors
#print axioms runMass_sharp
#print axioms groupedMass_lower
#print axioms groupedMass_upper
#print axioms pairedStretchMass_lower
#print axioms pairedStretchMass_upper
#print axioms blockReading_le_pairedCost
#print axioms neighbourTest_le_totalPairedCost
#print axioms RH_of_totalPairedCost
#print axioms RH_of_paired_stretches
#print runIndex
#print runValue
#print runMass
#print pairTag
#print pairedCost
#check stretchMass_upper
#check pairedStretchMass_lower
#check pairedStretchMass_upper
#check RH_of_totalPairedCost
#check RH_of_paired_stretches
#print axioms totalPairedCost_le_totalSeparateCost
#print axioms RH_of_totalSeparateCost
#print totalSeparateCost
#check RH_of_totalSeparateCost

#print axioms removalWeight_moebius
#print axioms totalCost_half
#print axioms totalCost_log
#print axioms bandWeight_cost
#print axioms meanWeight_cost
#print axioms stretchMass_theta
#print axioms bandTotal_budget
#print axioms separateCost_budget
#print axioms removalCost_nonneg
#print axioms blockReading_le_separateCost
#print axioms separateCost_nonneg
#print axioms fullBlocks_omission
#print axioms signedCore_error_le_omission
#print axioms combinedCore_le_totalSeparateCost
#print axioms fullBlocks_cut_bound
#print axioms combinedBudget_bound
#print axioms combined_cut_rows
#print axioms combined_tail_bound
#print axioms combined_tail_log
#print axioms combined_cut_binary
#print axioms combinedCore_iff_totalSeparateCost
#print axioms RH_of_combinedCore
#print axioms signedCore_error
#print axioms signedCore_iff_RH
#print axioms first_band_weight
#print axioms first_dyadic_weight
#print axioms theta_step_lower
#print axioms bandLength_lower
#print axioms absoluteRows_length
#print axioms absoluteRows_lower
#print axioms large_dyadic_level
#print axioms absoluteRows_obstruction
#print combinedBudget
#print coreReading
#print combinedCore
#print signedCore
#print absoluteRows
#check totalCost_log
#check separateCost_budget
#check combined_tail_bound
#check combinedCore_iff_totalSeparateCost
#check RH_of_combinedCore
#check signedCore_iff_RH
#check absoluteRows_obstruction

#print axioms alt_theta_root
#print axioms alt_frozenBand_bound
#print axioms shiftedBand_bound
#print axioms shiftLimit_pos
#print axioms shift_early
#print axioms shiftPrice_nonneg
#print axioms shiftedBand_uniform
#print axioms shiftTotal_bound
#print axioms shiftTotal_saving
#print axioms removalHarm_half
#print axioms removalHarm_log
#print axioms removalRoot_le
#print axioms movedCost_error
#print axioms movedReading_error
#print axioms movedCore_error
#print axioms movedSigned_error
#print axioms shiftTotal_nonneg
#print axioms movedCore_iff_totalSeparateCost
#print axioms RH_of_movedCore
#print axioms movedSigned_iff_RH
#print axioms frozenBand_square
#print axioms alt_frozenBand
#print axioms frozenBand_shift_identity
#print axioms shiftTotal_tendsto_zero
#print axioms shiftLimit_cube
#print axioms shiftLimit_eventually
#print axioms window_eventually_shorter
#print axioms removalHarm_nonneg
#print axioms depthWeight_mass
#print axioms depthWeight_mass_log
#print axioms shift_logs
#print axioms shift_scale
#print axioms shiftedBand_congr
#print axioms frozenBand_congr
#print axioms frozenBand_bound_six
#print axioms window_group
#print axioms window_tests
#print frozenBand
#print shiftedBand
#print shiftLimit
#print shiftDepth
#print shiftTotal
#print movedCore
#print movedSigned
#check shiftedBand_bound
#check shiftTotal_saving
#check shiftTotal_tendsto_zero
#check window_eventually_shorter
#check window_tests
#check movedCore_iff_totalSeparateCost
#check RH_of_movedCore
#check movedSigned_iff_RH

#print axioms depthWeight_first
#print axioms shiftedBand_rows
#print axioms large_shift_level
#print axioms shift_retained
#print axioms shiftWeight_front
#print axioms shiftedAbsoluteRows_lower
#print axioms shiftedAbsoluteRows_obstruction
#print shiftWeight
#print shiftedAbsoluteRows
#check shiftedBand_rows
#check depthWeight_first
#check shiftWeight_front
#check shiftedAbsoluteRows_obstruction

#print axioms depthWeight_window
#print axioms front_weight
#print axioms front_endpoints
#print axioms front_replacement_bound
#print axioms front_relocation
#print axioms shiftedBand_split
#print axioms secondReading_congr
#print axioms front_remainder
#print axioms front_spacing
#print axioms front_eventually
#print axioms frontPair_of_squarefree
#print axioms frontPair_unique
#print axioms cubic_depth_formula
#print axioms cubic_depth_even
#print axioms front_first_unit
#print axioms front_price
#print axioms front_range
#print axioms two_squarefree
#print axioms reciprocal_square_sum
#print axioms removalWeight_odd_part
#print axioms removalWeight_le_self
#print axioms first_band_vanishes
#print axioms front_vanishes
#print FrontPair
#print frontReading
#print frontCopies
#print secondReading
#check front_eventually
#check front_vanishes
#check front_replacement_bound
#check front_relocation

#print axioms parityGap_sum_le
#print axioms parityGap_step
#print axioms combinedWave_step
#print axioms combinedWave_crossings
#print axioms translateReading_sub
#print axioms shiftedBand_boundary_bound
#print axioms waveBudget_nonneg
#print axioms combinedWave_sum_le
#print axioms widthSteps_sum
#print axioms pairMean_shift
#print axioms combinedWave_mean
#print axioms translateReading_zero
#print axioms translateReading_mean
#print axioms pairMean_add
#print axioms pairMean_const_mul
#print axioms pairMean_mul_const
#print axioms pairMean_neg
#print axioms pairMean_sub
#print axioms pairMean_sum
#print axioms pairMean_parity
#print axioms pairMean_parityGap
#print axioms frontCopies_rows
#print axioms depthWeight_prefix
#print axioms depthWeight_interval
#print axioms shiftWeight_wave
#print axioms secondReading_rows
#print axioms secondReading_bands
#print axioms pairMean_opposite
#print axioms pairMean_oscillation
#print axioms translateReading_opposite
#print axioms firstReversal_exists
#print axioms firstReversal_bound
#print axioms shiftRadius_le
#print axioms shiftedBand_first_reversal
#print parityGap
#print combinedWave
#print pairMean
#print translateReading
#print FirstReversal
#print boundaryReading
#check secondReading_rows
#check combinedWave_sum_le
#check translateReading_mean
#check shiftRadius_le
#check shiftedBand_boundary_bound

#print axioms upperJump_error
#print axioms upperChange_error
#print axioms reversal_overshoot_upper
#print axioms quotientHits_bound
#print axioms firstReversal_abs_sub
#print axioms firstReversal_last_step_eq
#print axioms firstReversal_overshoot_le
#print axioms firstReversal_jump_bound
#print axioms translateReading_step
#print axioms boundaryWeight_mass
#print axioms separated_card
#print axioms quotientDrop_pack
#print axioms reversal_scale
#print axioms quotientDrop_mono
#print axioms quotientDrop_spacing
#print axioms quotientDrop_last
#print axioms quotientDrop_range
#print axioms quotientDrop_pos
#print axioms dilatedSign_count
#print axioms stepRows_root
#print axioms stepRows_root_saving
#print axioms quotientHits_wide
#print axioms stepRows_prefix
#print axioms reversal_excess_error
#print axioms reversal_window
#print quotientDrop
#print quotientHits
#print stepRows
#print upperChange
#print upperJump
#check quotientHits_bound
#check quotientHits_wide
#check stepRows_root_saving
#check reversal_window

#print axioms boundary_scalar
#print axioms dilatedSign_shift
#print axioms upperAtom_pair
#print axioms sum_foldHits
#print axioms upperAtom_fold
#print axioms edgeAtom_bound
#print axioms widthForm_sum
#print axioms upperJump_widths
#print axioms widthForm_error
#print axioms upperAtom_run_error
#print axioms pairedJump_error
#print axioms pairedChange_error
#print axioms paired_upper_saving
#print axioms paired_reading_window
#print axioms paired_span_bound
#print upperAtom
#print pairedAtom
#print edgeAtom
#print foldHits
#print widthForm
#print pairedJump
#print pairedChange
#check pairedJump_error
#check pairedChange_error
#check paired_upper_saving
#check paired_reading_window
#check paired_span_bound

#print axioms widthForm_merged
#print axioms paired_common_offset
#print mergedWidth
#check paired_common_offset

#print axioms two_order_le
#print axioms cross_flip
#print axioms groupCost_bounds
#print axioms groupCost_energy
#print axioms groupCost_le_of_refines
#print axioms pairMean_antiperiod
#print axioms pairMean_mono
#print axioms pairMean_cross_zero
#print axioms pairMean_classSquare
#print axioms pairedRun_flip
#print axioms pairedRun_folded
#print axioms pairedRun_sum
#print axioms fullRun_flip
#print axioms fullRun_sum
#print axioms width_classes_card
#print axioms class_cost_sq
#print axioms pairMean_class_cost
#print axioms pairedRun_mean_cost
#print axioms fullRun_mean_cost
#print axioms grouped_paired_bounds
#print axioms grouped_upper_bound
#print axioms firstReversal_class_test
#print axioms fullRun_complement
#print axioms centredRun_flip
#print axioms pairMean_constant
#print axioms halfRun_identity
#print axioms centredRun_sum
#print axioms halfRun_class_test
#print axioms halfRun_sign
#print axioms halfRun_rows
#print axioms common_length_identity
#print axioms shiftedBand_half_classes
#print groupCost
#print classSquare
#print pairedRun
#print fullRun
#print centredRun
#check pairMean_classSquare
#check pairedRun_mean_cost
#check fullRun_mean_cost
#check halfRun_identity
#check halfRun_class_test
#check halfRun_rows
#check common_length_identity
#check shiftedBand_half_classes

#print classEndpoint
#print halfCost
#print endpointCost
#print ClassBounded
#print axioms reversal_harmonic
#print axioms halfRun_cut
#print axioms classEndpoint_high
#print axioms classEndpoint_middle
#print axioms class_alt_mass
#print axioms class_alt_negligible
#print axioms groupCost_change
#print axioms class_cut_negligible
#print axioms class_bounded_iff
#print axioms mergedWidth_power
#print axioms bandWeight_power
#print axioms mergedWidth_power_value
#print axioms mergedWidth_power_band
#print axioms groupCost_single
#print axioms class_single
#print axioms class_power_family
#print axioms overlapLevel_exp_succ
#print axioms class_heights
#print axioms class_family_lower
#print axioms class_theta_necessary
#print axioms class_family_unbounded
#check halfRun_cut
#check class_alt_negligible
#check class_cut_negligible
#check class_bounded_iff
#check class_single
#check mergedWidth_power_band
#check class_power_family
#check class_family_lower
#check class_theta_necessary
#check class_family_unbounded
#print axioms class_width_mass
#print axioms classEndpoint_quotient
#print axioms class_root_sum
#print axioms classEndpoint_bound
#print axioms class_endpoint_upper
#print axioms class_theta_sufficient
#check classEndpoint_quotient
#check class_endpoint_upper
#check class_theta_sufficient

#print repeatSign
#print repeatDyadic
#print repeatWeight
#print repeatTop
#print repeatMatrix
#print axioms repeat_collect
#print axioms repeat_exact
#print axioms repeat_odd_sum
#print axioms repeat_odd_cancel
#print axioms repeat_front
#print axioms repeat_lift
#print axioms repeat_dyadic
#print axioms repeat_band
#print axioms repeat_vanish
#print axioms repeat_conserve
#print axioms repeat_matrix
#print axioms repeat_cost
#print axioms repeat_dual
#print axioms repeat_alternating
#print axioms repeat_witness
#check repeat_exact
#check repeat_odd_sum
#check repeat_front
#check repeat_band
#check repeat_vanish
#check repeat_conserve
#check repeat_cost
#check repeat_dual
#check repeat_witness

#print nestDelta
#print nestShellWeight
#print nestJump
#print nestLayer
#print nestTerminal
#print axioms nest_chain
#print axioms nest_step
#print axioms nest_missing
#print axioms nest_shell
#print axioms nest_prime_interval
#print axioms nest_signed_mass
#print axioms nest_mass_exact
#print axioms nest_mass
#print axioms nest_jump
#print axioms nest_location
#print axioms nest_center
#print axioms nest_reading
#print axioms nest_by_class
#print axioms nest_layer_cost
#print axioms nest_cost
#print axioms nest_reference
#print axioms nest_blocks
#print axioms nest_geometric
#print axioms nest_cut
#print axioms nest_signed_test
#check nest_shell
#check nest_missing
#check nest_prime_interval
#check nest_mass_exact
#check nest_reading
#check nest_cost
#check nest_blocks
#check nest_cut
#check nest_signed_test

#print nestPrice
#print nestPsi
#print nestPsiCost
#print nestRatio
#print nestWidth
#print nestOne
#print nestScale
#print axioms class_root_negligible
#print axioms nest_price_change
#print axioms nest_theta_price
#print axioms nest_powers_negligible
#print axioms nest_powers_iff
#print axioms nest_psi_signed_test
#print axioms nest_end_bounds
#print axioms nest_lcm
#print axioms nest_lcm_once
#print axioms nest_squarefree
#print axioms nest_adjacent
#print axioms nest_height
#print axioms nest_isolate
#print axioms nest_rem_pow
#print axioms nest_pick_jump
#print axioms nest_select
#print axioms nest_maximum
#print axioms nest_scale_RH
#print axioms nest_cross
#print axioms nest_width_mono
#print axioms nest_selected
#print axioms nest_one_necessary
#print axioms nest_one_global
#print axioms nest_class_RH
#print axioms nest_psi_RH
#print axioms nest_one_iff
#check class_root_negligible
#check nest_price_change
#check nest_theta_price
#check nest_powers_negligible
#check nest_powers_iff
#check nest_psi_signed_test
#check nest_end_bounds
#check nest_lcm
#check nest_lcm_once
#check nest_squarefree
#check nest_adjacent
#check nest_height
#check nest_isolate
#check nest_rem_pow
#check nest_pick_jump
#check nest_select
#check nest_maximum
#check nest_scale_RH
#check nest_cross
#check nest_width_mono
#check nest_selected
#check nest_one_necessary
#check nest_one_global
#check nest_class_RH
#check nest_psi_RH
#check nest_one_iff

#print nestTail
#print axioms nest_isolate_eq
#check nest_isolate_eq
#print axioms nest_keep_class
#check nest_keep_class
#print axioms nest_terminal_RH
#check nest_terminal_RH

#print nestDenom
#print nestComparison
#print NestComparisonBound
#print axioms nest_at_height
#check nest_at_height
#print axioms nest_comparison_iff_RH
#check nest_comparison_iff_RH

#print directBlock
#print directCoeff
#print directValue
#print directTail
#print directPair
#print directCut
#print directReading
#print directPrefix
#print directArea
#print DirectTailBound
#print axioms direct_block_bound
#check direct_block_bound
#print axioms direct_invert
#check direct_invert
#print axioms direct_block_exact
#check direct_block_exact
#print axioms direct_exact
#check direct_exact
#print axioms direct_block_cost
#check direct_block_cost
#print axioms direct_pair_bound
#check direct_pair_bound
#print axioms direct_row_limit
#check direct_row_limit
#print axioms direct_selected_range
#check direct_selected_range
#print axioms direct_bound
#check direct_bound
#print axioms direct_rows
#check direct_rows
#print axioms direct_tail_iff
#check direct_tail_iff
#print axioms direct_iff_RH
#check direct_iff_RH

#print PrimeGeometry.Layers.rowCentred
#print PrimeGeometry.Layers.rowOdd
#print PrimeGeometry.Layers.OddRowBound
#print axioms row_slope_bound
#check row_slope_bound
#print axioms row_harmonic
#check row_harmonic
#print axioms row_inverse
#check row_inverse
#print axioms row_moment_bound
#check row_moment_bound
#print axioms row_floor
#check row_floor
#print axioms row_prefix_linear
#check row_prefix_linear
#print axioms row_factorial
#check row_factorial
#print axioms row_factorial_bound
#check row_factorial_bound
#print axioms row_coefficients
#check row_coefficients
#print axioms row_linear_cancel
#check row_linear_cancel
#print axioms row_log_cancel
#check row_log_cancel
#print axioms row_centred_bound
#check row_centred_bound
#print axioms row_exact
#check row_exact
#print axioms row_area
#check row_area
#print axioms row_cost_bound
#check row_cost_bound
#print axioms row_initial
#check row_initial
#print axioms row_even
#check row_even
#print axioms row_even_weighted
#check row_even_weighted
#print axioms row_pair_deficit
#check row_pair_deficit
#print axioms row_pairs_bound
#check row_pairs_bound
#print axioms row_discard
#check row_discard
#print axioms row_odd_cost
#check row_odd_cost
#print axioms row_endpoint
#check row_endpoint
#print axioms row_reading_cost
#check row_reading_cost
#print axioms row_odd_iff
#check row_odd_iff
#print axioms row_odd_iff_RH
#check row_odd_iff_RH
#print axioms row_strip_coeff
#check row_strip_coeff
#print axioms row_strip_change
#check row_strip_change
#print axioms row_strip_variation
#check row_strip_variation
#print axioms row_group_saving
#check row_group_saving

#print PrimeGeometry.Layers.foldWeight
#print PrimeGeometry.Layers.foldOdd
#print PrimeGeometry.Layers.OddAxesBound
#print axioms shared_second_coeff
#check shared_second_coeff
#print axioms shared_odd_double
#check shared_odd_double
#print axioms shared_second_support
#check shared_second_support
#print axioms shared_prime_step
#check shared_prime_step
#print axioms shared_prime_power
#check shared_prime_power
#print axioms shared_prime_band
#check shared_prime_band
#print axioms shared_second_families
#check shared_second_families
#print axioms shared_second_nonzero
#check shared_second_nonzero
#print axioms shared_prime_vanish
#check shared_prime_vanish
#print axioms shared_odd_chain
#check shared_odd_chain
#print axioms fold_progression
#check fold_progression
#print axioms fold_multiple_exact
#check fold_multiple_exact
#print axioms fold_multiple_bound
#check fold_multiple_bound
#print axioms fold_prefix_bound
#check fold_prefix_bound
#print axioms fold_slope_bound
#check fold_slope_bound
#print axioms fold_inverse
#check fold_inverse
#print axioms fold_area
#check fold_area
#print axioms fold_moment_bound
#check fold_moment_bound
#print axioms fold_sieve_sparse
#check fold_sieve_sparse
#print axioms fold_sieve_bound
#check fold_sieve_bound
#print axioms fold_sieve_budget
#check fold_sieve_budget
#print axioms fold_sieve_unit
#check fold_sieve_unit
#print axioms fold_step_bound
#check fold_step_bound
#print axioms fold_step_exact
#check fold_step_exact
#print axioms fold_log_bound
#check fold_log_bound
#print axioms fold_coefficients
#check fold_coefficients
#print axioms fold_linear_cancel
#check fold_linear_cancel
#print axioms fold_log_cancel
#check fold_log_cancel
#print axioms fold_even_cost
#check fold_even_cost
#print axioms fold_rows
#check fold_rows
#print axioms fold_coefficient_cost
#check fold_coefficient_cost
#print axioms fold_weight_bound
#check fold_weight_bound
#print axioms fold_exact
#check fold_exact
#print axioms fold_sum_bound
#check fold_sum_bound
#print axioms fold_initial
#check fold_initial
#print axioms fold_discard
#check fold_discard
#print axioms fold_odd_cost
#check fold_odd_cost
#print axioms fold_endpoint
#check fold_endpoint
#print axioms fold_test_cost
#check fold_test_cost
#print axioms fold_test_iff
#check fold_test_iff
#print axioms fold_odd_iff
#check fold_odd_iff
#print axioms fold_odd_iff_RH
#check fold_odd_iff_RH
#print axioms fold_sieved_iff_RH
#check fold_sieved_iff_RH
#print axioms fold_step_flat
#check fold_step_flat
#print axioms fold_even_flat
#check fold_even_flat
#print axioms fold_two_strips
#check fold_two_strips

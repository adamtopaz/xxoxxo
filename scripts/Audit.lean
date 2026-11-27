/-
Copyright (c) 2026 The xxoxxo contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The xxoxxo contributors
-/
module

import Xxoxxo
import Lean.Util.CollectAxioms

/-! # Audit the transitive dependencies of the published results -/

open Lean Xxoxxo

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let theorems := #[
    ``MainResults.original_xxo, ``MainResults.short_torsion_translation_stabilization,
    ``MainResults.periodic_network_edit_bound, ``Robust.signed_nimber_semilinear_comparison,
    ``xxoxxo_conjecture, ``endpoint_periodicity, ``Affine.xxoxxo_conjecture_via_affine,
    ``Affine.lower, ``Affine.upper, ``Affine.exact_value, ``Affine.split_coordinate_options_shift,
    ``Affine.Octal.guy_smith_of_classical_window, ``Affine.path_period_of_checks,
    ``Affine.path_lower_of_checks, ``Affine.path_upper_of_checks,
    ``Affine.xxoo_endpoint_periodicity, ``Affine.xxoo_left_value, ``Affine.xxoo_right_value,
    ``Affine.xxoo_both_value, ``Affine.xxxxoo_endpoint_periodicity, ``Affine.xxxxoo_left_value,
    ``Affine.xxxo_endpoint_lower, ``Affine.xxxo_whole_lower, ``Affine.xxo_cycle_value,
    ``value_le_zero_of_even_white_runs, ``zero_le_value_of_even_black_runs,
    ``value_eq_zero_of_even_runs, ``value_evenRunWord,
    ``Decorated.StockGame.comparison_of_finite_tests, ``Decorated.StockGame.passes_of_direct_witness,
    ``Decorated.short_game_comparison_of_finite_tests, ``Decorated.comparison_of_references,
    ``drop_dominated_left, ``drop_dominated_right, ``bypass_reversible_left,
    ``bypass_reversible_right, ``value_of_one_color, ``Decorated.short_stock_direct_tests,
    ``Decorated.StockGame.checkPasses_iff, ``Decorated.StockGame.passes_exact_stock_iff,
    ``Decorated.CoordinateWindow.comparison_of_typed_box, ``Decorated.Marked.erase_layout_repetitions,
    ``Decorated.Marked.Capture.blockCounts_split, ``Decorated.fixed_repetitions_period,
    ``Decorated.stock_no_direct_right_witness,
    ``Decorated.stock_translation_identity, ``Decorated.jValue_add_up_lt_succ,
    ``Decorated.CoordinateWindow.compress, ``Decorated.exists_fixed_edges_repeat,
    ``Decorated.fixed_edges_card, ``Decorated.fixedWidthWindow, ``Decorated.capped_family_periodicity,
    ``Decorated.capped_repeat_value, ``Decorated.cap_cutoff_failure,
    ``Decorated.Marked.layout_options_shift, ``Robust.translated_up_eq_of_positive_exits,
    ``Robust.value_eq_add_restrict, ``Robust.value_congr, ``Robust.nsmul_up_add_star_presentation,
    ``Robust.lowerSet_invertible_iff, ``Robust.tendsto_toProfile_iff,
    ``Robust.no_continuous_add_of_strict_limit, ``Robust.original_reference_translation,
    ``Robust.endpoint_periodicity_four_touch, ``Robust.xxoxxo_conjecture_four_touch,
    ``Robust.residual_bounds, ``Robust.dicot_nimber_stock_pos, ``Robust.StabilityData.stability,
    ``oneWhite_end, ``Robust.Reward.hom_le_hom_iff, ``Robust.Reward.xxoxxo_rewarded,
    ``Robust.balanced_bipartite_value, ``Robust.opposite_bipartite_value,
    ``Robust.short_translation_stable, ``Robust.short_translation_eventually_periodic,
    ``Robust.short_nimber_translation_stable, ``Robust.normalizedCut_tendsto,
    ``Robust.exists_nonshort_profile, ``Robust.no_continuous_add, ``Robust.normalizedJ_sup_nonprincipal,
    ``Robust.pendant_saturation, ``Robust.fork_value, ``Robust.fork_shift_checks,
    ``Robust.ReferenceModel.graph_edit_stability, ``Robust.periodic_network_stability, ``Robust.xxo_word_stability,
    ``Robust.short_torsion_translation_stable_from_cutoff, ``Robust.short_torsion_translation_stable, ``Robust.dicot_vector_finite_tests,
    ``Robust.network_increment_estimate, ``Robust.sublinear_network_error, ``Robust.mixed_motifs_fraction,
    ``Robust.fork_graph_periodicity, ``Robust.fork_value_via_path, ``Robust.testSignedSemilinear_iff,
    ``Robust.value_cycle, ``Robust.xxo_graph_cycle_value, ``Robust.upSeminorm_short_dicot_lt_top,
    ``Robust.upSeminorm_add_le, ``Robust.upSeminorm_nsmul,
    ``Robust.signed_semilinear_comparison,
    ``Robust.armCut_strict_midpoint, ``Robust.oneWhite_no_affine_tail]
  for decl in theorems do
    let axioms ← collectAxioms decl
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{decl} depends on unexpected axioms {unexpected}"
    logInfo m!"{decl}: {axioms}"

import DominanceInversion

/-!
# Axiom audit

`#print axioms` for every result listed in `README.md`, grouped by the place in the paper.
Run `lake env lean Audit.lean`: every line of the output must read
`'DominanceInversion.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`
(a subset of these three is also possible).
-/

open DominanceInversion

/-! ## Section 1: eq. (1), the invariance of the simplex, eq. (2) -/
#print axioms replicator_sum_eq_zero
#print axioms replicator_sum_invariant
#print axioms replicator_openSimplex_invariant
#print axioms hasDerivWithinAt_log_replicator
#print axioms IsCoupledSolution.hasDerivWithinAt_log_ratio_x

/-! ## Sections 2.3 and 2.4: gauge, likelihoods, footnote 5 -/
#print axioms Gauge.linFit_gauge
#print axioms Gauge.logFit_gauge
#print axioms Gauge.replicatorField_linFit_gauge
#print axioms Gauge.replicatorField_logFit_gauge
#print axioms Gauge.isLinSolution_gauge_iff
#print axioms Gauge.isLogSolution_gauge_iff
#print axioms Gauge.logFit_eq_log_lik
#print axioms Gauge.lik_gauge
#print axioms Gauge.lik_gauge_div
#print axioms Gauge.posterior_gauge
#print axioms Gauge.gauge_nonneg_iff
#print axioms Gauge.exists_gauge_nonneg
#print axioms Gauge.pd_rowNormalise
#print axioms Gauge.pd_shift_rowNormalise
#print axioms Gauge.pd_profiles_differ
#print axioms Gauge.pd_shift_same_solutions_lin
#print axioms Gauge.pd_shift_same_solutions_log
#print axioms Gauge.pd_scaleRows_changes_lin
#print axioms Gauge.pd_scaleRows_changes_log
#print axioms Gauge.linFit_logProb
#print axioms Gauge.convRepresentable_iff_expectedLogLik

/-! ## Proposition 2.1, Proposition 2.2 (with Stiemke's lemma), Corollary 2.1, Remark 2.1 -/
#print axioms prop_2_1
#print axioms stiemke
#print axioms prop_2_2_of_nonempty
#print axioms prop_2_2_holds_iff
#print axioms prop_2_2_no_actions
#print axioms Representability.convRepresentable_iff_exists_pos_solution
#print axioms Representability.rowDominates_expMat_iff
#print axioms Representability.rowDominates_iff_mixedDominates_single
#print axioms Representability.prop_2_1_of_prop_2_2
#print axioms Representability.exp_vecMul_le_vecMul_expMat
#print axioms Representability.not_convRepresentable_of_vecMul
#print axioms cor_2_1
#print axioms cor_2_1_printed
#print axioms cor_2_1_one
#print axioms cor_2_1_no_actions
#print axioms Representability.one_mem_range_of_convRepresentable
#print axioms Representability.rank_fromCols_one_le
#print axioms remark_2_1_null
#print axioms remark_2_1_uniform
#print axioms remark_2_1_noMixedDominance
#print axioms remark_2_1_even_mixture
#print axioms remark_2_1_mixedDominates
#print axioms remark_2_1_excess_bounds
#print axioms remark_2_1_unique_solution
#print axioms remark_2_1_not_convRepresentable
#print axioms remark_2_1_example

/-! ## Section 2.5: Proposition 2.3, Corollary 2.2, footnote 6, weak dominance, Remark 2.2 -/
#print axioms prop_2_3
#print axioms prop_2_3_fails_one_action
#print axioms prop_2_3_fails_one_action_trajectory
#print axioms prop_2_3_iff
#print axioms cor_2_2
#print axioms cor_2_2_univ
#print axioms cor_2_2_fails_one_strategy
#print axioms cor_2_2_needs_two_actions
#print axioms cor_2_2_rate
#print axioms cor_2_2_ratio
#print axioms prod_le_inv_card_pow
#print axioms prod_le_inv_card_pow_closed
#print axioms exists_logSolution
#print axioms logSolution_unique
#print axioms logSolution_unique_Ico
#print axioms exists_logSolution_univ
#print axioms exists_linSolution
#print axioms linSolution_unique
#print axioms weak_dominance_stalls
#print axioms weak_dominance_stalls_simplex
#print axioms weak_dominance_stalls_example
#print axioms weak_dominance_two_strict_eliminated
#print axioms NecessityHalf.logFit_gap_tendsto_atBot
#print axioms NecessityHalf.logFit_gap_tendsto_zero_iff
#print axioms NecessityHalf.logFit_gap_le_of_two_strict
#print axioms linFit_le_of_rowDominates
#print axioms linFit_lt_of_rowDominates
#print axioms linFit_lt_of_strictlyDominant
#print axioms dominance_reversed
#print axioms remark_2_2_lead
#print axioms remark_2_2_coeff
#print axioms remark_2_2_survives
#print axioms remark_2_2_coeff_shifted
#print axioms remark_2_2_shift
#print axioms remark_2_2_nullclines
#print axioms remark_2_2_rest_points
#print axioms remark_2_2_saddles_centres
#print axioms remark_2_2_boundary_orientation_changes
#print axioms remark_2_2_boundary_orientation_intact

/-! ## Section 3.1: Proposition 3.1 -/
#print axioms prop_3_1
#print axioms prop_3_1_not_unique
#print axioms LogOdds.tendsto_ell_atTop_iff
#print axioms LogOdds.tendsto_ell_atBot_iff

/-! ## Section 3.2: the flows (footnote 7), Definition 3.1 and its two models -/
#print axioms Game.existsUnique_phaseFlow_log
#print axioms Game.existsUnique_phaseFlow_lin
#print axioms IsPhaseFlow.continuous
#print axioms IsPhaseFlow.map_add
#print axioms Game.existsUnique_simplexFlow_log
#print axioms Game.existsUnique_simplexFlow_lin
#print axioms Game.continuous_simplexFlow_log
#print axioms Game.continuous_simplexFlow_lin
#print axioms VertexPreservingEquiv.refl
#print axioms TopologicallyEquivalent.refl
#print axioms topologicallyEquivalent_transfer_iff
#print axioms logOddsHomeoBar_jointIncl
#print axioms logOddsHomeoBar_image_pureProfiles
#print axioms isSimplexFlow_log_iff
#print axioms isSimplexFlow_lin_iff
#print axioms topEquiv_simplex_iff
#print axioms Transfer.isEmbedding_jointIncl
#print axioms Transfer.denseRange_jointIncl
#print axioms Transfer.mem_pureProfiles_iff
#print axioms Symmetry.definition_3_1_not_symmetric
#print axioms Symmetry.topologicallyEquivalent_symm_of_injective
#print axioms Symmetry.orbit_eq_of_flow
#print axioms Sufficiency.exists_game_E_flows_ne
#print axioms Sufficiency.stagHunt_not_identity
#print axioms zeroSum_no_conjugacy
#print axioms zeroSum_no_conjugacy_rev
#print axioms zeroSum_no_conjugacy_equiv
#print axioms indifferent_conjugacy

/-! ## Section 3.2: decoupling, Definition 3.2, the two velocities -/
#print axioms Reduction.linFit_sub
#print axioms Reduction.logFit_sub
#print axioms Reduction.linFit_sub_eq_vLin
#print axioms Reduction.logFit_sub_eq_vLog
#print axioms Reduction.replicatorField_zero_eq
#print axioms Reduction.sign_xdot_lin
#print axioms Reduction.sign_xdot_log
#print axioms Reduction.gauge_toMatrix
#print axioms Reduction.boundary_incentive_zero
#print axioms Reduction.boundary_incentive_one
#print axioms Reduction.isLinSolution_univ_iff_field
#print axioms Reduction.isLogSolution_univ_iff_field

/-! ## Theorem 3.1 -/
#print axioms thm_3_1
#print axioms thm_3_1_existsUnique
#print axioms thm_3_1_nonequiv
#print axioms thm_3_1_equiv_simplex
#print axioms thm_3_1_logOdds
#print axioms thm_3_1_nonequiv_logOdds
#print axioms thm_3_1_equiv
#print axioms thm_3_1_equiv_spec
#print axioms thm_3_1_rev
#print axioms thm_3_1_rev_logOdds
#print axioms thm_3_1_nonequiv_rev_logOdds
#print axioms thm_3_1_equiv_rev
#print axioms thm_3_1_equiv_simplex_rev
#print axioms thm_3_1_characterisations
#print axioms Characterisation.condP_iff_exists_weaklyDominant
#print axioms Characterisation.condP_iff_weaklyDominantLe_not_indifferent
#print axioms Characterisation.mul_pos_iff_exists_strictlyDominant
#print axioms Characterisation.branch_weak_iff
#print axioms Characterisation.inD_iff_exists_weaklyDominant
#print axioms Characterisation.inD_iff_exists_weaklyDominantLe
#print axioms Characterisation.inD_iff_not_exists_fieldLog_eq_zero
#print axioms Characterisation.inD_iff_not_exists_fieldLin_eq_zero
#print axioms Characterisation.inD_iff_not_exists_interiorRestPoint_lin
#print axioms Characterisation.inD_iff_not_exists_interiorRestPoint_log

/-! ## Corollary 3.1, Proposition 3.2 -/
#print axioms Characterisation.inD_of_exists_strictlyDominant
#print axioms Characterisation.inD_of_prisonersDilemma
#print axioms Characterisation.inD_of_deadlock
#print axioms Characterisation.inD_of_harmony
#print axioms Characterisation.exists_weaklyDominant_of_inD
#print axioms Characterisation.not_inD_of_coordination
#print axioms Characterisation.not_inD_of_antiCoordination
#print axioms Characterisation.not_inD_of_cyclic
#print axioms Characterisation.not_inD_iff
#print axioms Characterisation.exists_not_inD_outside_classes
#print axioms Characterisation.exists_not_inD_indifferent_outside_classes
#print axioms Characterisation.exists_weaklyDominantLe_not_inD
#print axioms Sufficiency.corollary_3_1_restPoint
#print axioms prop_3_2
#print axioms prop_3_2_consequence
#print axioms prop_3_2_direct

/-! ## Remark 3.2 -/
#print axioms Displacement.vLin_eq_zero_iff
#print axioms Displacement.vLog_eq_zero_iff_rpow
#print axioms Displacement.hasDerivAt_g
#print axioms Displacement.deriv_g_pos
#print axioms Displacement.g_eq_zero_iff
#print axioms Displacement.nullclines_coincide_iff
#print axioms Displacement.barycentre
#print axioms Displacement.nullclines_coincide_iff_eta
#print axioms Displacement.logRestPoint_isNash_iff
#print axioms StagHunt.vLin_eq_zero_iff_three_fifths
#print axioms StagHunt.vLog_eq_zero_iff_sq_eq_cube
#print axioms StagHunt.existsUnique_root
#print axioms StagHunt.yDagger_bounds
#print axioms StagHunt.yDagger_approx
#print axioms StagHunt.hare_riskDominant
#print axioms StagHunt.antidiagonal_log
#print axioms StagHunt.antidiagonal_lin
#print axioms StagHunt.log_above_antidiagonal
#print axioms StagHunt.lin_below_antidiagonal
#print axioms StagHunt.logSaddle_below
#print axioms StagHunt.linSaddle_above
#print axioms StagHunt.log_not_tendsto_saddle
#print axioms StagHunt.lin_not_tendsto_saddle
#print axioms StagHunt.basin_volume_gt_half
#print axioms StagHunt.hareBasin_volume_gt_half
#print axioms StagHunt.logRestPoint_not_nash
#print axioms StagHunt.linRestPoint_nash

/-! ## Section 3.2, the paragraphs on strict dominance; Figure 2 -/
#print axioms sec_3_2_pd_velocity_pos
#print axioms sec_3_2_harmony_velocity_neg
#print axioms sec_3_2_pd_log
#print axioms sec_3_2_pd_lin
#print axioms sec_3_2_harmony_log
#print axioms sec_3_2_harmony_lin
#print axioms sec_3_2_pd_log_simplex
#print axioms sec_3_2_pd_lin_simplex
#print axioms sec_3_2_harmony_log_simplex
#print axioms sec_3_2_harmony_lin_simplex
#print axioms fig_2_log
#print axioms fig_2_lin

/-! ## Sections 3.3 and 3.4: eq. (9), (10), zero trace, Proposition 3.3, the Hessian -/
#print axioms vLog_eq_eq9
#print axioms Game.fieldLog_eq_eq9
#print axioms Game.fieldLog_isLinear_iff
#print axioms sTilde_not_affine
#print axioms Game.jacobian_fieldLog
#print axioms Game.jacobian_fieldLin
#print axioms prop_3_3
#print axioms hasDerivAt_dilog_neg_exp
#print axioms hasDerivAt_STilde
#print axioms hasDerivAt_dilog
#print axioms hasDerivAt_dilog_zero
#print axioms dilog_zero
#print axioms Game.hamLog_conserved
#print axioms Game.hamLog_conserved_flow
#print axioms Game.hamLog_eq_gPot
#print axioms Game.no_attractor_log
#print axioms Game.no_attractor_lin
#print axioms Game.not_isAsymptoticallyStable_log
#print axioms Game.not_isAsymptoticallyStable_lin
#print axioms Game.hessian_hamLog
#print axioms muHat_eq_half
#print axioms sign_muHat_of_not_condP
#print axioms muHat_mul_pos_of_matching
#print axioms muHat_mul_neg_of_mixed
#print axioms muHat_mul_ne_zero_of_E
#print axioms Game.hessForm_hamLog_indefinite
#print axioms Game.hessForm_hamLog_definite
#print axioms Game.hessForm_hamLog_types
#print axioms fully_indifferent_of_singular
#print axioms entropy_condition_of_singular
#print axioms entropy_condition_not_required
#print axioms Game.singular_hessian_at_rest
#print axioms Game.no_rest_of_equal
#print axioms Hessian.hasEigenvalue_offDiag_iff
#print axioms Game.rest_point_linearisation_trichotomy
#print axioms Hessian.degenerate_rest_points

/-! ## Section 3.4: zero-sum games, Corollary 3.2, Figure 3, Remark 3.3 -/
#print axioms zeroSum_hamLog_eq
#print axioms zeroSum_log_orbit_eq_circle
#print axioms zeroSum_klDiv_eq
#print axioms zeroSum_hamLin_eq_klSum
#print axioms zeroSum_klSum_not_const_on_circle
#print axioms zeroSum_klSum_not_conserved_log
#print axioms cor_3_2
#print axioms cor_3_2_degenerate
#print axioms cor_3_2_mu_A
#print axioms cor_3_2_mu_B
#print axioms cor_3_2_unbiased_iff
#print axioms cor_3_2_family
#print axioms cor_3_2_not_InD
#print axioms cor_3_2_min_period
#print axioms zeroSum_linear_return_time_ge
#print axioms zeroSum_linear_periodic
#print axioms cor_3_2_linear_period_unbounded
#print axioms fig_3_matchingPennies
#print axioms zeroSum_rotation_sense
#print axioms rem_3_3
#print axioms vLin_eq_rem33
#print axioms vLog_unbounded_iff
#print axioms Game.hamLin_conserved
#print axioms Game.hamLin_conserved_flow

/-! ## Appendix A: Lemma A.1 and Part I (necessity) -/
#print axioms lemma_A_1_i
#print axioms lemma_A_1_ii
#print axioms lemma_A_1_ii_bwd
#print axioms LimitTransport.isClosed_limitSet
#print axioms LimitTransport.limitSet_nonempty
#print axioms appA_display_sign_of_limit
#print axioms appA_display_sign_of_limit_ereal
#print axioms appA_display_vLin_atTop_limit_of_sign_fails
#print axioms appA_display_vLin_atBot_limit_of_sign_fails
#print axioms appA_display_vLog_atTop_limit_of_sign_fails
#print axioms appA_display_vLog_atBot_limit_of_sign_fails
#print axioms appA_display_vLin_atTop_iff
#print axioms appA_display_vLog_atTop_iff
#print axioms appA_boundary_orientations_agree_iff
#print axioms appA_sign_opposition_pos
#print axioms appA_sign_opposition_neg
#print axioms appA_sign_opposition_half_zero
#print axioms appA_sign_opposition_half_one
#print axioms appA_equal_incentives
#print axioms condP_iff_sign_opposition
#print axioms not_equiv_of_normalForms
#print axioms not_equiv_rev_of_normalForms
#print axioms corridor_log_stall
#print axioms corridor_log
#print axioms corridor_lin
#print axioms corridor_lin_fwd
#print axioms corridor_lin_bwd
#print axioms not_equiv_of_vertex_limit
#print axioms not_equiv_of_vertex_limit_bwd
#print axioms not_equiv_of_sweep
#print axioms not_equiv_of_sweep_bwd
#print axioms appA_limitSet_log_strict
#print axioms appA_limitSet_lin_strict
#print axioms no_equiv_strict
#print axioms no_equiv_strict_rev
#print axioms NecessityHalf.stall_drift_nonpos
#print axioms no_equiv_half_B1_pos
#print axioms no_equiv_half_B1_neg
#print axioms no_equiv_half_B_zero
#print axioms no_equiv_half_B1_zero_B0_pos
#print axioms no_equiv_half_B1_zero_B0_neg
#print axioms no_equiv_half
#print axioms no_equiv_half_rev

/-! ## Appendix A: Part II (sufficiency) and Part III -/
#print axioms Sufficiency.step0_velocity_vanishes
#print axioms Sufficiency.step0_both_indifferent
#print axioms OrbitEquivalence.step0_cube_not_skew
#print axioms Sufficiency.step0_distinct_restLines_not_skew
#print axioms OrbitEquivalence.exists_prod_equiv_indiffA_iff
#print axioms Sufficiency.step0Game_identity
#print axioms Sufficiency.step0_not_fixed_A
#print axioms Sufficiency.step0_speedRatio
#print axioms Sufficiency.step0_translation_A
#print axioms Sufficiency.step0_translation_B
#print axioms Energy.existsUnique_vLog_zero
#print axioms Energy.existsUnique_vLin_zero
#print axioms Characterisation.existsUnique_vLog_eq_zero_iff
#print axioms Characterisation.existsUnique_vLin_eq_zero_iff
#print axioms Characterisation.zeroSet_vLog_eq_empty_iff
#print axioms Characterisation.zeroSet_vLin_eq_empty_iff
#print axioms Energy.fderiv_fieldLog_eq_jacLog
#print axioms Energy.fderiv_fieldLin_eq_jacLin
#print axioms Energy.dLog_mul_dLin_pos
#print axioms Energy.det_jacLog_mul_det_jacLin_pos
#print axioms Energy.conserved_fieldLog
#print axioms Energy.conserved_fieldLin
#print axioms Energy.strictConvexOn_gLog
#print axioms Energy.strictConvexOn_hLin
#print axioms Energy.isEquivalent_gLog_atTop
#print axioms Energy.isEquivalent_gLog_atBot
#print axioms Energy.centre_case
#print axioms Energy.saddle_case
#print axioms Energy.centre_case_lin
#print axioms Energy.saddle_case_lin
#print axioms Energy.absEnergy_props_log
#print axioms Energy.absEnergy_props_lin
#print axioms exists_energyMatch
#print axioms Energy.exists_isEnergyMatch
#print axioms Energy.IsEnergyMatch.ratio_zero
#print axioms Energy.exists_energyHomeomorph
#print axioms topEquiv_of_match
#print axioms OrbitEquivalence.matchEquiv
#print axioms OrbitEquivalence.matchEquiv_spec
#print axioms Sufficiency.exists_energyMatch_of_not_condP
#print axioms Characterisation.partIII_first_sentence_counterexample
#print axioms Characterisation.rowDominates_two_one_iff

/-! ## Further results: counterexamples showing that hypotheses cannot be dropped, and others -/
#print axioms Hamiltonian.vLog_zero_zero
#print axioms Hessian.of_not_condP
#print axioms NecessityStrict.not_uniform_snd_log_displacement
#print axioms NecessityHalf.iUnion_log_limitSet_of_B_zero
#print axioms Representability.indifferent_nonstrict_dominant
#print axioms Energy.tendsto_vLog_atTop_of_anti
#print axioms Energy.tendsto_vLog_atBot_of_anti
#print axioms bias_term_pos_of_PD
#print axioms Payoffs.η_neg_of_PD
#print axioms Symmetry.orbit_eq_of_conj_of_surjective
#print axioms Symmetry.asymEquiv
#print axioms OrbitEquivalence.not_exists_skew_of_seq
#print axioms OrbitEquivalence.step0Game_topEquiv
#print axioms Sufficiency.step0_restLines_A
#print axioms Characterisation.vLog_ne_zero_of_condP
#print axioms appA_printed_orientations_agree_iff
#print axioms Multinomial.vLog_add_const_sign_eventually
#print axioms Energy.IsEnergyMatch.tendsto
#print axioms EnergyMap.tendsto_ratio
#print axioms Game.rest_line_of_indifferent
#print axioms NecessityStrict.snd_log_converges

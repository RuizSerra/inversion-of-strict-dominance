# Lean 4 formalisation

Machine-checked proofs for J. Ruiz-Serra, N. Ay and M. Harré, "Bayesian replicator dynamics and
the inversion of strict dominance in bimatrix games" (arXiv:2610.36345). Results, equations,
footnotes and figures are cited by their numbers in the paper; Appendix B of the paper
summarises what is checked.

The formalisation was produced by AI agents (Claude) under the first author's direction. Agents
that wrote no Lean compared each Lean statement with the paper (their reports are in `review/`).
The Lean kernel checks the proofs; what a reader has to check is that the *statements* say what
the paper says. For that it is enough to read `DominanceInversion/Defs.lean` (definitions only)
and the statements listed in the table below. `FINDINGS.md` collects what the formalisation
shows beyond the paper's statements: why each hypothesis is needed, the exact conditions behind
some remarks, and one open question.

## Result in brief

* **Theorem 3.1 is proved as stated**, for the flows of the paper on `𝓜 = 𝓢°₂ × 𝓢°₂`
  (`thm_3_1`) and in log-odds coordinates (`thm_3_1_logOdds`). The flows exist and are unique
  (`thm_3_1_existsUnique`), so the statement is not vacuous.
  * `𝒟 ⇒` non-equivalent (`thm_3_1_nonequiv`): follows the proof of Appendix A, Part I
    (Lemma A.1, limit corridors, the two mechanisms, the case analysis).
  * `ℰ ⇒` equivalent (`thm_3_1_equiv_simplex`, `thm_3_1_equiv`): uses the energy-matching maps
    of Step 5, written as a product map `h(v, w) = (α_B(v), α_A(w))`. It carries the log-linear
    field to a positive multiple of the linear field, and the time change `τ = ∫ R` and
    uniqueness of solutions give the relation of Definition 3.1. The global orbit pictures of
    Step 4 (closed level curves, separatrices) are not needed and are not formalised. For a
    fully indifferent agent the translation of Step 0 is also proved to give an equivalence
    (`Sufficiency.step0_translation_A`, `Sufficiency.step0_translation_B`).
  * The same partition holds with the two flows exchanged in Definition 3.1 (`thm_3_1_rev`).
* Every other numbered result is proved as stated, except Remarks 2.2 and 3.2 and Corollaries 3.1
  and 3.2, which are proved in part, and Remark 3.1, which is not checked.

## Versions

Lean `v4.35.0` (`lean-toolchain`), Mathlib `v4.35.0` (commit `56a00585`, `lake-manifest.json`).

## Build and audit

```sh
cd lean
lake exe cache get        # once, to fetch the prebuilt Mathlib
lake build                # compiles the 33 modules; no errors, no `sorry` warnings
lake env lean Audit.lean | python3 check_audit.py
```

`Audit.lean` runs `#print axioms` on 380 results: every result named in this file and in
`FINDINGS.md`. `check_audit.py` checks that each depends only on `propext`, `Classical.choice`
and `Quot.sound` (the three axioms of Lean's standard classical logic) and exits with an error
otherwise. Expected output: `380 results audited (0 with no axioms); offending: []; errors/warnings: []`.

None of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`,
`opaque` occurs in the sources, and no `set_option` is used:

```sh
grep -rnE "\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque)\b|set_option" DominanceInversion/
```

## Files

33 files, about 23,100 lines in `DominanceInversion/`.

| File | Contents |
|---|---|
| `Defs.lean` | all shared definitions: simplices, the replicator equation, the two fitnesses, gauge, representability, dominance, `2 × 2` games, the boundary incentives, Condition `𝒫_i`, the two velocities and fields, Definition 3.1, limit sets, the two models of `𝓜 ⊆ 𝓜̄`, the Hamiltonians |
| `Equivalence.lean` | Definition 3.1 is satisfiable and invariant under changes of coordinates |
| `Replicator.lean` | eq. (1), (2); invariance of the simplex |
| `Gauge.lean` | Sections 2.3, 2.4: gauge invariance, likelihoods, footnote 5 |
| `Stiemke.lean` | Stiemke's lemma (cited in the proof of Proposition 2.2; proved here) |
| `Representability.lean` | Propositions 2.1, 2.2, 3.2, Corollary 2.1, Remark 2.1 |
| `Inversion.lean` | Proposition 2.3, Corollary 2.2, footnote 6, dominance under the linear model |
| `Multinomial.lean` | Remark 2.2 |
| `LogOdds.lean` | Proposition 3.1 |
| `Reduction.lean` | Section 3.2: reduction of the coupled system to `ℝ²`; Definition 3.2 |
| `Transfer.lean` | the model on `𝓜 ⊆ 𝓜̄` and the model in log-odds coordinates are the same |
| `Flow.lean` | footnote 7: the phase flows exist, are unique, complete and jointly continuous |
| `LimitTransport.lean` | Lemma A.1; the vertex-limit and sweep mechanisms; limit sets in `[−∞, ∞]²` |
| `Symmetry.lean` | relabelling of agents and strategies; the two normal forms; Definition 3.1 is directional |
| `NecessityStrict.lean` | Appendix A, Part I: sign limits, global sign opposition, the main branch |
| `StrictDominance.lean` | Section 3.2 on the Prisoner's Dilemma and Harmony; Figure 2 |
| `Corridors.lean` | Appendix A, Part I: limit corridors |
| `NecessityHalf.lean` | Appendix A, Part I: the half-degenerate branch; weak dominance (after Corollary 2.2) |
| `EnergyMap.lean` | the energy-matching map of two increasing velocities (abstract) |
| `Energy.lean` | Appendix A, Part II, Steps 1 to 5 for one agent and for the Hamiltonians |
| `OrbitEquivalence.lean` | product map, time change, extension to `[−∞, ∞]²` (abstract); Step 0 |
| `Sufficiency.lean` | Theorem 3.1, `ℰ ⇒` equivalent, both models; Step 0; existence of the flows on `𝓜` |
| `Partition.lean` | Theorem 3.1 |
| `Characterisation.lean` | the descriptions of `𝒟` (Part III); Corollary 3.1; zeros of the velocities |
| `Displacement.lean` | Remark 3.2: the two nullclines, `g′ > 0`, Nash equilibria |
| `StagHunt.lean` | Remark 3.2: the Stag Hunt `(5, 0, 3, 3)`, basins |
| `Hamiltonian.lean` | Section 3.3, eq. (9), (10); zero trace; Proposition 3.3; no attractor; Remark 3.3 |
| `Hessian.lean` | Section 3.4: the Hessian and its three cases; linearisation at rest points |
| `ZeroSum.lean` | Section 3.4 on zero-sum games; Corollary 3.2; Figure 3; conjugacy |
| `Softplus.lean` | `ln(1 + e^z)` and the two velocities: derivatives, bounds, Lipschitz constants |
| `Asymptotics.lean` | one-variable lemmas on `[t₀, ∞)` |
| `ODE.lean` | autonomous ODEs: uniqueness, continuation, global existence |
| `Fence.lean` | comparison lemmas |

`ODE.lean` and `Fence.lean` are copied, and `Softplus.lean` and `Asymptotics.lean` adapted, from
the formalisation of the follow-up paper *Selection against risk dominance* (MIT licence, same
author); each file says so in its header. A few lemmas in `Inversion.lean` (softmax coordinates)
are adapted from the same source.

## How the paper's objects are encoded

* Strategy 1 is index `0`, Strategy 2 index `1`. A `2 × 2` agent is `Payoffs` `(R, S, T, P)` with
  matrix `[[R, S], [T, P]]`; a game is `Game` with `A`, `B`, each written from its own
  perspective. `Δ₀ = T − R`, `Δ₁ = P − S`; `Payoffs.CondP` is Condition `𝒫_i`; `Game.InD` is the
  set `𝒟`.
* `Real.log 0 = 0` in Lean. Every statement that takes the logarithm of a probability restricts
  to the open simplex, and "the entrywise logarithm of a probability vector" requires a strictly
  positive vector (`IsLogProbRow`).
* Definition 3.1 is `VertexPreservingEquiv emb V φ ψ` / `TopologicallyEquivalent`, with all its
  clauses (the homeomorphism `h`, the orbit condition, the continuous `τ` strictly increasing in
  `t` with `τ(z, 0) = 0`, the conjugacy, the continuous extension `h̄` fixing every vertex), for a
  state space `X` with a compactification `emb : X → Xbar`. It is used in two models: as in the
  paper, `X = 𝓜`, `Xbar = 𝓜̄`, vertices the pure profiles (`JointInterior`, `JointClosure`,
  `jointIncl`, `pureProfiles`, flows `IsSimplexFlow`); and in log-odds coordinates, `X = ℝ²`,
  `Xbar = [−∞, ∞]²`, vertices the four corners (`cemb`, `corners`, flows `IsPhaseFlow`).
  `Transfer.lean` proves that the two are the same (`topEquiv_simplex_iff`,
  `isSimplexFlow_log_iff`, `isSimplexFlow_lin_iff`), by Proposition 3.1.
* Theorems about "the flows" are stated for all phase flows of the given field, together with a
  theorem that exactly one exists (`Game.existsUnique_simplexFlow_log`, `_lin`,
  `Game.existsUnique_phaseFlow_log`, `_lin`). So no statement holds vacuously.
* "Weakly dominates" has the sense of Section 2.4: entrywise `≥` with at least one strict
  inequality.
* Mathlib has no dilogarithm. `dilog x = −∫₀ˣ ln(1 − t)/t dt` (`Defs.lean`); it is used on
  `(−∞, 0)` only, where this is `Li₂`.

## Table of results

Status: **as stated**; **in part** (the part is named); **not checked**; **(extra)** for results
the paper does not state. No result is conditional on an unproved hypothesis.

### Sections 1 and 2

| Paper | Lean | Status | Notes |
|---|---|---|---|
| eq. (1) and "the simplex is an invariant set" | `replicator_sum_eq_zero`, `replicator_sum_invariant`, `replicator_openSimplex_invariant` | in part | the computation as stated; invariance for forward time and a fitness that is continuous along the solution |
| eq. (2) | `hasDerivWithinAt_log_replicator`, `IsCoupledSolution.hasDerivWithinAt_log_ratio_x` | as stated | |
| Section 2.3, gauge invariance of both models | `Gauge.linFit_gauge`, `Gauge.logFit_gauge`, `Gauge.replicatorField_linFit_gauge`, `Gauge.replicatorField_logFit_gauge`, `Gauge.isLinSolution_gauge_iff`, `Gauge.isLogSolution_gauge_iff` | as stated | |
| Section 2.4, `Σ_k A_ik ln y_k = ln Π_k y_k^{A_ik}`; the gauge multiplies each `l_i` by `Π_k y_k^{c_k}`; likelihood ratios; non-negative representative | `Gauge.logFit_eq_log_lik`, `Gauge.lik_gauge`, `Gauge.lik_gauge_div`, `Gauge.posterior_gauge`, `Gauge.gauge_nonneg_iff`, `Gauge.exists_gauge_nonneg` | as stated | |
| Footnote 5 and "rescaling a single row changes relative fitness differences" | `Gauge.pd_rowNormalise`, `Gauge.pd_shift_rowNormalise`, `Gauge.pd_profiles_differ`, `Gauge.pd_shift_same_solutions_lin`, `Gauge.pd_shift_same_solutions_log`, `Gauge.pd_scaleRows_changes_lin`, `Gauge.pd_scaleRows_changes_log` | as stated | the footnote's numbers; the general sentence on one example |
| Section 2.4, `A_ik = ln p_i(k)` gives an expected log-likelihood | `Gauge.linFit_logProb`, `Gauge.convRepresentable_iff_expectedLogLik` | as stated | |
| **Proposition 2.1** | `prop_2_1` | as stated | including the "equivalently" clause |
| **Proposition 2.2** | `prop_2_2_of_nonempty` | as stated | for `m ≥ 1`, which the statement presupposes (`prop_2_2_holds_iff`, `prop_2_2_no_actions`) |
| Stiemke's lemma (cited in the proof of Proposition 2.2) | `stiemke` | as stated | proved here from a separation theorem |
| After Proposition 2.2: Proposition 2.1 as the case of pure `p`, `q`; Jensen | `Representability.rowDominates_expMat_iff`, `Representability.rowDominates_iff_mixedDominates_single`, `Representability.prop_2_1_of_prop_2_2`, `Representability.exp_vecMul_le_vecMul_expMat`, `Representability.not_convRepresentable_of_vecMul` | as stated | |
| **Corollary 2.1** | `cor_2_1`, `cor_2_1_printed` | as stated | also for `m = 1` (`cor_2_1_one`) |
| **Remark 2.1** | `Representability.rank_fromCols_one_le`, `remark_2_1_null`, `remark_2_1_example`, `remark_2_1_noMixedDominance`, `remark_2_1_mixedDominates`, `remark_2_1_excess_bounds`, `remark_2_1_unique_solution`, `remark_2_1_not_convRepresentable` | as stated | measure zero by a different route (dimension of the image of a smooth map); `(e − 1)²/2 ∈ (1.4762, 1.4763)` |
| **Proposition 2.3** | `prop_2_3` | as stated | the hypothesis `m ≥ 2` cannot be dropped (`prop_2_3_fails_one_action`, `prop_2_3_iff`) |
| **Corollary 2.2** | `cor_2_2`, `cor_2_2_rate`, `prod_le_inv_card_pow` | as stated | neither `n ≥ 2` nor `m ≥ 2` can be dropped (`cor_2_2_fails_one_strategy`, `cor_2_2_needs_two_actions`) |
| Footnote 6 | `exists_logSolution`, `logSolution_unique`, `logSolution_unique_Ico`, `exists_logSolution_univ` | as stated | existence and uniqueness of interior trajectories for all `n × m` games |
| After Corollary 2.2: weak dominance | `weak_dominance_two_strict_eliminated`, `weak_dominance_stalls`, `weak_dominance_stalls_simplex`, `weak_dominance_stalls_example`, `NecessityHalf.logFit_gap_tendsto_atBot`, `NecessityHalf.logFit_gap_tendsto_zero_iff` | as stated | two strict columns eliminate; one strict column can stall |
| After Corollary 2.2: dominance under the linear model; "reverses pure-strategy dominance in every `n × m` game with `m ≥ 2`" | `linFit_le_of_rowDominates`, `linFit_lt_of_rowDominates`, `linFit_lt_of_strictlyDominant`, `dominance_reversed` | as stated | |
| **Remark 2.2** | `remark_2_2_lead`, `remark_2_2_coeff`, `remark_2_2_survives`, `remark_2_2_coeff_shifted`, `remark_2_2_shift`, `remark_2_2_nullclines`, `remark_2_2_rest_points`, `remark_2_2_saddles_centres`, `remark_2_2_boundary_orientation_intact`, `remark_2_2_boundary_orientation_changes` | in part | the numbers `1.91`, `ln 6 ≈ 1.79`, `1.98`, the two nullclines and four rest points, and the sentence on boundary orientations as stated; "two saddles and two centres" for the linearisation only |

### Section 3

| Paper | Lean | Status | Notes |
|---|---|---|---|
| **Proposition 3.1** | `prop_3_1` | as stated | `ℓ̄` is the unique continuous extension, a bijection and a homeomorphism; as a bijection alone it is not unique (`prop_3_1_not_unique`) |
| Proof of Proposition 3.1, last sentence | `LogOdds.tendsto_ell_atTop_iff`, `LogOdds.tendsto_ell_atBot_iff` | as stated | per agent |
| Footnote 7: both flows are complete | `Game.existsUnique_phaseFlow_log`, `Game.existsUnique_phaseFlow_lin`, `IsPhaseFlow.continuous`, `IsPhaseFlow.map_add`, `Game.existsUnique_simplexFlow_log`, `Game.existsUnique_simplexFlow_lin`, `Game.continuous_simplexFlow_log`, `Game.continuous_simplexFlow_lin` | as stated | |
| **Definition 3.1** | `VertexPreservingEquiv`, `TopologicallyEquivalent` (`Defs.lean`); `TopologicallyEquivalent.refl`, `topEquiv_simplex_iff`, `Sufficiency.exists_game_E_flows_ne`, `Sufficiency.stagHunt_not_identity` | definition | compared clause by clause in `review/`; "the relation is not symmetric in general" (`Symmetry.definition_3_1_not_symmetric`) |
| After Definition 3.1: conjugacy does not hold in general | `zeroSum_no_conjugacy`, `zeroSum_no_conjugacy_rev`, `zeroSum_no_conjugacy_equiv` | as stated | for the matching-pennies family of Corollary 3.2, as the paper argues |
| Section 3.2: decoupling, `ẋ₁ = x₁(1 − x₁)v̇`, the two velocities | `Reduction.linFit_sub_eq_vLin`, `Reduction.logFit_sub_eq_vLog`, `Reduction.replicatorField_zero_eq`, `Reduction.sign_xdot_lin`, `Reduction.sign_xdot_log`, `Reduction.isLinSolution_univ_iff_field`, `Reduction.isLogSolution_univ_iff_field` | as stated | |
| Section 3.2: index of interior equilibria | | not checked | no index theory in Mathlib; not used in a proof |
| **Definition 3.2** and the gauge to `diag(−Δ₀, Δ₁)` | `Reduction.gauge_toMatrix`, `Reduction.boundary_incentive_zero`, `Reduction.boundary_incentive_one` | as stated | |
| **Theorem 3.1** | `thm_3_1` | as stated | on `𝓜`, for the flows of the paper; `thm_3_1_existsUnique`; in log-odds coordinates `thm_3_1_logOdds` |
| Theorem 3.1, `𝒟 ⇒` non-equivalent | `thm_3_1_nonequiv`, `thm_3_1_nonequiv_logOdds` | as stated | follows the paper's proof |
| Theorem 3.1, `ℰ ⇒` equivalent | `thm_3_1_equiv_simplex`, `thm_3_1_equiv`, `thm_3_1_equiv_spec` | as stated | by the product of the energy-matching maps and a time change |
| Theorem 3.1 with the two flows exchanged | `thm_3_1_rev`, `thm_3_1_rev_logOdds` | (extra) | the partition does not depend on the direction of Definition 3.1 |
| Theorem 3.1, the descriptions of `𝒟` | `thm_3_1_characterisations`, `Characterisation.condP_iff_exists_weaklyDominant`, `Characterisation.mul_pos_iff_exists_strictlyDominant`, `Characterisation.branch_weak_iff`, `Characterisation.inD_iff_not_exists_fieldLog_eq_zero`, `Characterisation.inD_iff_not_exists_fieldLin_eq_zero` | as stated | |
| **Remark 3.1** | | not checked | needs continuity of the hitting time of `{v = 0}`; not used in a proof |
| **Corollary 3.1** | `Characterisation.inD_of_exists_strictlyDominant`, `Characterisation.inD_of_prisonersDilemma`, `Characterisation.inD_of_deadlock`, `Characterisation.inD_of_harmony`, `Characterisation.exists_weaklyDominant_of_inD`, `Characterisation.not_inD_of_coordination`, `Characterisation.not_inD_of_antiCoordination`, `Characterisation.not_inD_of_cyclic`, `Characterisation.not_inD_iff`, `Sufficiency.corollary_3_1_restPoint` | in part | the memberships and the description of `ℰ` as stated; "the interior saddle is preserved" as rest point to rest point with the sign of the Jacobian determinant |
| **Proposition 3.2** | `prop_3_2`, `prop_3_2_consequence`, `prop_3_2_direct` | as stated | derived from Corollary 2.1, and again along the paper's proof |
| **Remark 3.2**: the two nullclines; they coincide iff `Δ₀ = −Δ₁` | `Displacement.vLin_eq_zero_iff`, `Displacement.vLog_eq_zero_iff_rpow`, `Displacement.hasDerivAt_g`, `Displacement.deriv_g_pos`, `Displacement.g_eq_zero_iff`, `Displacement.nullclines_coincide_iff`, `Displacement.barycentre` | in part | "generically", "measure-zero hyperplane" not checked |
| Remark 3.2: the Stag Hunt `(5, 0, 3, 3)` | `StagHunt.vLin_eq_zero_iff_three_fifths`, `StagHunt.vLog_eq_zero_iff_sq_eq_cube`, `StagHunt.existsUnique_root`, `StagHunt.yDagger_bounds`, `StagHunt.hare_riskDominant`, `StagHunt.antidiagonal_log`, `StagHunt.antidiagonal_lin`, `StagHunt.log_above_antidiagonal`, `StagHunt.lin_below_antidiagonal`, `StagHunt.logSaddle_below`, `StagHunt.linSaddle_above`, `StagHunt.log_not_tendsto_saddle`, `StagHunt.basin_volume_gt_half`, `StagHunt.hareBasin_volume_gt_half` | as stated | `y† ∈ (0.4301, 0.4302)`; both "more than half of the square" claims; the separatrix as a curve is not formalised |
| Remark 3.2: the Folk Theorem fails for the log-linear model | `StagHunt.logRestPoint_not_nash`, `StagHunt.linRestPoint_nash`, `Displacement.logRestPoint_isNash_iff` | as stated | for the example; in general, a log-linear rest point is a Nash equilibrium iff `η_A = η_B = 0` (both agents with `Δ₀Δ₁ < 0`) |
| Section 3.2 and Figure 2: Prisoner's Dilemma and Harmony | `sec_3_2_pd_velocity_pos`, `sec_3_2_harmony_velocity_neg`, `sec_3_2_pd_log`, `sec_3_2_pd_lin`, `sec_3_2_harmony_log`, `sec_3_2_harmony_lin`, `sec_3_2_pd_log_simplex`, `fig_2_log`, `fig_2_lin` | as stated | every interior orbit converges to the stated vertex |
| Section 3.3: eq. (9), (10); linear iff both biases vanish | `vLog_eq_eq9`, `Game.fieldLog_eq_eq9`, `Game.fieldLog_isLinear_iff`, `sTilde_not_affine` | as stated | |
| Section 3.4: zero trace | `Game.jacobian_fieldLog`, `Game.jacobian_fieldLin` | as stated | |
| Section 3.4: "the flow preserves area" | | not checked | no Liouville theorem in Mathlib |
| Section 3.4: "no interior rest point can be asymptotically stable" | `Game.not_isAsymptoticallyStable_log`, `Game.not_isAsymptoticallyStable_lin`, `Game.no_attractor_log`, `Game.no_attractor_lin` | as stated | by a different proof: from conservation of `H`, not from area |
| **Proposition 3.3** | `prop_3_3`, `hasDerivAt_dilog_neg_exp`, `hasDerivAt_STilde`, `Game.hamLog_conserved`, `Game.hamLog_conserved_flow`, `Game.hamLog_eq_gPot` | as stated | |
| Section 3.4: the Hessian `diag(−2μ̂_B, 2μ̂_A)` and the sign of `μ̂` | `Game.hessian_hamLog`, `muHat_eq_half`, `sign_muHat_of_not_condP`, `muHat_mul_pos_of_matching`, `muHat_mul_neg_of_mixed`, `Game.hessForm_hamLog_types` | as stated | at every point |
| Section 3.4, bullets 1 and 2: saddle, centre | `Game.hessForm_hamLog_indefinite`, `Game.hessForm_hamLog_definite`, `Hessian.hasEigenvalue_offDiag_iff`, `Game.rest_point_linearisation_trichotomy` | in part | signature of the Hessian and eigenvalues of the linearisation; hyperbolas, ellipses, closed orbits not checked |
| Section 3.4, bullet 3: singular Hessian | `fully_indifferent_of_singular`, `Game.singular_hessian_at_rest`, `Game.no_rest_of_equal`, `entropy_condition_of_singular` | as stated | |
| Section 3.4: unbiased zero-sum games, circles, the Kullback-Leibler sum | `zeroSum_hamLog_eq`, `zeroSum_log_orbit_eq_circle`, `zeroSum_klDiv_eq`, `zeroSum_hamLin_eq_klSum`, `zeroSum_klSum_not_const_on_circle`, `zeroSum_klSum_not_conserved_log` | as stated | Akin's theorem only for this family |
| Section 3.4: structural instability | | not checked | no precise statement |
| **Corollary 3.2** | `cor_3_2`, `cor_3_2_unbiased_iff`, `cor_3_2_mu_A`, `cor_3_2_mu_B`, `cor_3_2_min_period` | as stated | `π/|μ_A|` is the least period of every non-constant orbit; the hypothesis `μ_A ≠ 0` cannot be dropped (`cor_3_2_degenerate`) |
| Corollary 3.2: the linear period varies and diverges | `zeroSum_linear_periodic`, `zeroSum_linear_return_time_ge`, `cor_3_2_linear_period_unbounded` | in part | the orbit through `(r, 0)` is periodic with every period `≥ 2r/|μ_A|`; no period formula |
| Figure 3, caption | `fig_3_matchingPennies`, `zeroSum_rotation_sense` | as stated | `μ_A = 1`; both flows turn clockwise |
| **Remark 3.3** | `rem_3_3`, `vLin_eq_rem33`, `Game.hamLin_conserved`, `vLog_unbounded_iff` | as stated | |
| Section 3.4: `N > 2` agents | | not checked | the model is left open by the paper |
| Conclusion: "interior rest points can only be centres or saddles, except …" | `Game.rest_point_linearisation_trichotomy`, `Hessian.degenerate_rest_points` | in part | for the linearisation |

### Appendix A

| Paper | Lean | Status | Notes |
|---|---|---|---|
| "the non-empty closed set of limit points" | `LimitTransport.isClosed_limitSet`, `LimitTransport.limitSet_nonempty` | as stated | |
| **Lemma A.1** | `lemma_A_1_i`, `lemma_A_1_ii`, `lemma_A_1_ii_bwd` | as stated | for any compactification; uses only that `τ(z, ·)` is monotone |
| Part I: the four sign displays | `appA_display_sign_of_limit`, `appA_display_sign_of_limit_ereal` | as stated | signs of limits in `[−∞, ∞]` |
| Part I: global sign opposition | `appA_sign_opposition_pos`, `appA_sign_opposition_neg`, `appA_sign_opposition_half_zero`, `appA_sign_opposition_half_one`, `appA_equal_incentives`, `condP_iff_sign_opposition` | as stated | and it characterises `𝒫_i` |
| Part I: "relabelling strategies or agents as necessary" | `not_equiv_of_normalForms`, `not_equiv_rev_of_normalForms` | as stated | three symmetries of Definition 3.1 and of `𝒟` |
| Part I: limit corridors | `corridor_log_stall`, `corridor_log`, `corridor_lin`, `corridor_lin_fwd`, `corridor_lin_bwd` | as stated | the stalling case by a shorter argument than the excursion count |
| Part I: the two mechanisms | `not_equiv_of_vertex_limit`, `not_equiv_of_vertex_limit_bwd`, `not_equiv_of_sweep`, `not_equiv_of_sweep_bwd` | as stated | |
| Part I: main branch | `no_equiv_strict`, `appA_limitSet_log_strict`, `appA_limitSet_lin_strict` | as stated | |
| Part I: half-degenerate branch, the stall condition and the four cases | `NecessityHalf.stall_drift_nonpos`, `no_equiv_half_B1_pos`, `no_equiv_half_B1_neg`, `no_equiv_half_B_zero`, `no_equiv_half_B1_zero_B0_pos`, `no_equiv_half_B1_zero_B0_neg`, `no_equiv_half` | as stated | |
| Part I with the two flows exchanged | `no_equiv_strict_rev`, `no_equiv_half_rev` | (extra) | |
| Part II, Step 0 | `Sufficiency.step0_velocity_vanishes`, `Sufficiency.step0_both_indifferent`, `Sufficiency.step0_restLines_A`, `Sufficiency.step0_speedRatio`, `Sufficiency.step0_translation_A`, `Sufficiency.step0_translation_B`, `OrbitEquivalence.exists_prod_equiv_indiffA_iff` | as stated | the translation `h(v, w) = (v + c_Lin − c_Log, w)`, the continuous positive extension of `R` by the ratio of the derivatives, `τ(z, t) = R(v) t` and the extension of `h` to the closed square fixing the vertices, for either agent fully indifferent; that a map `(α(v), w)` works if and only if its speed ratio extends in this way, which is the closing parenthetical |
| Part II, Step 1 | `Energy.existsUnique_vLog_zero`, `Energy.existsUnique_vLin_zero`, `Characterisation.existsUnique_vLog_eq_zero_iff`, `Characterisation.existsUnique_vLin_eq_zero_iff`, `Characterisation.zeroSet_vLog_eq_empty_iff`, `Characterisation.zeroSet_vLin_eq_empty_iff` | as stated | |
| Part II, Steps 2 and 3 | `Energy.fderiv_fieldLog_eq_jacLog`, `Energy.fderiv_fieldLin_eq_jacLin`, `Energy.dLog_mul_dLin_pos`, `Energy.det_jacLog_mul_det_jacLin_pos` | as stated | "saddle"/"centre" as the sign of the determinant |
| Part II, Step 4 | `Energy.conserved_fieldLog`, `Energy.conserved_fieldLin`, `Energy.strictConvexOn_gLog`, `Energy.strictConvexOn_hLin`, `Energy.isEquivalent_gLog_atTop`, `Energy.isEquivalent_gLog_atBot`, `Energy.centre_case`, `Energy.saddle_case`, `Energy.centre_case_lin`, `Energy.saddle_case_lin` | in part | conservation, convexity, coercivity, unique critical point, compact convex sublevel sets, "exactly two points" as stated; "orbits coincide with level curves", "global centre", the four separatrix branches and their corners not checked (not needed) |
| Part II, Step 5 | `exists_energyMatch`, `Energy.exists_isEnergyMatch`, `Energy.IsEnergyMatch.ratio_zero`, `Energy.exists_energyHomeomorph`, `topEquiv_of_match`, `OrbitEquivalence.matchEquiv_spec`, `thm_3_1_equiv_spec` | in part | the homeomorphism, level sets to level sets, the limit `√(|g″|/|h″|)` of the speed ratio, `τ`, the conjugacy and the extension to the closed square as stated; the conjugacy by a different argument (uniqueness of solutions); the quadrant-by-quadrant description and "separatrices map to separatrices" not checked |
| Part III | `thm_3_1_characterisations`, `Characterisation.rowDominates_two_one_iff`, `Characterisation.condP_iff_exists_weaklyDominant` | as stated | |

## What is not checked, and why

* **Interpretation and literature**: Sections 1.1, 1.2, the end of Section 2.5, the Conclusion's
  discussion; "the continuous-time limit of Bayesian updating"; "`exp((Ay)_i)` is not the
  likelihood kernel of a sampling model"; Weinstein's characterisation; the Folk Theorem
  (cited); Akin's theorem in general; the Markus-Neumann footnote.
* **Global orbit structure**: closed orbits around a centre, the separatrices of a saddle and
  their corners, "orbits coincide with level curves" (Step 4 of Part II; bullets 1 and 2 of
  Section 3.4; Corollary 3.1's "the interior saddle is preserved"; the captions of Figures 1 to
  3 where they speak of level sets and separatrices). Theorem 3.1 does not need them in the
  proof used here. What is checked instead: conservation of both Hamiltonians, convexity and
  coercivity of the energies, the linearisation at rest points, and for the unbiased zero-sum
  family the full orbit structure of the log-linear flow (circles, least period).
* **Remark 3.1** (global cross-section, parallelisability): needs continuity of a hitting time.
* **Area preservation** (Section 3.4): Mathlib has no Liouville theorem. The divergence is
  checked to be zero, and the consequence drawn from area preservation (no asymptotically
  stable rest point) is proved from conservation of `H`.
* **Index of equilibria** (Section 3.2): no index theory in Mathlib; not used.
* **"Generically", "measure zero"** in Remark 3.2. (The measure-zero statement of Remark 2.1 is
  proved.)
* **Corollary 3.2, linear period**: only orbits through `(r, 0)`; no formula.
* **Remark 2.2**: the general claims about the multinomial coefficient beyond the Prisoner's
  Dilemma example and the boundary orientations; non-linear centres.
* **Structural instability** (Section 3.4), **`N > 2` agents** (Section 3.4), figures as
  drawings.
* Definition 3.1 and the flows are formalised for two actions per agent, the case Section 3
  uses.

## Reviews

`review/REVIEW_Sections_1_2.md` and `review/REVIEW_Section_3_Appendix_A.md` compare every
statement and the definitions of `Defs.lean` with the paper, statement by statement (as stated /
stronger / weaker / mismatch / not found). They were written against an earlier version of the
paper: their page numbers and quotations are from that version, the problems they list have
since been corrected in the paper, and some theorems have been renamed (each report ends with a
list of the renames). They occasionally refer to the plan of the work, which is not included.

# What the formalisation adds

The table in `README.md` says which statements of the paper are proved. This file collects what
the formalisation shows beyond them: that the hypotheses of the paper cannot be dropped, the
exact conditions behind some remarks, places where a different proof was used, and one open
question. Lean names are in the namespace `DominanceInversion`; each is checked by `Audit.lean`.

## 1. The hypotheses cannot be dropped

Each counterexample below is a Lean theorem.

* **Proposition 2.3 needs `m ≥ 2`.** With one opponent action the open simplex is the point
  `y = 1`, `ln y = 0`, and the fitness difference is `0` (`prop_2_3_fails_one_action`; an
  interior trajectory along which `ln(x₁/x₂)` is constant: `prop_2_3_fails_one_action_trajectory`).
  Given a row dominance, the inequality holds on the whole open simplex if and only if `m ≥ 2`
  (`prop_2_3_iff`).
* **Corollary 2.2 needs `n ≥ 2` and `m ≥ 2`.** With one strategy the hypothesis is vacuous and
  `x_i ≡ 1` (`cor_2_2_fails_one_strategy`); with one opponent action nothing is eliminated
  (`cor_2_2_needs_two_actions`).
* **Corollary 3.2 needs `μ_A ≠ 0`.** In the unbiased zero-sum family `μ_A = (R_A − S_A)/2`
  (`cor_3_2_mu_A`). For `A = [[1, 1], [1, 1]]`, `B = −Aᵀ`, both fields vanish identically and
  every point is a rest point (`cor_3_2_degenerate`).
* **Proposition 3.1 needs "continuous".** Exchanging the two boundary values gives another
  bijective extension (`prop_3_1_not_unique`); the continuous extension is unique
  (`prop_3_1`).
* **Corollary 2.1 holds also for `m = 1`** (`cor_2_1_one`), so its hypothesis `m ≥ 2` is not
  needed. **Proposition 2.2 presupposes `m ≥ 1`**: for `m = 0` condition (iii) holds and (ii)
  fails (`prop_2_2_no_actions`, `prop_2_2_holds_iff`).

## 2. Definition 3.1 is directional

The extension `h̄` is only required to be continuous, so the relation need not be symmetric. In
log-odds coordinates there are two flows of continuous fields, `φ` and `ψ`, with `φ` equivalent
to `ψ` but `ψ` not equivalent to `φ`; the extension collapses a segment of a boundary face to a
point (`Symmetry.definition_3_1_not_symmetric`). These flows do not come from a game.

For the games of the paper the direction does not matter: Theorem 3.1 holds with the two flows
exchanged (`thm_3_1_rev`, `no_equiv_strict_rev`, `no_equiv_half_rev`). On `ℰ` the constructed
`h̄` is a homeomorphism of the closed square and every `τ(z, ·)` is onto `ℝ`
(`thm_3_1_equiv_spec`), and under these two conditions the relation is symmetric
(`Symmetry.topologicallyEquivalent_symm_of_injective`).

The orbit condition of Definition 3.1 follows from the condition on `τ` when the two systems are
flows (`Symmetry.orbit_eq_of_flow`).

## 3. Step 0: why the speed ratio matters

For a fully indifferent agent A, a map of the form `h(v, w) = (α(v), w)` gives an equivalence if
and only if the speed ratio `b_Log(v) / b_Lin(α(v))` extends to a continuous, strictly positive
function on `ℝ` (`OrbitEquivalence.exists_prod_equiv_indiffA_iff`). An increasing homeomorphism
that only carries one rest line to the other can fail this: with B the Stag Hunt agent
`(5, 0, 3, 3)` and `α(v) = c_Lin + (v − c_Log)³`, no equivalence has first component `α`
(`Sufficiency.step0_distinct_restLines_not_skew`; the same phenomenon with coincident rest lines:
`OrbitEquivalence.step0_cube_not_skew`). The translation `α(v) = v + c_Lin − c_Log` of Step 0 has
the property (`Sufficiency.step0_speedRatio`) and gives an equivalence
(`Sufficiency.step0_translation_A`, `Sufficiency.step0_translation_B`). The two rest lines coincide if and only if the opponent
has `Δ₀ = −Δ₁` (`Sufficiency.step0_restLines_A`); otherwise no equivalence fixes the frozen
coordinate (`Sufficiency.step0_not_fixed_A`), and when they coincide the identity works
(`Sufficiency.step0Game_identity`).

## 4. Weak dominance (after Corollary 2.2)

With `f_i − f_j = Σ_k (A_ik − A_jk) ln y_k`, a sum over the columns where the dominance is
strict:

* if some strict column has `y_k → 0`, the gap tends to `−∞`
  (`NecessityHalf.logFit_gap_tendsto_atBot`);
* with exactly one strict column `k₀`, the gap tends to `0` if and only if `y_k₀ → 1`
  (`NecessityHalf.logFit_gap_tendsto_zero_iff`);
* with two or more strict columns, `f_i − f_j ≤ −2 ln 2 · δ` on the whole open simplex, `δ` the
  smallest strict margin (`NecessityHalf.logFit_gap_le_of_two_strict`), and the weakly dominant
  strategy is eliminated along every interior trajectory
  (`weak_dominance_two_strict_eliminated`);
* the stalling orbits exist: for `Δ₀ᴬ = 0 < Δ₁ᴬ`, `Δ₁ᴮ < 0` the share of the weakly dominant
  strategy converges to a limit in `(0, 1)` along every orbit (`weak_dominance_stalls`,
  `weak_dominance_stalls_simplex`, `weak_dominance_stalls_example`).

## 5. Fully indifferent agents

An agent with `Δ₀ = Δ₁ = 0` is in `ℰ` and in none of the three classes of Corollary 3.1, under
any relabelling (`Characterisation.exists_not_inD_indifferent_outside_classes`); the exact
description of `ℰ` is `Characterisation.not_inD_iff`. With A fully indifferent and B
`(1, 0, 0, 1)`, every point of a line is a rest point and the Jacobian there is nilpotent
(`Hessian.degenerate_rest_points`). At a rest point of the log-linear flow the eigenvalues of the
linearisation are real of opposite sign, or purely imaginary, or some agent is fully indifferent
(`Game.rest_point_linearisation_trichotomy`). The log-linear velocity is unbounded if and only if
the agent is not fully indifferent (`vLog_unbounded_iff`). The step "requires
`y₁ ln y₁ + y₂ ln y₂ = 0`" in the third Hessian bullet needs `(Δ₀, Δ₁) ≠ 0`
(`entropy_condition_not_required`, `entropy_condition_of_singular`).

## 6. Remark 2.2: boundary orientations

If both boundary incentives are non-zero, adding any constant to the fitness leaves the sign of
the velocity near both ends unchanged (`remark_2_2_boundary_orientation_intact`,
`Multinomial.vLog_add_const_sign_eventually`). If one is zero it can change it: for
`A = [[1, 0], [1, 1]]` (`Δ₀ = 0 < Δ₁ = 1`), `f₁ − f₂ = −ln y₂ > 0` on the interior under
eq. (5), while with the multinomial coefficients restored `f₁ − f₂ = −ln y₂ − ln 2 < 0` for
`y₂ > 1/2` (`remark_2_2_boundary_orientation_changes`).

## 7. Appendix A, Part I: signs of limits

The four displays hold as signs of limits in `[−∞, ∞]` (`appA_display_sign_of_limit`,
`appA_display_sign_of_limit_ereal`). As limits of signs they fail when the relevant differential
is zero and the other is not (`appA_display_vLog_atTop_limit_of_sign_fails` and its companions;
exact conditions `appA_display_vLog_atTop_iff` and companions). The boundary orientations of the
two flows agree if and only if `Δ₀` and `Δ₁` have opposite signs or both vanish
(`appA_boundary_orientations_agree_iff`).

## 8. Smaller points

* Main branch of Part I: the bound on the change of logit is `|Δ₀ᴮ| e^{−v₀}/c`, uniform in the
  initial `w₀` but not over all initial states (`NecessityStrict.snd_log_converges`,
  `NecessityStrict.not_uniform_snd_log_displacement`).
* Case `Δ₁ᴮ = 0 = Δ₀ᴮ`: the forward limit points fill the face `F₁` without its two vertices
  (`NecessityHalf.iUnion_log_limitSet_of_B_zero`).
* Step 5: the limit `√(|g″_A(w*_Log)| / |h″_A(w*_Lin)|)` of the speed ratio is correct
  (`Energy.IsEnergyMatch.ratio_zero`, `Energy.IsEnergyMatch.tendsto`).
* Section 3.3: the bias term `2η s̃(w)` has constant sign, as the paper says
  (`Payoffs.η_neg_of_PD`, `bias_term_pos_of_PD`).
* The invariance of the simplex under the replicator equation is proved with one more step than
  the computation `Σ ẋ_i = 0` (`replicator_sum_invariant`, `replicator_openSimplex_invariant`).
* Part III: when exactly one differential vanishes, the velocity has no interior zero
  (`Characterisation.vLog_ne_zero_of_condP`). Under the non-strict reading of "weakly dominates"
  (`≥` alone), a fully indifferent agent would have a weakly dominant strategy
  (`Representability.indifferent_nonstrict_dominant`,
  `Characterisation.condP_iff_weaklyDominantLe_not_indifferent`), which is why the paper fixes
  the sense of Section 2.4.

## 9. Different proofs

* The stalling case of the limit corridors uses a shorter argument than the excursion count.
* `ℰ ⇒` equivalent uses the product of the two energy-matching maps and the uniqueness of
  solutions, without the global orbit structure of Step 4.
* "No interior rest point can be asymptotically stable" is proved from the conservation of `H`,
  not from the preservation of area.
* The measure-zero statement of Remark 2.1 is proved through the dimension of the image of a
  smooth map.

## 10. Open question

Conjugacy (`τ(z, t) = t`) fails for the unbiased zero-sum family with `μ_A ≠ 0`, in either
direction (`zeroSum_no_conjugacy`, `zeroSum_no_conjugacy_rev`, `zeroSum_no_conjugacy_equiv`),
and holds trivially when both agents are fully indifferent (`indifferent_conjugacy`). Whether a
conjugacy exists for the saddle games of `ℰ` (Stag Hunt, Chicken) is not decided here.

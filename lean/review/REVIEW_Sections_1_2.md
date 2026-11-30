# Fidelity review: Sections 1 and 2 of the paper (pp. 2-14)

Paper: "Bayesian Replicator Dynamics and the Inversion of Strict Dominance in Bimatrix Games",
in an earlier version (48 pp.). Lean: library `DominanceInversion`, files
`Defs.lean` (simplices, replicator equation, gauge, representability, dominance), `Replicator.lean`,
`Inversion.lean`, `Multinomial.lean`, `Stiemke.lean`, `Gauge.lean`, `Representability.lean`
(without Proposition 3.2), and the weak-dominance results of `NecessityHalf.lean`.

Method. For each printed claim I read the statement and enough of its proof, and the Lean
statement with every definition it unfolds to. Statements were elaborated with `#check` and
`#print axioms` in `lean/scratch/review_s2/Check.lean`; two probes are in
`lean/scratch/review_s2/Probe.lean` (both compile). Proofs were not reviewed. Every theorem
listed below depends only on `propext`, `Classical.choice`, `Quot.sound`.

## Summary

46 printed claims or groups of claims, in the order of the paper:

| Verdict | Count |
|---|---|
| as stated | 29 |
| stronger | 4 |
| weaker | 8 (3 of them are justified corrections of printed statements that are false) |
| refuted (the Lean proves the printed sentence false and states a correction) | 2 |
| mismatch | 0 |
| not found | 3 |

No Lean statement claims more than it proves. Problems, most important first:

1. **Two errors in the paper are confirmed, and both counterexamples are fair.**
   (a) Proposition 2.3 (p. 12) is false for `m = 1`; the minimal correction `m ≥ 2` is proved
   necessary (`prop_2_3_iff`). (b) The paragraph after Corollary 2.2 (p. 12) states the
   mechanism the wrong way round. Under (5) the gap goes to `−∞`, not to `0`, when the opponent
   concentrates on the non-strict columns. "The uniform rate only applies to strict dominance"
   is also false: with two strict columns the rate persists and the weakly dominant strategy
   is eliminated (`weak_dominance_two_strict_eliminated`).
2. **The project's naming rule is broken.** Rule 2 of the common brief reads "A statement that
   holds only under an extra hypothesis is never given the name of the paper's result". Yet
   `prop_2_3` (extra `m ≥ 2`), `cor_2_2` (extra `n ≥ 2`) and `cor_2_2_univ` carry the printed
   numbers. Their docstrings are honest ("with `m ≥ 2`", "with `n ≥ 2`"), but the names are
   not. Either rename them or record the exception in the README.
3. **Two "fails as printed" results should not be listed as errors in the paper.** For
   `m = 0` (`prop_2_2_fails_of_isEmpty`, `prop_2_2_counterexample`,
   `prop_2_2_counterexample_of_isEmpty`) the opponent has no actions, `𝓢₀ = ∅`, and there is no
   game and no dynamics. That is a formal boundary convention, not an error, and the docstrings
   ("Proposition 2.2 as printed fails") overstate it. For `n = 1` in Corollary 2.2
   (`cor_2_2_fails_one_strategy`) the counterexample is valid but rests on a vacuous hypothesis
   ("strictly dominates every other strategy" when there is no other strategy). Report it as a
   one-word fix ("`n, m ≥ 2`"), not as a substantive error.
4. **Process references remain in docstrings.** `NecessityHalf.lean` says "Item D4", a plan
   item code, in six places (lines 44, 574, 608, 807, 842, 881). This breaks rule 4 of the
   brief, and the docstrings should cite "the paragraph after Corollary 2.2 (p. 12)" instead.
5. **A new inaccuracy, found while comparing (not in the Lean).** Remark 2.2 (p. 13) says the
   multinomial constant "leaves the boundary orientations intact". That fails when one boundary
   incentive vanishes, which is exactly the weakly dominant case the remark goes on to discuss.
   Details are under "Not formalised".
6. **Minor points.** `IsCoupledSolution` on a degenerate time set is trivially satisfied.
   `Gauge.posterior_gauge` relies on `x / 0 = 0` when `x = 0`. `prod_le_inv_card_pow` is proved
   only on the open simplex. `weak_dominance_two_strict_eliminated` does not state `x_i → 0`.
   `cor_2_2_univ` has no existence theorem beyond `2 × 2`. Remark 2.2's centres are checked
   only for the linearisation. Remark 2.1's "for `n ≥ 3`" is checked only for `n = 3`. The
   section "Issues to fix" has details.

## Definitions (`Defs.lean`), clause by clause

| Definition | Paper | Verdict and reasons |
|---|---|---|
| `closedSimplex ι`, `openSimplex ι` | `𝓢ₙ = {x ∈ ℝⁿ_{≥0} : Σ xᵢ = 1}`, `𝓢°ₙ` = relative interior, all `xᵢ > 0` (Section 1, p. 2) | As stated. For an empty index type both are empty (the sum is `0`), which is the right convention. |
| `replicatorField f x i = x i * (f i − Σ_j x j * f j)` | eq. (1), `f̄ = Σ_j x_j f_j` (p. 3) | As stated. `f̄` is not normalised by `Σ x_j`, as in the paper. |
| `linFit A y = A *ᵥ y` | eq. (4), `f_i^A = (Ay)_i` (p. 5) | As stated. |
| `logFit A y i = Σ_k A i k * Real.log (y k)` | eq. (5) (p. 6) | As stated on `y > 0`. With Mathlib's `Real.log 0 = 0` the value off the open simplex is meaningless, but every theorem reviewed restricts `y` to the open simplex. The exceptions are a few purely algebraic identities (`logFit_gauge`, `logFit_add_const`), which are harmless. |
| `IsCoupledSolution fA fB s x y` | eq. (3) (p. 4), "interior trajectory" | As stated. Three clauses: `x t, y t` in the open simplices for `t ∈ s`, and both derivatives taken within `s` (right derivative at `0` for `s = Ici 0`). One caveat: for a time set with isolated points the derivative clauses are empty. A probe shows that every interior pair is an `IsLogSolution` on `s = {0}`. No theorem in scope draws a global conclusion from an arbitrary `s` (the global ones use `Ici 0` or `univ`), so nothing is overclaimed. |
| `IsLinSolution A B`, with `B : Matrix κ ι ℝ` | Section 2.1 (p. 6): `B ∈ ℝ^{m×n}` "written from B's perspective", `f^B = Bx` | As stated; the convention matches. |
| `IsLogSolution A B` | eq. (6) "and likewise for B": `f^B_j = (B ln x)_j` | As stated. |
| `gauge A c i k = A i k + c k` | `A ↦ A + 𝟏ₙcᵀ`, `c ∈ ℝᵐ` (Section 2.3, p. 6) | As stated. `B ↦ B + 𝟏ₘdᵀ` is `gauge B d`, `d : ι → ℝ`. |
| `IsLogProbRow r := ∃ p ∈ openSimplex κ, ∀ k, r k = log (p k)` | "the entrywise logarithm of a probability vector" | As stated, and the strictly positive reading is the only correct one. A real row cannot be `log 0 = −∞`. With Mathlib's `log 0 = 0`, a closed-simplex reading would be wrong: `Probe.lean` checks that `[[0,0,0],[0,−ln 2,−ln 2]]`, whose row 0 dominates row 1 entrywise (strictly in two columns), would become "representable" (rows = `log(1,0,0)`, `log(0,½,½)`), contradicting Proposition 2.1. |
| `ConvRepresentable A := ∃ c, ∀ i, IsLogProbRow (gauge A c i)` | Section 2.4, Prop. 2.1, Prop. 2.2 (i): "some gauge representative `A + 𝟏cᵀ` has every row equal to the entrywise logarithm of a probability vector" | As stated, clause by clause. |
| `expMat` | `M = exp(A)` entrywise | As stated. |
| `RowDominates A i j` | "`A_ik ≥ A_jk` for all `k`, with at least one strict inequality" (Props. 2.1, 2.3) | As stated. The strict entry forces `i ≠ j` and `m ≥ 1`. |
| `MixedDominates M p q` | "`p` weakly dominates `q` in `M` if `pᵀM ≥ qᵀM` entrywise, with at least one strict inequality" (p. 9) | As stated. It is defined for all vectors; membership of the simplex is imposed by `NoMixedDominance`. |
| `NoMixedDominance M` | Prop. 2.2 (iii) "no mixed strategy of the agent weakly dominates another in `M`" | As stated (`p, q ∈ 𝓢ₙ`). `p = q` is excluded automatically by the strict entry. |
| `Equalises M β` | Prop. 2.2 (ii) "`(Mβ)_i = (Mβ)_j` for all `i, j`" | As stated. `β ∈ 𝓢°ₘ` is imposed in the statements. |
| `StrictlyDominant A i := ∀ j ≠ i, ∀ k, A j k < A i k` | Cor. 2.2 "`A_ik > A_jk` for all `j ≠ i` and all `k`" | As stated. It is vacuous for `n = 1`, which is the source of `cor_2_2_fails_one_strategy`. |

Hidden hypotheses: the `variable` lines in the reviewed files introduce only types and
`Fintype` instances. Instance hypotheses that matter appear in the signatures and are announced
by name or docstring: `[Nonempty κ]` in `prop_2_2_of_nonempty` and `cor_2_1` ("for `m ≥ 1`"),
and `[Nonempty ι]` in `Gauge.gauge_nonneg_iff` ("for at least one row"). Others are harmless
(`[DecidableEq ι]` in `rowDominates_iff_mixedDominates_single`; an unused `[Fintype ι]` in
`prop_2_3_iff`).

Mathlib conventions: no statement in scope is true only because of `log 0 = 0`, `x / 0 = 0`,
`rpow` of a non-positive base, empty sums or products, empty types or `Finset.sup'`. Every
`log`/`rpow` statement that matters assumes `y > 0` or `y ∈ 𝓢°`. `sup'` is guarded by
`[Nonempty ι]`. The empty-type cases are handled explicitly (`prop_2_2_rows_empty`, the `m = 0`
branch of `remark_2_1_null`). One borderline case is `Gauge.posterior_gauge`: it has no
hypothesis on `x`, so for `x = 0` both sides are `0 / 0 = 0`. It is genuinely true for `x` in the
simplex (denominator `> 0`), which is the paper's case.

## Statement by statement

Lean files are abbreviated: R = `Replicator.lean`, I = `Inversion.lean`, G = `Gauge.lean`,
S = `Stiemke.lean`, Rep = `Representability.lean`, Mu = `Multinomial.lean`,
NH = `NecessityHalf.lean`, D = `Defs.lean`.

### Section 1 (pp. 2-4)

| # | Paper | Lean | Verdict | Reasons |
|---|---|---|---|---|
| 1 | `𝓢ₙ`, `𝓢°ₙ` (p. 2) | `closedSimplex`, `openSimplex` (D) | as stated | See Definitions. |
| 2 | eq. (1) (p. 3) | `replicatorField` (D) | as stated | |
| 3 | p. 3: "`Σ ẋᵢ = Σ xᵢfᵢ − (Σ xᵢ) f̄ = f̄ − f̄ = 0`" | `replicator_sum_eq_zero`, `Replicator.sum_replicatorField` (R) | as stated | The algebra on the hyperplane `Σ xᵢ = 1`, plus the identity off it. |
| 4 | p. 3: "the simplex is an invariant set under the dynamics" | `replicator_sum_invariant`, `replicator_pos_invariant`, `replicator_nonneg_invariant`, `replicator_openSimplex_invariant`, `replicator_closedSimplex_invariant`, the `_Ici` versions, `linear_openSimplex_invariant` (R) | weaker | Forward time only, on `[0, T)`, with the added hypothesis that the fitness `t ↦ f t` is continuous along the solution (DEVIATION note, with a valid reason). The time-dependent fitness is more general than `f(x)`. Backward invariance is not stated. Neither loss matters for the paper. For the linear model the continuity is proved (`linear_openSimplex_invariant`). |
| 5 | eq. (2) (p. 3) | `hasDerivWithinAt_log_replicator`, `IsCoupledSolution.hasDerivWithinAt_log_x/_y`, `_log_ratio_x/_y` (R) | as stated | `xᵢ(t) > 0` is assumed, as "dividing by `xᵢ`" requires. |
| 6 | eq. (3) (p. 4), "interior trajectory" | `IsCoupledSolution` (D) | as stated | See the caveat on degenerate time sets. |

### Sections 2.1-2.3 (pp. 5-7)

| # | Paper | Lean | Verdict | Reasons |
|---|---|---|---|---|
| 7 | eq. (4); bimatrix equations; `B ∈ ℝ^{m×n}` "written from B's perspective" (pp. 5-6) | `linFit`, `IsLinSolution` (D); `exists_linSolution`, `linSolution_unique` (I) | as stated | |
| 8 | eq. (5) | `logFit` (D) | as stated | Only on `y > 0`. |
| 9 | eq. (6) "and likewise for B" | `IsLogSolution` (D) | as stated | |
| 10 | Section 2.3 (pp. 6-7): invariance under `A ↦ A + 𝟏ₙcᵀ`, `B ↦ B + 𝟏ₘdᵀ`; common term cancels; under (5) the common term is `cᵀ ln y` | `Gauge.linFit_gauge`, `logFit_gauge`, `excessFitness_add_const`, `replicatorField_add_const`, `replicatorField_linFit_gauge`, `replicatorField_logFit_gauge`, `isCoupledSolution_congr`, `isLinSolution_gauge_iff`, `isLogSolution_gauge_iff` (G) | as stated | Field identities hold on the hyperplane. The trajectory statements say both models have the same interior trajectories on any time set. |

### Section 2.4 before Proposition 2.1 (pp. 7-8), footnote 5

| # | Paper | Lean | Verdict | Reasons |
|---|---|---|---|---|
| 11 | p. 7: `f_i = Σ A_ik ln y_k = ln Π y_k^{A_ik} = ln l_i(y)` | `Gauge.lik`, `logFit_eq_log_lik` (G) | as stated | `y > 0`; real powers. |
| 12 | p. 7-8: the gauge multiplies every `l_i` by `Π y_k^{c_k}`, "which cancels in the Bayesian posterior"; ratios `l_i/l_j` gauge invariant | `lik_gauge`, `posterior_gauge`, `lik_gauge_div` (G) | as stated | See the note on `x / 0` above. |
| 13 | p. 8: "choosing `c_k ≥ max_i(−A_ik)` gives a gauge-equivalent matrix with every entry non-negative" | `gauge_nonneg_of_le`, `gauge_nonneg_iff`, `exists_gauge_nonneg` (G) | stronger | `gauge_nonneg_iff` gives the converse as well, for `n ≥ 1`. |
| 14 | p. 8: "Each bimatrix game ... has a representative in which every row is a pseudo-count vector" | `exists_gauge_nonneg_bimatrix` (G) | as stated | |
| 15 | p. 8: rows cannot be normalised "without altering the dynamics, since rescaling a single row (`fᵢ ↦ λᵢfᵢ`) changes relative fitness differences" | `linFit_scaleRows`, `logFit_scaleRows`, `pd_scaleRows_changes_lin/_log`, `pd_rowNormalise_changes_field_lin/_log` (G) | weaker | Shown on the Prisoner's Dilemma of footnote 5 at `x = y = (½, ½)`, in both models. That is enough for "cannot in general". (In general the claim has trivial exceptions, e.g. a matrix whose rows already sum to `1`.) |
| 16 | footnote 5 (p. 8): profiles `(1,0)`, `(5/6,1/6)`, `(13/23,10/23)`, `(15/26,11/26)`; "the dynamics for these two examples are identical"; `(1,0) ≠ (13/23,10/23)` | `pd_rowNormalise`, `pd_shift`, `pd_shift_rowNormalise`, `pd_profiles_differ`, `pd_shift_same_field_lin/_log`, `pd_shift_same_solutions_lin/_log` (G) | as stated | "These two examples" is correctly read as the original and the shifted matrices, which have the same field and the same trajectories against any `B`. |
| 17 | p. 8: `A_ik = ln p_i(k)` makes `(Ay)_i = Σ y_k ln p_i(k)`; "conventional Bayesian representation", modulo the gauge | `linFit_logProb`, `convRepresentable_iff_expectedLogLik`, `convRepresentable_iff_expectedLogLik_common` (G) | as stated | The second shows the definition is robust if "modulo the gauge" is read as an arbitrary common term `g(y)`. |
| 18 | p. 8: `exp((Ay)_i)` "is not the likelihood kernel of a sampling model over opponent actions, whatever pseudo-counts are chosen" | none | not found | This could be made precise: no `a` gives `exp((Ay)_i) ∝ Π_k y_k^{a_k}` on `𝓢°ₘ` unless row `i` is constant. |
| 19 | p. 7: "The log-linear replicator is then the continuous-time limit of Bayesian updating over the strategy set with likelihoods `l_i`" | none | not found | A limit statement (discrete Bayes steps with exponent `Δt` → eq. (6)); not formalised. |

### Propositions 2.1, 2.2, Corollary 2.1, Remark 2.1 (pp. 8-11)

| # | Paper | Lean | Verdict | Reasons |
|---|---|---|---|---|
| 20 | **Proposition 2.1** (p. 8), with its "equivalently" clause | `prop_2_1` (Rep) | as stated | The first conjunct is `¬ ConvRepresentable A`. The second is the "equivalently" clause: no `c` and strictly positive `p_i` with `((A + 𝟏cᵀ)y)_i = Σ_k y_k ln p_i(k)` for all `i` and all `y ∈ 𝓢ₘ`. The quote is accurate. No `Fintype ι` is needed. |
| 21 | **Proposition 2.2** (p. 9), (i) ⇔ (ii) ⇔ (iii) | `prop_2_2_of_nonempty` (Rep), `[Nonempty κ]` | as stated | `List.TFAE` of exactly the three printed conditions. The `m ≥ 1` hypothesis is implicit in any reading of the paper (see the section on counterexamples). Also `prop_2_2_holds_iff` (holds for all `A` iff `m ≥ 1`) and `prop_2_2_rows_empty` (`n = 0`). |
| 22 | Stiemke's lemma as quoted in the proof of Prop. 2.2 (p. 9) | `stiemke`, `stiemke_iff`, `Stiemke.not_both`, `Stiemke.first_or_second` (S) | as stated | `Xor` of the two alternatives, for any finite index types (empty ones included, where it is still true). |
| 23 | Proof of Props. 2.1, 2.2: (i) iff some `u > 0` solves `Mu = 𝟏`; (i) ⇔ (ii) by `β = u/Σu`, `u = β/t`; (ii) ⇔ (iii) via `K = [M, −𝟏]`, the split `λ = λ⁺ − λ⁻`, `pᵀM ≥ (b/a) qᵀM ≥ qᵀM`; conversely `λ = p − q` | `convRepresentable_iff_exists_pos_solution`, `conv_to_equalises`, `equalises_to_conv`, `equalises_iff_first`, `not_noMixedDominance_of_second`, `second_of_mixedDominates` (Rep) | as stated | Each step matches the printed proof. |
| 24 | p. 10: "Proposition 2.1 is the case of pure `p` and `q`: the exponential is strictly increasing, so it preserves entrywise dominance between two rows" | `rowDominates_expMat_iff`, `rowDominates_iff_mixedDominates_single`, `prop_2_1_of_prop_2_2` (Rep) | as stated | |
| 25 | p. 10: Jensen: "`pᵀM ≥ exp(pᵀA) ≥ M_j.` entrywise, with the strict entry preserved, so (iii) fails" | `exp_vecMul_le_vecMul_expMat`, `mixedDominates_expMat_of_vecMul`, `not_noMixedDominance_of_vecMul`, `not_convRepresentable_of_vecMul` (Rep) | as stated | |
| 26 | **Corollary 2.1** (p. 10), `n = 2`, `m ≥ 2`, both "that is" clauses | `cor_2_1` (`m ≥ 1`), `cor_2_1_printed` (`m ≥ 2`), `cor_2_1_one`, `cor_2_1_fails_of_isEmpty`, `noMixedDominance_two_iff`, `noRowDominance_two_iff` (Rep) | stronger (`cor_2_1`); as stated (`cor_2_1_printed`) | Row `A₁.` is index `0`. Pure "weakly dominates" is `RowDominates` (p. 9). The printed `m ≥ 2` is not needed: `m = 1` works. `m = 0` fails, but it is outside the printed hypothesis, so it is not a counterexample to the printed statement. |
| 27 | Remark 2.1 (p. 11): "Representability puts `𝟏` in the column space of `M`, so ... `[M, 𝟏]` has rank at most `m`" | `one_mem_range_of_convRepresentable`, `rank_fromCols_one_le` (Rep) | as stated | |
| 28 | Remark 2.1 (p. 11): for `n > m` the representable matrices are Lebesgue-null; "almost every game in which the agent has more strategies than its opponent is ... non-representable" | `remark_2_1_null` (Rep) | as stated | The conclusion is proved by another route: the image of a smooth map from dimension `m + n(m − 1) < nm`, via `dimH`. The "polynomial condition" and diffeomorphism argument of the paper is not formalised, but nothing depends on it. |
| 29 | Remark 2.1 example `A = [[0,2,1],[2,0,1],[1,1,1]]`: payoff 1 against uniform; no mixed dominance in `A`; even mixture earns `((1+e²)/2, (1+e²)/2, e)`; excess `(e−1)²/2 ≈ 1.48`; not representable by Prop. 2.2; `Mu = 𝟏` forces `u = (0,0,e⁻¹)` | `exA`, `remark_2_1_uniform`, `remark_2_1_noMixedDominance`, `remark_2_1_even_mixture`, `remark_2_1_excess`, `remark_2_1_excess_bounds`, `remark_2_1_mixedDominates`, `remark_2_1_unique_solution`, `remark_2_1_not_convRepresentable`, `remark_2_1_not_convRepresentable_direct`, `remark_2_1_example` (Rep) | as stated | `(e−1)²/2 ∈ (1.4762, 1.4763)` (true value 1.47625), consistent with "≈ 1.48". |
| 30 | Remark 2.1: "For `n ≥ 3` an agent can have no dominated strategy of any kind and still lack a conventional representation" | `remark_2_1_example` (Rep) | weaker | Only `n = m = 3`. For general `n ≥ 3` there is no existence statement. The null-set result does not give one, because it says nothing about the dominance-free matrices. |

### Section 2.5 (pp. 11-13)

| # | Paper | Lean | Verdict | Reasons |
|---|---|---|---|---|
| 31 | p. 11: "Under log-linear fitness this ordering is reversed: everywhere on the interior, and in every bimatrix game"; p. 13: "reverses pure-strategy dominance in every `n × m` bimatrix game" | `dominance_reversed` (I), with `m ≥ 2` | weaker (justified) | False for `m = 1`, for the same reason as Prop. 2.3. The DEVIATION note says so. |
| 32 | **Proposition 2.3** (p. 12): the identity, `< 0` for every `y ∈ 𝓢°ₘ`, and `d/dt ln(xᵢ/xⱼ) < 0` along every interior trajectory | `prop_2_3` (I), with `2 ≤ card κ`; `prop_2_3_fails_one_action`, `prop_2_3_fails_one_action_trajectory`, `prop_2_3_iff` | weaker (justified correction) | The printed statement is false for `m = 1` (fair, see below). The correction `m ≥ 2` is minimal (`prop_2_3_iff`). The trajectory clause is proved for every `B` and every time set `s`, with the derivative within `s`. "Loses probability share" is not stated as strict monotonicity of `xᵢ/xⱼ`; it follows on intervals from the derivative. |
| 33 | **Corollary 2.2** (p. 12): `x_i(t) → 0` along every interior trajectory, `m ≥ 2` | `cor_2_2` (I), with `n ≥ 2`, `m ≥ 2`, trajectories on `[0, ∞)`; `cor_2_2_univ`; `cor_2_2_fails_one_strategy`; `cor_2_2_needs_two_actions` | weaker (justified correction) | The printed statement is false for `n = 1` (valid but degenerate, see below). The correction `n ≥ 2` is minimal. `m ≥ 2` is shown necessary. Existence of the trajectories: `exists_logSolution`. |
| 34 | Proof of Cor. 2.2: "`Π_k y_k ≤ m^{−m}` on the simplex" | `prod_le_inv_card_pow`, `Inversion.sum_log_le` (I) | weaker | Proved on the open simplex only. The paper says "on the simplex"; it is used only on the interior. |
| 35 | Proof of Cor. 2.2: `f_i − f_j ≤ δ_j Σ ln y_k ≤ −δ_j m ln m`; "`ln(xᵢ/xⱼ)` decreases at least linearly"; "`xᵢ/xⱼ → 0`" | `Inversion.fit_gap_le`, `cor_2_2_rate`, `cor_2_2_ratio` (I) | stronger | Any `0 ≤ δ ≤ min_k(A_ik − A_jk)`, with no strict-dominance hypothesis for the rate. The rate is explicit: `ln(xᵢ/xⱼ)(t) ≤ ln(xᵢ/xⱼ)(0) − δ m ln m · t`. |
| 36 | Footnote 6 (p. 12): log-coordinate velocities bounded by an affine function of the largest absolute log-probability, "so trajectories stay in the interior of the simplex in finite time" | `Inversion.abs_excess_logFit_le`, `exists_logSolution`, `logSolution_unique` (I) | as stated | In existence-and-uniqueness form, forward in time: from every interior start there is a unique interior trajectory on `[0, ∞)`. Two points are not stated. "No solution on `[0, T)` reaches the boundary" (uniqueness is only among trajectories on `[0, ∞)`) follows by continuity. Backward time is not covered. |
| 37 | p. 12: "The uniform rate only applies to strict dominance" | `NecessityHalf.logFit_gap_le_of_two_strict`, `weak_dominance_two_strict_eliminated` (NH) | refuted | With two strict columns of margin `≥ δ`, `f_i − f_j ≤ −2 ln 2 · δ` on all of `𝓢°ₘ`, and `xᵢ/xⱼ → 0` (hence `xᵢ → 0`). The uniform rate therefore holds beyond strict dominance. |
| 38 | p. 12: "If the inequality `A_ik ≥ A_jk` is strict only in some columns, the fitness gap can vanish as the opponent concentrates on the others" | `NecessityHalf.logFit_gap_tendsto_atBot`, `NecessityHalf.logFit_gap_tendsto_zero_iff`, `NecessityHalf.gap_tendsto_zero_iff` (NH) | refuted | Under (5), `f_i − f_j ≤ (A_ik₀ − A_jk₀) ln y_k₀ → −∞` when the opponent's weight on a strict column goes to `0`. With a single strict column the gap tends to `0` iff `y_k₀ → 1`, i.e. iff the opponent concentrates on the strict column. The printed mechanism is the linear-fitness one. Fair: the paragraph is about (5), right after Cor. 2.2. |
| 39 | p. 12: "the ratio `xᵢ/xⱼ` may converge to a positive limit. Elimination cannot be extended to weakly dominant strategies (see two-action stalling orbits in Appendix A)" | `weak_dominance_stalls`, `weak_dominance_stalls_simplex`, `weak_dominance_stalls_example`, `NecessityHalf.rowDominates_of_half`, `NecessityHalf.exists_logSolution_univ` (NH) | stronger | "May" becomes "along every orbit", for every `2 × 2` game with `Δ₀ᴬ = 0 < Δ₁ᴬ` (Strategy 2 weakly, not strictly, dominant) and `Δ₁ᴮ < 0`. On the simplex: `x₂ → p ∈ (0,1)`, `x₂/x₁ → p/(1−p) > 0`, `y₁ → 0` (the opponent concentrates on the strict column, consistent with item 38). Not vacuous: the phase flow exists, and interior trajectories on `univ` exist (`exists_logSolution_univ`). |
| 40 | p. 13: "Entrywise row dominance is dominance against every pure opponent strategy and hence ... against every mixed strategy as well" | `linFit_le_of_rowDominates` (closed simplex, `≥`), `linFit_lt_of_rowDominates` (interior, `>`), `linFit_lt_of_strictlyDominant` (closed simplex, `>`) (I) | as stated | |

### Remark 2.2 (p. 13)

| # | Paper | Lean | Verdict | Reasons |
|---|---|---|---|---|
| 41 | The constant `ln(Nᵢ!/Π_k A_ik!)`, `Nᵢ = Σ_k A_ik` | `Multinomial.logCoeff`, `logCoeff_eq`, `logFitCoeff` (Mu) | as stated | For natural-number counts only. The remark's examples are integers; fractional pseudo-counts would need Gamma functions. |
| 42 | "Raising every payoff by the same amount leaves the dynamics under (5) unchanged, but it changes the coefficient" | `Multinomial.isLogSolution_add_const_iff`, `remark_2_2_shift` (Mu) | as stated | On the PD: `ln 6 → ln(253/35)`. |
| 43 | PD `(3,0,5,1)`: lead "smallest, about 1.91, when ... `y₁ = 2/3`"; coefficient "`ln 6 ≈ 1.79`"; "less than 1.91, so the inversion survives everywhere"; after `+20`: "about 1.98. This is more than 1.91" | `remark_2_2_lead`, `remark_2_2_coeff`, `remark_2_2_survives`, `remark_2_2_coeff_shifted` (Mu) | as stated | Minimum `3 ln 3 − 2 ln 2 ∈ (1.9095, 1.9096)` (true 1.90954), attained only at `2/3`. `ln 6 ∈ (1.7917, 1.7918)` (true 1.79176). `ln(253/35) ∈ (1.975, 1.979)` (true 1.97806). All round to the printed values. The coefficient ratio `46·45·44/(25·24·21) = 253/35` is correct. With the coefficient the lead stays `≥ ln(9/8) > 0`. Sign conventions match Prop. 2.3 (cooperation = index 0 is dominated). |
| 44 | "each agent gains two interior nullclines, and the symmetric game gains four interior rest points" | `remark_2_2_nullclines`, `remark_2_2_rest_points` (Mu) | as stated | The zeros are `a ∈ (0.56, 0.57)` and `b ∈ (0.76, 0.77)`, exactly the roots of `y²(1−y) = 35/253`. The rest-point set is exactly the four points; `ncard = 4`. The symmetric game is `B = A` from B's perspective. |
| 45 | "two saddles and two centres" | `remark_2_2_saddles_centres` (Mu) | weaker | Jacobian of the `(x₁, y₁)` field: `det < 0` at `(a,a)`, `(b,b)` (hyperbolic saddles); `det > 0` and trace `0` at `(a,b)`, `(b,a)`, i.e. linear centres only. That these are nonlinear centres (not foci) is not proved (DEVIATION note). It would follow from the decoupled log-odds structure, which the Hamiltonian file may already provide. |
| 46 | The general claims of Remark 2.2: the constant "leaves the boundary orientations intact but moves interior nullclines"; "if the coefficient favours the dominant strategy by more than this lead at some state, ... the inversion fails there. In a two-action game, this creates new interior nullclines" | none in general (only the PD example) | not found | The first claim is inaccurate in degenerate games; see "Not formalised". |

## Counterexamples to printed statements: are they fair?

| Counterexample | Printed statement | Fair? | Minimal correction? |
|---|---|---|---|
| `prop_2_3_fails_one_action`, `prop_2_3_fails_one_action_trajectory` (`m = 1`, `A = [[1],[0]]`, `B = 0`, constant trajectory on `univ`) | Proposition 2.3, p. 12 ("Let `A ∈ ℝ^{n×m}` ... for every `y ∈ 𝓢°ₘ`") | **Yes.** A one-action opponent is a legitimate, if trivial, `n × 1` game. `𝓢°₁ = {1}`, `ln y = 0`, so the gap is `0`, not `< 0`. The proof's "`ln y_k < 0` on the open simplex" is the step that fails. The paper itself excludes `m = 1` explicitly in Corollary 2.2, which shows that `m = 1` is otherwise within the scope of "`A ∈ ℝ^{n×m}`". Corollary 2.2's "with `m ≥ 2`" sits inside the corollary's hypothesis sentence, after Proposition 2.3 and its proof, so it cannot be read back into Proposition 2.3. The same correction applies to "in every `n × m` game" (p. 11) and "in every `n × m` bimatrix game" (p. 13). | **Yes.** Add `m ≥ 2`. `prop_2_3_iff`: given a row dominance (so `m ≥ 1`), the inequality holds on all of `𝓢°ₘ` iff `m ≥ 2`. |
| `cor_2_2_fails_one_strategy` (`n = 1`, `m = 2`, `A = 0`, `x ≡ (1)`) | Corollary 2.2, p. 12 | **Technically valid, degenerate.** With `n = 1`, "strictly dominates every other strategy" is vacuous and `x_i ≡ 1`. Under the standard definition a lone strategy is vacuously strictly dominant, so the printed statement is literally false. No reader would apply the corollary there, though. The proof's last step `(1 + Σ_{j≠i} xⱼ/xᵢ)^{−1} → 0` needs some `j ≠ i`. | **Yes.** `n ≥ 2` (equivalently: "with `n, m ≥ 2`"). Note that `x_i → 0` already follows from `xᵢ/xⱼ → 0` for a single `j` (`x_i ≤ x_i/x_j`). |
| `cor_2_2_needs_two_actions` (`m = 1`) | the printed hypothesis `m ≥ 2` of Corollary 2.2 | Not a counterexample to the paper: it shows the printed hypothesis is necessary. | n/a |
| `prop_2_2_fails_of_isEmpty`, `prop_2_2_counterexample` (`1 × 0` matrix), `prop_2_2_counterexample_of_isEmpty` (`m = 0`) | Proposition 2.2, p. 9 | **No.** With `m = 0` the opponent has no actions, `𝓢₀ = ∅`, `y ∈ 𝓢ₘ` is impossible and eq. (3) is meaningless. "Completely mixed opponent strategy `β ∈ 𝓢°ₘ`" presupposes `m ≥ 1`. This is a boundary convention of the formal setting (`Fin 0`), not an error in the paper. | `m ≥ 1` is the right formal hypothesis (`prop_2_2_holds_iff`). The docstrings and the README should call it a convention, not a failure "as printed". |
| `cor_2_1_fails_of_isEmpty` (`m = 0`) | none (Corollary 2.1 is printed with `m ≥ 2`) | Not a counterexample to the paper; it only bounds the Lean generalisation `cor_2_1` (`m ≥ 1`). | n/a |
| `logFit_gap_tendsto_atBot`, `logFit_gap_tendsto_zero_iff`, `weak_dominance_two_strict_eliminated` | paragraph after Corollary 2.2, p. 12 | **Yes.** The paragraph is about the log-linear fitness (5), directly after Corollary 2.2, and the formulas are exactly (5). | **Yes.** Suggested wording: "If the inequality is strict in only one column `k₀`, the fitness gap `(A_ik₀ − A_jk₀) ln y_k₀` vanishes as the opponent concentrates on that column, and the ratio may converge to a positive limit; with two or more strict columns the uniform rate persists." |

## Not formalised (for the README's list of unchecked claims)

Mathematical claims in Sections 1-2 with no Lean counterpart:

1. p. 7: "The log-linear replicator is then the continuous-time limit of Bayesian updating
   over the strategy set with likelihoods `l_i`".
2. p. 8: "`exp((Ay)_i)` ... is not the likelihood kernel of a sampling model over opponent
   actions, whatever pseudo-counts are chosen" (could be made precise, see item 18).
3. p. 8: the general claim that rows "cannot be normalised into probability distributions
   without altering the dynamics". It is checked on one example only, and it has trivial
   exceptions (rows already normalised).
4. p. 10: "The equivalence of (ii) and (iii) is the full-support case of Weinstein's
   characterisation of best-reply sets" (a literature claim).
5. Remark 2.1 (p. 11): the route "non-trivial polynomial condition on the entries of `M`" and
   "`A ↦ exp(A)` is a diffeomorphism onto the entrywise positive matrices". The conclusion is
   proved by another route. "For `n ≥ 3`" is checked only for `n = 3`.
6. Footnote 6 (p. 12): the backward-time half, and the statement for maximal solutions (as
   opposed to existence and uniqueness on `[0, ∞)`).
7. Remark 2.2 (p. 13): the general claims "Such a constant leaves the boundary orientations
   intact but moves interior nullclines" and "In a two-action game, this creates new interior
   nullclines" (only the PD example is checked); "two centres" for the nonlinear flow.
8. Section 1 (p. 3): backward invariance of the simplex. Sections 1.1, 1.2 and the end of
   Section 2.5 (pp. 13-14) are interpretation and literature (Imhof's condition, the
   Mertikopoulos-Viossat results), with no precise statement to check.

**Inaccuracy noticed by the reviewer (not checked in Lean).** Remark 2.2 (p. 13): "Such a
constant leaves the boundary orientations intact". Appendix A (pp. 35-36) defines the boundary
orientations as `lim sign(v̇_Log)` at `y₂ → 0` and `y₂ → 1`, namely `sign Δ₁` and `sign Δ₀`. If an
incentive vanishes and the coefficient difference does not, the limit changes. Example:
`A = [[1,0],[1,1]]`, so `Δ₀ = 0 < Δ₁ = 1` and Strategy 2 weakly dominates. The coefficients are
`ln(1!/(1!0!)) = 0` and `ln(2!/(1!1!)) = ln 2`. The velocity is
`v̇ = −ln y₂ − ln 2`, and as `y₂ → 1` it tends to `−ln 2`, where under (5) it tends to `0` from
above. The orientation near that edge flips, towards the dominant strategy. For counts with
`T = R ≥ 1` and `P > S` the coefficient always favours the dominant row, so this happens
whenever a weakly dominant integer game has `R ≥ 1`. The claim holds when `Δ₀Δ₁ ≠ 0`. Since the
remark goes on to discuss "When one strategy dominates another", the qualification matters.

Minor points about the paper's arguments (not errors):

* p. 3: the computation `Σ ẋᵢ = f̄ − f̄ = 0` uses `Σ xᵢ = 1`. It shows tangency to the
  hyperplane, and invariance needs one more (standard) step. The Lean proof does that step with
  the linear equation `u' = −f̄(t) u`.
* Corollary 2.1: the hypothesis `m ≥ 2` is stronger than needed (`m = 1` works).
* Corollary 2.2: the hypothesis "strictly dominates every other strategy" is stronger than
  needed. Strict dominance over a single `j` already gives `x_i → 0`.

## Issues to fix in the Lean

1. **Names (rule 2 of the brief).** `prop_2_3` (extra `m ≥ 2`), `cor_2_2` (extra `n ≥ 2`) and
   `cor_2_2_univ` carry the printed numbers although they hold only under an extra hypothesis.
   Suggested names: `prop_2_3_of_two_le_card` / `cor_2_2_of_two_le_card` (or `..._corrected`).
   `dominance_reversed` is unnumbered and fine. The alternative is to keep the names and record
   the exception explicitly in the README.
2. **Process references (rule 4).** Replace "Item D4" / "item D4" in `NecessityHalf.lean`
   (lines 44, 574, 608, 807, 842, 881) by "the paragraph after Corollary 2.2 (p. 12)".
3. **Overstated docstrings for `m = 0`.** `prop_2_2_counterexample_of_isEmpty` (line 425),
   `prop_2_2_fails_of_isEmpty` (line 447) and the module docstring of `Representability.lean`
   (line 16: "The printed statement ... fails for `m = 0`") all claim a failure "as printed".
   Reword along the lines of "in the formal setting the degenerate case `m = 0` (no opponent
   actions, `𝓢₀ = ∅`) must be excluded". Consider renaming `prop_2_2_counterexample`, since the
   name suggests an error in the paper.
4. **`cor_2_2_fails_one_strategy`.** The docstring should say that the hypothesis is vacuous for
   `n = 1` (degenerate case), so the README does not present it on a par with the `m = 1` error
   in Proposition 2.3.
5. **`weak_dominance_two_strict_eliminated`.** The docstring says the strategy "IS eliminated"
   but the statement concludes only `xᵢ/xⱼ → 0`. Add `Tendsto (fun t => x t i) atTop (𝓝 0)` as a
   conjunct (one line, via `x_i ≤ x_i/x_j`), or reword.
6. **`IsCoupledSolution` on degenerate time sets.** For `s` with isolated points the derivative
   clauses are empty (`Probe.lean`: any interior pair is an `IsLogSolution` on `{0}`).
   Conclusions in scope are local within `s`, so nothing is overclaimed. Either add a sentence
   to the docstring of `IsCoupledSolution`, or restrict `prop_2_3`'s trajectory clause to an
   interval (`s.OrdConnected`, or `Ici 0`/`univ`) and state there that `xᵢ/xⱼ` is strictly
   decreasing ("loses probability share").
7. **`Gauge.posterior_gauge`.** Add `x ∈ closedSimplex ι` (or `0 < Σ_j x_j l_j`). As stated,
   the case `x = 0` holds only through `x / 0 = 0`. It does not affect the meaningful case.
8. **`prod_le_inv_card_pow`.** The paper says "on the simplex". The statement could be proved
   on `closedSimplex` (the product is `0` when some `y_k = 0`); optional.
9. **`cor_2_2_univ`.** Interior trajectories on `univ` are proved to exist only for `2 × 2`
   games (`NecessityHalf.exists_logSolution_univ`, `Transfer.lean`). Either add a two-sided
   existence theorem for `n × m`, or say in the docstring that its non-vacuity is shown only for
   `2 × 2`.
10. **Footnote 6.** Optionally state uniqueness for trajectories on `[0, T)` (agreement with the
    global one), which is the literal "no exit in finite time".
11. **Remark 2.2, centres.** Optionally upgrade `remark_2_2_saddles_centres` to nonlinear centres
    using the decoupled structure (`v̇ = F(y₁)`, `ẇ = F(x₁)` in log-odds has a conserved
    quantity). It is already marked as a DEVIATION.
12. **Duplicate PD definitions.** `Gauge.pd` and `Multinomial.pdPayoffs` are the same game
    `(3,0,5,1)`. This is harmless; one could be an abbreviation of the other.
13. **`Defs.lean` header.** It cites arXiv:2610.36345. The formalisation follows the numbering
    of an earlier version of the paper, which the header should name, since the two
    versions may differ.

Checked and found accurate: every docstring in scope cites the paper by printed numbers and
pages (Proposition 2.1, 2.2, 2.3, Corollary 2.1, 2.2, Remark 2.1, 2.2, eq. (1)-(6), Section 2.3,
2.4, 2.5, footnotes 5 and 6, p. 6-13). The quotations of Propositions 2.1, 2.2, 2.3,
Corollaries 2.1, 2.2, Stiemke's lemma, Remark 2.1, Remark 2.2, footnotes 5 and 6 and the
Section 2.3/2.4 sentences match the printed text. There are no LaTeX line numbers or labels;
the only process references are the "Item D4" ones above. No forbidden word appears in the
reviewed files.

---

## Addendum: changes made after this review

Added by the person assembling the project, not by the reviewer. Numbers refer to "Issues to fix
in the Lean" above.

1. Renamed: `prop_2_3` → `prop_2_3`, `cor_2_2` → `cor_2_2`, `cor_2_2_univ` →
   `cor_2_2_univ`.
2. The process references in `NecessityHalf.lean` now cite "the paragraph after Corollary 2.2
   (p. 12)".
3. The `m = 0` results are presented as a convention of the formal setting and renamed:
   `prop_2_2_counterexample_of_isEmpty` → `prop_2_2_no_actions`, `prop_2_2_fails_of_isEmpty` →
   `prop_2_2_not_tfae_no_actions`, `prop_2_2_counterexample` → `prop_2_2_no_actions_example`,
   `cor_2_1_fails_of_isEmpty` → `cor_2_1_no_actions`.
4. `cor_2_2_fails_one_strategy`: the docstring says the hypothesis is vacuous for `n = 1`.
5. `weak_dominance_two_strict_eliminated` now also concludes `x_i → 0`.
6. A sentence on isolated points of the time set was added to the docstring of
   `IsCoupledSolution` (`Defs.lean`).
7. `Gauge.posterior_gauge` takes `x ∈ closedSimplex ι`.
8. Added `prod_le_inv_card_pow_closed`.
9. Added `exists_logSolution_univ` (interior trajectories on all of `ℝ` for `n × m` games).
10. Added `logSolution_unique_Ico`.
11. Not done (non-linear centres in Remark 2.2).
12. Added `Multinomial.pdPayoffs_eq_gauge_pd`.
13. The header of `Defs.lean` names the version of the paper.

The inaccuracy the reviewer noticed in Remark 2.2 ("leaves the boundary orientations intact") is
now settled in Lean: `remark_2_2_boundary_orientation_changes`,
`remark_2_2_boundary_orientation_intact` (`Multinomial.lean`); see `FINDINGS.md`, finding 6.

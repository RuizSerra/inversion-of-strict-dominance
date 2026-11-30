import DominanceInversion.Softplus
import DominanceInversion.Symmetry

/-!
# The characterisations of the set `𝒟` (Theorem 3.1, Corollary 3.1, Appendix A Part III)

Theorem 3.1 (Section 3.2) defines `𝒟` as the set of games in which some agent satisfies
condition `𝒫_i` of eq. (8) (`Game.InD` in `Defs.lean`), and then describes it in two further
ways, both proved in Appendix A, Part III:

* by dominance: "`𝒟` = {games in which some agent has a weakly dominant pure strategy, excluding
  full payoff indifference}";
* by rest points: "Equivalently, `𝒟` is the set of games with no interior rest point under
  either model."

Contents (all in the namespace `DominanceInversion.Characterisation`).

* Dominance in a two-action game (Theorem 3.1, the paragraph after it; Appendix A Part III):
  `WeaklyDominant`, `WeaklyDominantLe`, `FullyIndifferent`; `rowDominates_two_one_iff`,
  `rowDominates_one_two_iff` (the first sentence of Part III; and
  `partIII_first_sentence_counterexample`: without "with at least one inequality strict" it would
  fail at full indifference),
  `strictlyDominant_two_iff`, `strictlyDominant_one_iff`,
  `weaklyDominantLe_two_iff`, `weaklyDominantLe_one_iff`, `fullyIndifferent_iff`;
  the three branches `mul_pos_iff_exists_strictlyDominant`, `branch_weak_iff`,
  `branch_excluded_iff` (and `branch_weak_or_excluded_iff` for weak dominance read as `≥`
  without a strict entry);
  and `condP_iff_exists_weaklyDominant`, `condP_iff_weaklyDominantLe_not_indifferent`,
  `inD_iff_exists_weaklyDominant`,
  `inD_iff_exists_weaklyDominantLe`.
* Zero counting for one agent (Appendix A, Part II Step 1 and Part III): `uLog` and
  `hasDerivAt_uLog` (the derivative `∂v̇_Log/∂y₁ = -Δ₀/y₁ + Δ₁/y₂`), monotonicity and limits
  of `vLog`, and for both velocities: the zero set is empty iff `𝒫_i`
  (`zeroSet_vLog_eq_empty_iff`, `zeroSet_vLin_eq_empty_iff`, and for `a : Payoffs`
  `zeroSet_vLog_eq_empty_iff_condP`, `zeroSet_vLin_eq_empty_iff_condP`), all of `ℝ` iff
  `Δ₀ = Δ₁ = 0` (`zeroSet_vLog_eq_univ_iff`, `zeroSet_vLin_eq_univ_iff`), a single point iff
  `Δ₀Δ₁ < 0`
  (`existsUnique_vLog_eq_zero_iff`, `existsUnique_vLin_eq_zero_iff`); the linear zero
  `σ(w) = Δ₁/(Δ₁ - Δ₀)` (`vLin_eq_zero_iff_sigmoid_eq`, `div_sub_mem_Ioo_iff`); Part III's
  sentence `exists_vLog_eq_zero_iff_of_not_indifferent`,
  `exists_vLin_eq_zero_iff_of_not_indifferent`.
* Rest points (Theorem 3.1, Appendix A Part III): `inD_iff_not_exists_fieldLog_eq_zero`,
  `inD_iff_not_exists_fieldLin_eq_zero`, `exists_fieldLog_eq_zero_iff_exists_fieldLin_eq_zero`,
  and the same on the simplex for eq. (3) itself: `IsInteriorRestPoint`,
  `inD_iff_not_exists_interiorRestPoint_lin`, `inD_iff_not_exists_interiorRestPoint_log`.
* Corollary 3.1: the classes `IsPrisonersDilemma`, `IsDeadlock`, `IsHarmony`,
  `IsCoordination`, `IsAntiCoordination` (with `IsCyclic` for games); membership in `𝒟`
  (`inD_of_exists_strictlyDominant`, `inD_of_prisonersDilemma`, `inD_of_deadlock`,
  `inD_of_harmony`), the converse `exists_weaklyDominant_of_inD`, membership in `ℰ`
  (`not_inD_of_coordination`, `not_inD_of_antiCoordination`, `not_inD_of_cyclic`), the
  description of `ℰ` agent by agent (`not_inD_iff`); remarks on the wording: the three numbered
  classes listed for `ℰ` do not exhaust it without the games with a fully indifferent agent,
  which the corollary lists first, `exists_not_inD_indifferent_outside_classes` (such a game,
  outside the three classes under every relabelling of agents and strategies,
  `InPrintedClasses`, `RelabelStep`) and `exists_not_inD_outside_classes` (the cyclic class with
  the agents exchanged, which a relabelling brings back into class (3));
  `exists_weaklyDominantLe_not_inD`; and the examples of the paper:
  the Prisoner's Dilemma `(3, 0, 5, 1)` (`pdExample`) and the Matching Pennies game of Figure 3
  (`mpA`, `zeroSumOpponent`, `mpGame_isCyclic`). The Stag Hunt `(5, 0, 3, 3)` is in
  `StagHunt.lean`.

Conventions (as in `Defs.lean`): `a.toMatrix = [[R, S], [T, P]]`, Strategy 1 is index `0`,
Strategy 2 is index `1`, `Δ₀ = T - R`, `Δ₁ = P - S`; the opponent's log-odds `w` gives the
opponent's probability `y₁ = σ(w)` of Strategy 1.
-/

open Set Filter Topology

namespace DominanceInversion

namespace Characterisation

/-! ## Dominance in a two-action game -/

section Dominance

variable {ι κ : Type*}

/-- Strategy `i` is *weakly dominant*: it weakly dominates every other strategy, entrywise `≥`
with at least one strict inequality (`RowDominates`, as in Propositions 2.1 and 2.3). -/
def WeaklyDominant (A : Matrix ι κ ℝ) (i : ι) : Prop := ∀ j, j ≠ i → RowDominates A i j

/-- Strategy `i` weakly dominates with weak dominance read as entrywise `≥` without a strict
entry: `A_jk ≤ A_ik` for every strategy `j` and every opponent strategy `k`. This is not the
paper's sense (Section 2.4 and Appendix A, Part III require a strict inequality); it is used to
show what the strict inequality excludes. -/
def WeaklyDominantLe (A : Matrix ι κ ℝ) (i : ι) : Prop := ∀ j k, A j k ≤ A i k

end Dominance

variable (a : Payoffs)

@[simp] lemma toMatrix_zero_zero : a.toMatrix 0 0 = a.R := rfl
@[simp] lemma toMatrix_zero_one : a.toMatrix 0 1 = a.S := rfl
@[simp] lemma toMatrix_one_zero : a.toMatrix 1 0 = a.T := rfl
@[simp] lemma toMatrix_one_one : a.toMatrix 1 1 = a.P := rfl

/-- *Full payoff indifference* of an agent: its payoff does not depend on its own strategy, i.e.
the two rows of `[[R, S], [T, P]]` coincide. -/
def FullyIndifferent : Prop := a.toMatrix 0 = a.toMatrix 1

/-- Theorem 3.1: "the excluded case `Δ₀ⁱ = Δ₁ⁱ = 0` is full payoff indifference". -/
theorem fullyIndifferent_iff : FullyIndifferent a ↔ a.Δ₀ = 0 ∧ a.Δ₁ = 0 := by
  unfold FullyIndifferent Payoffs.Δ₀ Payoffs.Δ₁
  rw [funext_iff, Fin.forall_fin_two]
  simp only [toMatrix_zero_zero, toMatrix_zero_one, toMatrix_one_zero, toMatrix_one_one]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- With weak dominance read as entrywise `≥` without a strict entry: Strategy 2 weakly
dominates Strategy 1 iff `Tᵢ ≥ Rᵢ` and `Pᵢ ≥ Sᵢ`, i.e. `Δ₀ⁱ ≥ 0` and `Δ₁ⁱ ≥ 0`. -/
theorem weaklyDominantLe_two_iff : WeaklyDominantLe a.toMatrix 1 ↔ 0 ≤ a.Δ₀ ∧ 0 ≤ a.Δ₁ := by
  unfold WeaklyDominantLe Payoffs.Δ₀ Payoffs.Δ₁
  simp only [Fin.forall_fin_two, toMatrix_zero_zero, toMatrix_zero_one, toMatrix_one_zero,
    toMatrix_one_one, le_refl, and_true, sub_nonneg]

/-- With weak dominance read as entrywise `≥` without a strict entry: Strategy 1 weakly
dominates iff both differentials are non-positive. -/
theorem weaklyDominantLe_one_iff : WeaklyDominantLe a.toMatrix 0 ↔ a.Δ₀ ≤ 0 ∧ a.Δ₁ ≤ 0 := by
  unfold WeaklyDominantLe Payoffs.Δ₀ Payoffs.Δ₁
  simp only [Fin.forall_fin_two, toMatrix_zero_zero, toMatrix_zero_one, toMatrix_one_zero,
    toMatrix_one_one, le_refl, and_true, true_and, sub_nonpos]

/-- Appendix A, Part III: "With weak dominance as in §2.4 (entrywise `≥` with at least one strict
inequality), Strategy 2 weakly dominates Strategy 1 for agent `i` if and only if `Tᵢ ≥ Rᵢ` and
`Pᵢ ≥ Sᵢ` with at least one inequality strict, i.e. `Δ₀ⁱ ≥ 0` and `Δ₁ⁱ ≥ 0` with
`(Δ₀ⁱ, Δ₁ⁱ) ≠ (0, 0)`". Here weak dominance is `RowDominates`. -/
theorem rowDominates_two_one_iff :
    RowDominates a.toMatrix 1 0 ↔ 0 ≤ a.Δ₀ ∧ 0 ≤ a.Δ₁ ∧ ¬ (a.Δ₀ = 0 ∧ a.Δ₁ = 0) := by
  unfold RowDominates Payoffs.Δ₀ Payoffs.Δ₁
  simp only [Fin.forall_fin_two, Fin.exists_fin_two, toMatrix_zero_zero, toMatrix_zero_one,
    toMatrix_one_zero, toMatrix_one_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · refine ⟨by linarith, by linarith, fun h => ?_⟩
      linarith [h.1]
    · refine ⟨by linarith, by linarith, fun h => ?_⟩
      linarith [h.2]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    by_contra hc
    push Not at hc
    exact h3 ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- Appendix A, Part III: "symmetrically, Strategy 1 weakly dominates when both differentials
are non-positive and not both zero", with weak dominance `RowDominates`. -/
theorem rowDominates_one_two_iff :
    RowDominates a.toMatrix 0 1 ↔ a.Δ₀ ≤ 0 ∧ a.Δ₁ ≤ 0 ∧ ¬ (a.Δ₀ = 0 ∧ a.Δ₁ = 0) := by
  unfold RowDominates Payoffs.Δ₀ Payoffs.Δ₁
  simp only [Fin.forall_fin_two, Fin.exists_fin_two, toMatrix_zero_zero, toMatrix_zero_one,
    toMatrix_one_zero, toMatrix_one_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · refine ⟨by linarith, by linarith, fun h => ?_⟩
      linarith [h.1]
    · refine ⟨by linarith, by linarith, fun h => ?_⟩
      linarith [h.2]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    by_contra hc
    push Not at hc
    exact h3 ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- The clause "with at least one inequality strict" in the first sentence of Appendix A,
Part III cannot be dropped. With weak dominance as defined in Section 2.4 ("`pᵀM ≥ qᵀM`
entrywise, with at least one strict inequality", here `RowDominates`), `Tᵢ ≥ Rᵢ` and
`Pᵢ ≥ Sᵢ` alone do not give weak dominance: for `R = S = T = P = 0` both inequalities hold, yet
neither strategy weakly dominates the other. The sentence itself is `rowDominates_two_one_iff`
and `rowDominates_one_two_iff`. -/
theorem partIII_first_sentence_counterexample :
    ∃ a : Payoffs, (0 ≤ a.Δ₀ ∧ 0 ≤ a.Δ₁) ∧ ¬ RowDominates a.toMatrix 1 0 ∧
      ¬ RowDominates a.toMatrix 0 1 := by
  refine ⟨⟨0, 0, 0, 0⟩, ⟨by norm_num [Payoffs.Δ₀], by norm_num [Payoffs.Δ₁]⟩, ?_, ?_⟩
  · rintro ⟨-, k, hk⟩
    fin_cases k <;> simp [Payoffs.toMatrix] at hk
  · rintro ⟨-, k, hk⟩
    fin_cases k <;> simp [Payoffs.toMatrix] at hk

/-- Appendix A, Part III: strict dominance of Strategy 2 holds "when both inequalities are
strict": `StrictlyDominant a.toMatrix 1 ↔ Δ₀ > 0 ∧ Δ₁ > 0`. -/
theorem strictlyDominant_two_iff : StrictlyDominant a.toMatrix 1 ↔ 0 < a.Δ₀ ∧ 0 < a.Δ₁ := by
  unfold StrictlyDominant Payoffs.Δ₀ Payoffs.Δ₁
  simp only [Fin.forall_fin_two, toMatrix_zero_zero, toMatrix_zero_one, toMatrix_one_zero,
    toMatrix_one_one, ne_eq, zero_ne_one, not_false_eq_true, forall_const, not_true_eq_false,
    IsEmpty.forall_iff, and_true, sub_pos]

/-- Strict dominance of Strategy 1: `StrictlyDominant a.toMatrix 0 ↔ Δ₀ < 0 ∧ Δ₁ < 0`. -/
theorem strictlyDominant_one_iff : StrictlyDominant a.toMatrix 0 ↔ a.Δ₀ < 0 ∧ a.Δ₁ < 0 := by
  unfold StrictlyDominant Payoffs.Δ₀ Payoffs.Δ₁
  simp only [Fin.forall_fin_two, toMatrix_zero_zero, toMatrix_zero_one, toMatrix_one_zero,
    toMatrix_one_one, ne_eq, one_ne_zero, not_false_eq_true, forall_const, not_true_eq_false,
    IsEmpty.forall_iff, true_and, sub_neg]

lemma weaklyDominant_two_iff : WeaklyDominant a.toMatrix 1 ↔ RowDominates a.toMatrix 1 0 := by
  unfold WeaklyDominant
  simp only [Fin.forall_fin_two, ne_eq, zero_ne_one, not_false_eq_true, forall_const,
    not_true_eq_false, IsEmpty.forall_iff, and_true]

lemma weaklyDominant_one_iff : WeaklyDominant a.toMatrix 0 ↔ RowDominates a.toMatrix 0 1 := by
  unfold WeaklyDominant
  simp only [Fin.forall_fin_two, ne_eq, one_ne_zero, not_false_eq_true, forall_const,
    not_true_eq_false, IsEmpty.forall_iff, true_and]

/-- Theorem 3.1, after eq. (8): "The branch `Δ₀ⁱΔ₁ⁱ > 0` says that agent `i` has a strictly
dominant pure strategy (Strategy 2 when both differentials are positive, Strategy 1 when both
are negative)". Which strategy: `strictlyDominant_two_iff`, `strictlyDominant_one_iff`. -/
theorem mul_pos_iff_exists_strictlyDominant :
    0 < a.Δ₀ * a.Δ₁ ↔ ∃ i, StrictlyDominant a.toMatrix i := by
  rw [Fin.exists_fin_two, strictlyDominant_one_iff, strictlyDominant_two_iff, mul_pos_iff]
  tauto

/-- Theorem 3.1, after eq. (8): "the branch `Δ₀ⁱ·Δ₁ⁱ = 0 ∧ Δ₀ⁱ ≠ Δ₁ⁱ` says that agent `i` has a
weakly but not strictly dominant pure strategy". With weak dominance in the sense of
`RowDominates`, this is an equivalence. -/
theorem branch_weak_iff :
    (a.Δ₀ * a.Δ₁ = 0 ∧ a.Δ₀ ≠ a.Δ₁) ↔
      (∃ i, WeaklyDominant a.toMatrix i) ∧ ¬ ∃ i, StrictlyDominant a.toMatrix i := by
  rw [Fin.exists_fin_two, Fin.exists_fin_two, weaklyDominant_one_iff, weaklyDominant_two_iff,
    rowDominates_one_two_iff, rowDominates_two_one_iff, strictlyDominant_one_iff,
    strictlyDominant_two_iff]
  constructor
  · rintro ⟨h0, hne⟩
    rcases mul_eq_zero.mp h0 with h | h
    · rcases lt_or_gt_of_ne (show a.Δ₁ ≠ 0 by rw [h] at hne; exact Ne.symm hne) with h1 | h1
      · refine ⟨Or.inl ⟨h.le, h1.le, fun hh => h1.ne hh.2⟩, ?_⟩
        rintro (hh | hh) <;> linarith [hh.1]
      · refine ⟨Or.inr ⟨h.ge, h1.le, fun hh => h1.ne' hh.2⟩, ?_⟩
        rintro (hh | hh) <;> linarith [hh.1]
    · rcases lt_or_gt_of_ne (show a.Δ₀ ≠ 0 by rw [h] at hne; exact hne) with h1 | h1
      · refine ⟨Or.inl ⟨h1.le, h.le, fun hh => h1.ne hh.1⟩, ?_⟩
        rintro (hh | hh) <;> linarith [hh.2]
      · refine ⟨Or.inr ⟨h1.le, h.ge, fun hh => h1.ne' hh.1⟩, ?_⟩
        rintro (hh | hh) <;> linarith [hh.2]
  · rintro ⟨hw, hs⟩
    have nz : ¬ (a.Δ₀ = 0 ∧ a.Δ₁ = 0) := by
      rcases hw with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
    have ns : ¬ (a.Δ₀ < 0 ∧ a.Δ₁ < 0) := fun h => hs (Or.inl h)
    have ps : ¬ (0 < a.Δ₀ ∧ 0 < a.Δ₁) := fun h => hs (Or.inr h)
    have mixed : ¬ (a.Δ₀ < 0 ∧ 0 < a.Δ₁) ∧ ¬ (0 < a.Δ₀ ∧ a.Δ₁ < 0) := by
      constructor <;> rintro ⟨h, h'⟩ <;> rcases hw with ⟨k, k', _⟩ | ⟨k, k', _⟩ <;> linarith
    rcases lt_trichotomy a.Δ₀ 0 with h0 | h0 | h0 <;>
    rcases lt_trichotomy a.Δ₁ 0 with h1 | h1 | h1
    · exact absurd ⟨h0, h1⟩ ns
    · exact ⟨by rw [h1, mul_zero], by rw [h1]; exact h0.ne⟩
    · exact absurd ⟨h0, h1⟩ mixed.1
    · exact ⟨by rw [h0, zero_mul], by rw [h0]; exact h1.ne'⟩
    · exact absurd ⟨h0, h1⟩ nz
    · exact ⟨by rw [h0, zero_mul], by rw [h0]; exact h1.ne⟩
    · exact absurd ⟨h0, h1⟩ mixed.2
    · exact ⟨by rw [h1, mul_zero], by rw [h1]; exact h0.ne'⟩
    · exact absurd ⟨h0, h1⟩ ps

/-- Theorem 3.1, after eq. (8): "the excluded case `Δ₀ⁱ = Δ₁ⁱ = 0` is full payoff
indifference". -/
theorem branch_excluded_iff : (a.Δ₀ = 0 ∧ a.Δ₁ = 0) ↔ FullyIndifferent a :=
  (fullyIndifferent_iff a).symm

/-- With weak dominance read as entrywise `≥` without a strict entry, "weakly but not strictly
dominant" describes the branch `Δ₀Δ₁ = 0 ∧ Δ₀ ≠ Δ₁` together with the excluded case of full
payoff indifference (where both strategies weakly dominate each other in this sense). -/
theorem branch_weak_or_excluded_iff :
    ((a.Δ₀ * a.Δ₁ = 0 ∧ a.Δ₀ ≠ a.Δ₁) ∨ FullyIndifferent a) ↔
      (∃ i, WeaklyDominantLe a.toMatrix i) ∧ ¬ ∃ i, StrictlyDominant a.toMatrix i := by
  rw [Fin.exists_fin_two, Fin.exists_fin_two, weaklyDominantLe_one_iff, weaklyDominantLe_two_iff,
    strictlyDominant_one_iff, strictlyDominant_two_iff, fullyIndifferent_iff]
  constructor
  · rintro (⟨h0, hne⟩ | ⟨e0, e1⟩)
    · rcases mul_eq_zero.mp h0 with h | h
      · rw [h] at hne ⊢
        rcases le_total a.Δ₁ 0 with h1 | h1
        · exact ⟨Or.inl ⟨le_rfl, h1⟩, by rintro (⟨k, -⟩ | ⟨k, -⟩) <;> exact lt_irrefl _ k⟩
        · exact ⟨Or.inr ⟨le_rfl, h1⟩, by rintro (⟨k, -⟩ | ⟨k, -⟩) <;> exact lt_irrefl _ k⟩
      · rw [h] at hne ⊢
        rcases le_total a.Δ₀ 0 with h1 | h1
        · exact ⟨Or.inl ⟨h1, le_rfl⟩, by rintro (⟨-, k⟩ | ⟨-, k⟩) <;> exact lt_irrefl _ k⟩
        · exact ⟨Or.inr ⟨h1, le_rfl⟩, by rintro (⟨-, k⟩ | ⟨-, k⟩) <;> exact lt_irrefl _ k⟩
    · rw [e0, e1]
      exact ⟨Or.inl ⟨le_rfl, le_rfl⟩, by rintro (⟨k, -⟩ | ⟨k, -⟩) <;> exact lt_irrefl _ k⟩
  · rintro ⟨hw, hs⟩
    by_cases hz : a.Δ₀ = 0 ∧ a.Δ₁ = 0
    · exact Or.inr hz
    · left
      refine (branch_weak_iff a).mpr ⟨?_, ?_⟩
      · rw [Fin.exists_fin_two, weaklyDominant_one_iff, weaklyDominant_two_iff,
          rowDominates_one_two_iff, rowDominates_two_one_iff]
        rcases hw with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact Or.inl ⟨h0, h1, hz⟩
        · exact Or.inr ⟨h0, h1, hz⟩
      · rw [Fin.exists_fin_two, strictlyDominant_one_iff, strictlyDominant_two_iff]
        exact hs

/-- Theorem 3.1 and Appendix A, Part III: `𝒫_i` holds iff agent `i` has a weakly dominant pure
strategy (in the sense of `RowDominates`: entrywise `≥` with one strict inequality, which
excludes full payoff indifference by itself). -/
theorem condP_iff_exists_weaklyDominant : a.CondP ↔ ∃ i, WeaklyDominant a.toMatrix i := by
  rw [Fin.exists_fin_two, weaklyDominant_one_iff, weaklyDominant_two_iff,
    rowDominates_one_two_iff, rowDominates_two_one_iff]
  unfold Payoffs.CondP
  constructor
  · rintro (h | ⟨h0, hne⟩)
    · rcases mul_pos_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1.le, h2.le, fun hh => h1.ne' hh.1⟩
      · exact Or.inl ⟨h1.le, h2.le, fun hh => h1.ne hh.1⟩
    · have := (branch_weak_iff a).mp ⟨h0, hne⟩
      rw [Fin.exists_fin_two, weaklyDominant_one_iff, weaklyDominant_two_iff,
        rowDominates_one_two_iff, rowDominates_two_one_iff] at this
      exact this.1
  · intro h
    by_cases hs : ∃ i, StrictlyDominant a.toMatrix i
    · exact Or.inl ((mul_pos_iff_exists_strictlyDominant a).mpr hs)
    · refine Or.inr ((branch_weak_iff a).mpr ⟨?_, hs⟩)
      rw [Fin.exists_fin_two, weaklyDominant_one_iff, weaklyDominant_two_iff,
        rowDominates_one_two_iff, rowDominates_two_one_iff]
      exact h

/-- Appendix A, Part III, "Hence `𝒫_i` holds if and only if agent `i` possesses a weakly
dominant pure strategy; a fully indifferent agent has none", with weak dominance read as
entrywise `≥` without a strict entry: then a fully indifferent agent has a weakly dominant pure
strategy, and the condition "is not fully indifferent" must be added. -/
theorem condP_iff_weaklyDominantLe_not_indifferent :
    a.CondP ↔ (∃ i, WeaklyDominantLe a.toMatrix i) ∧ ¬ FullyIndifferent a := by
  rw [Fin.exists_fin_two, weaklyDominantLe_one_iff, weaklyDominantLe_two_iff,
    fullyIndifferent_iff, condP_iff_exists_weaklyDominant, Fin.exists_fin_two,
    weaklyDominant_one_iff, weaklyDominant_two_iff, rowDominates_one_two_iff,
    rowDominates_two_one_iff]
  tauto

/-- Theorem 3.1: "`𝒟` = {games in which some agent has a weakly dominant pure strategy,
excluding full payoff indifference}", with weak dominance in the sense of `RowDominates`. -/
theorem inD_iff_exists_weaklyDominant (G : Game) :
    G.InD ↔ (∃ i, WeaklyDominant G.A.toMatrix i) ∨ ∃ i, WeaklyDominant G.B.toMatrix i := by
  unfold Game.InD
  rw [condP_iff_exists_weaklyDominant, condP_iff_exists_weaklyDominant]

/-- Theorem 3.1: "`𝒟` = {games in which some agent has a weakly dominant pure strategy,
excluding full payoff indifference}", with weak dominance read as entrywise `≥` without a
strict entry. -/
theorem inD_iff_exists_weaklyDominantLe (G : Game) :
    G.InD ↔ ((∃ i, WeaklyDominantLe G.A.toMatrix i) ∧ ¬ FullyIndifferent G.A) ∨
      ((∃ i, WeaklyDominantLe G.B.toMatrix i) ∧ ¬ FullyIndifferent G.B) := by
  unfold Game.InD
  rw [condP_iff_weaklyDominantLe_not_indifferent, condP_iff_weaklyDominantLe_not_indifferent]

/-! ## Zero counting for one agent (Appendix A, Part II Step 1, and Part III) -/

section ZeroCounting

variable {Δ₀ Δ₁ : ℝ}

/-- The three mutually exclusive cases for one agent: `𝒫_i`, `Δ₀Δ₁ < 0`, full indifference. -/
lemma trichotomy (Δ₀ Δ₁ : ℝ) :
    (0 < Δ₀ * Δ₁ ∨ (Δ₀ * Δ₁ = 0 ∧ Δ₀ ≠ Δ₁)) ∨ Δ₀ * Δ₁ < 0 ∨ (Δ₀ = 0 ∧ Δ₁ = 0) := by
  rcases lt_trichotomy (Δ₀ * Δ₁) 0 with h | h | h
  · exact Or.inr (Or.inl h)
  · by_cases he : Δ₀ = Δ₁
    · rw [he, mul_self_eq_zero] at h
      exact Or.inr (Or.inr ⟨by rw [he, h], h⟩)
    · exact Or.inl (Or.inr ⟨h, he⟩)
  · exact Or.inl (Or.inl h)

/-- `v̇_Log` as a function of the opponent's probability `y₁` of Strategy 1 (Appendix A,
Part II Step 1): `-Δ₀ ln y₁ - Δ₁ ln y₂` with `y₂ = 1 - y₁`. -/
noncomputable def uLog (Δ₀ Δ₁ y : ℝ) : ℝ := -Δ₀ * Real.log y - Δ₁ * Real.log (1 - y)

lemma vLog_eq_uLog (Δ₀ Δ₁ w : ℝ) : vLog Δ₀ Δ₁ w = uLog Δ₀ Δ₁ (Real.sigmoid w) := rfl

/-- Appendix A, Part II Step 1: "the partial derivative `∂v̇_Log/∂y₁ = -Δ₀ⁱ/y₁ + Δ₁ⁱ/y₂`". -/
theorem hasDerivAt_uLog (Δ₀ Δ₁ : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (uLog Δ₀ Δ₁) (-Δ₀ / y + Δ₁ / (1 - y)) y := by
  have h1 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy.1.ne'
  have h2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - y)) y := by
    have := ((hasDerivAt_id y).const_sub 1).log (by simp; linarith [hy.2])
    simpa using this
  have h := (h1.const_mul (-Δ₀)).sub (h2.const_mul Δ₁)
  have e : -Δ₀ * y⁻¹ - Δ₁ * (-1 / (1 - y)) = -Δ₀ / y + Δ₁ / (1 - y) := by ring
  rw [e] at h
  exact h

/-- Appendix A, Part II Step 1: for `Δ₀Δ₁ < 0` the derivative `-Δ₀/y₁ + Δ₁/y₂` "maintains a
constant sign on `(0, 1)`": it has the sign of `Δ₁` (equivalently of `-Δ₀`). -/
theorem deriv_uLog_sign (h : Δ₀ * Δ₁ < 0) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (0 < Δ₁ → 0 < -Δ₀ / y + Δ₁ / (1 - y)) ∧ (Δ₁ < 0 → -Δ₀ / y + Δ₁ / (1 - y) < 0) := by
  have hy0 := hy.1
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  constructor
  · intro h1
    have h0 : Δ₀ < 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    have : 0 < -Δ₀ / y := div_pos (by linarith) hy0
    have : 0 < Δ₁ / (1 - y) := div_pos h1 hy1
    linarith
  · intro h1
    have h0 : 0 < Δ₀ := by
      by_contra hc
      push Not at hc
      nlinarith
    have : -Δ₀ / y < 0 := div_neg_of_neg_of_pos (by linarith) hy0
    have : Δ₁ / (1 - y) < 0 := div_neg_of_neg_of_pos h1 hy1
    linarith

lemma vLog_neg_neg (Δ₀ Δ₁ w : ℝ) : vLog (-Δ₀) (-Δ₁) w = -vLog Δ₀ Δ₁ w := by
  unfold vLog; ring

lemma vLin_neg_neg (Δ₀ Δ₁ w : ℝ) : vLin (-Δ₀) (-Δ₁) w = -vLin Δ₀ Δ₁ w := by
  unfold vLin; ring

/-- `v̇_Log` is strictly increasing in the opponent's log-odds for `Δ₀ < 0 < Δ₁`. -/
theorem vLog_strictMono (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) : StrictMono (vLog Δ₀ Δ₁) := by
  refine strictMono_of_deriv_pos fun w => ?_
  rw [(hasDerivAt_vLog Δ₀ Δ₁ w).deriv]
  have hs := Real.sigmoid_pos w
  have hs1 := Real.sigmoid_lt_one w
  nlinarith

/-- `v̇_Log` is strictly decreasing in the opponent's log-odds for `Δ₁ < 0 < Δ₀`. -/
theorem vLog_strictAnti (h0 : 0 < Δ₀) (h1 : Δ₁ < 0) : StrictAnti (vLog Δ₀ Δ₁) := by
  intro a b hab
  have := vLog_strictMono (neg_neg_of_pos h0) (neg_pos.mpr h1) hab
  rw [vLog_neg_neg, vLog_neg_neg] at this
  linarith

lemma vLog_injective (h : Δ₀ * Δ₁ < 0) : Function.Injective (vLog Δ₀ Δ₁) := by
  rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact (vLog_strictAnti h0 h1).injective
  · exact (vLog_strictMono h0 h1).injective

/-- For `Δ₀ < 0 < Δ₁`, `v̇_Log ≥ Δ₁ w + Δ₀ ln 2` for `w ≥ 0`. -/
lemma vLog_ge_of_nonneg (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) {w : ℝ} (hw : 0 ≤ w) :
    Δ₁ * w + Δ₀ * Real.log 2 ≤ vLog Δ₀ Δ₁ w := by
  rw [vLog_eq_splus]
  have a1 := splus_le_log_two (neg_nonpos.mpr hw)
  have a2 := lt_splus w
  nlinarith

/-- For `Δ₀ < 0 < Δ₁`, `v̇_Log ≤ -Δ₀ w + Δ₁ ln 2` for `w ≤ 0`. -/
lemma vLog_le_of_coord_of_nonpos (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) {w : ℝ} (hw : w ≤ 0) :
    vLog Δ₀ Δ₁ w ≤ -Δ₀ * w + Δ₁ * Real.log 2 := by
  rw [vLog_eq_splus]
  have a1 := splus_le_log_two hw
  have a2 := lt_splus (-w)
  nlinarith

/-- Appendix A, Part II Step 1, "infinite limits of opposite signs at the two ends": for
`Δ₀ < 0 < Δ₁`, `v̇_Log → +∞` as `w → +∞`
(`y₁ → 1`). -/
theorem tendsto_vLog_atTop (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) :
    Tendsto (vLog Δ₀ Δ₁) atTop atTop := by
  have hlin : Tendsto (fun w : ℝ => Δ₁ * w + Δ₀ * Real.log 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop h1)
  exact tendsto_atTop_mono' atTop
    ((eventually_ge_atTop 0).mono fun w hw => vLog_ge_of_nonneg h0 h1 hw) hlin

/-- Appendix A, Part II Step 1, "infinite limits of opposite signs at the two ends": for
`Δ₀ < 0 < Δ₁`, `v̇_Log → -∞` as `w → -∞`
(`y₁ → 0`). -/
theorem tendsto_vLog_atBot (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) :
    Tendsto (vLog Δ₀ Δ₁) atBot atBot := by
  have hlin : Tendsto (fun w : ℝ => -Δ₀ * w + Δ₁ * Real.log 2) atBot atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot (neg_pos.mpr h0))
  exact tendsto_atBot_mono' atBot
    ((eventually_le_atBot 0).mono fun w hw => vLog_le_of_coord_of_nonpos h0 h1 hw) hlin

/-- For `Δ₀Δ₁ < 0`, `v̇_Log` has a zero. -/
theorem exists_vLog_eq_zero (h : Δ₀ * Δ₁ < 0) : ∃ w, vLog Δ₀ Δ₁ w = 0 := by
  have key : ∀ {d₀ d₁ : ℝ}, d₀ < 0 → 0 < d₁ → ∃ w, vLog d₀ d₁ w = 0 := by
    intro d₀ d₁ h0 h1
    have hd0 : d₀ ≠ 0 := h0.ne
    have hd1 : d₁ ≠ 0 := h1.ne'
    have l2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    have hpos : 0 < vLog d₀ d₁ (-d₀ / d₁) := by
      have hw : 0 ≤ -d₀ / d₁ := div_nonneg (by linarith) h1.le
      have := vLog_ge_of_nonneg h0 h1 hw
      have e : d₁ * (-d₀ / d₁) = -d₀ := by field_simp
      nlinarith
    have hneg : vLog d₀ d₁ (d₁ / d₀) < 0 := by
      have hw : d₁ / d₀ ≤ 0 := div_nonpos_of_nonneg_of_nonpos h1.le h0.le
      have := vLog_le_of_coord_of_nonpos h0 h1 hw
      have e : -d₀ * (d₁ / d₀) = -d₁ := by field_simp
      nlinarith
    obtain ⟨w, hw⟩ := intermediate_value_univ (d₁ / d₀) (-d₀ / d₁) (continuous_vLog d₀ d₁)
      ⟨hneg.le, hpos.le⟩
    exact ⟨w, hw⟩
  rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨w, hw⟩ := key (neg_neg_of_pos h0) (neg_pos.mpr h1)
    refine ⟨w, ?_⟩
    rw [vLog_neg_neg] at hw
    linarith
  · exact key h0 h1

/-- On the branches of `𝒫_i` the log-linear velocity never vanishes ("their weighted sum has a
strict, non-zero sign everywhere if `Δ₀Δ₁ > 0`", Step 1; and likewise on the branch
`Δ₀Δ₁ = 0 ≠ Δ₀ - Δ₁`). -/
theorem vLog_ne_zero_of_condP (h : 0 < Δ₀ * Δ₁ ∨ (Δ₀ * Δ₁ = 0 ∧ Δ₀ ≠ Δ₁)) (w : ℝ) :
    vLog Δ₀ Δ₁ w ≠ 0 := by
  rw [vLog_eq_splus]
  have hp := splus_pos w
  have hn := splus_pos (-w)
  rcases h with h | ⟨h0, hne⟩
  · rcases mul_pos_iff.mp h with ⟨a0, a1⟩ | ⟨a0, a1⟩
    · have := mul_pos a0 hn
      have := mul_pos a1 hp
      linarith
    · have := mul_neg_of_neg_of_pos a0 hn
      have := mul_neg_of_neg_of_pos a1 hp
      linarith
  · rcases mul_eq_zero.mp h0 with e | e
    · rw [e] at hne ⊢
      rw [zero_mul, zero_add]
      exact mul_ne_zero (Ne.symm hne) hp.ne'
    · rw [e] at hne ⊢
      rw [zero_mul, add_zero]
      exact mul_ne_zero hne hn.ne'

/-- Appendix A, Part II Step 1, log-linear model: for `Δ₀Δ₁ < 0` there is exactly one interior
zero ("which yields exactly one interior zero"). -/
theorem existsUnique_vLog_eq_zero (h : Δ₀ * Δ₁ < 0) : ∃! w, vLog Δ₀ Δ₁ w = 0 := by
  obtain ⟨w, hw⟩ := exists_vLog_eq_zero h
  exact ⟨w, hw, fun w' hw' => vLog_injective h (hw'.trans hw.symm)⟩

/-- The zero set of `v̇_Log` is empty iff `𝒫_i` (eq. (8)) holds. -/
theorem zeroSet_vLog_eq_empty_iff (Δ₀ Δ₁ : ℝ) :
    {w | vLog Δ₀ Δ₁ w = 0} = ∅ ↔ (0 < Δ₀ * Δ₁ ∨ (Δ₀ * Δ₁ = 0 ∧ Δ₀ ≠ Δ₁)) := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h
    rcases trichotomy Δ₀ Δ₁ with hp | hn | ⟨e0, e1⟩
    · exact hp
    · obtain ⟨w, hw⟩ := exists_vLog_eq_zero hn
      exact absurd hw (h w)
    · exact absurd (by simp [vLog, e0, e1]) (h 0)
  · intro h w hw
    exact vLog_ne_zero_of_condP h w hw

/-- The zero set of `v̇_Log` is all of `ℝ` iff the agent is fully indifferent. -/
theorem zeroSet_vLog_eq_univ_iff (Δ₀ Δ₁ : ℝ) :
    {w | vLog Δ₀ Δ₁ w = 0} = univ ↔ Δ₀ = 0 ∧ Δ₁ = 0 := by
  rw [eq_univ_iff_forall]
  constructor
  · intro h
    rcases trichotomy Δ₀ Δ₁ with hp | hn | he
    · exact absurd (h 0) (vLog_ne_zero_of_condP hp 0)
    · have := vLog_injective hn ((h 0).trans (h 1).symm)
      norm_num at this
    · exact he
  · rintro ⟨e0, e1⟩ w
    simp [vLog, e0, e1]

/-- Appendix A, Part II Step 1: the log-linear model has exactly one interior nullcline for
agent `i` iff `Δ₀ⁱΔ₁ⁱ < 0`. -/
theorem existsUnique_vLog_eq_zero_iff (Δ₀ Δ₁ : ℝ) :
    (∃! w, vLog Δ₀ Δ₁ w = 0) ↔ Δ₀ * Δ₁ < 0 := by
  refine ⟨fun h => ?_, existsUnique_vLog_eq_zero⟩
  obtain ⟨w, hw, huniq⟩ := h
  rcases trichotomy Δ₀ Δ₁ with hp | hn | ⟨e0, e1⟩
  · exact absurd hw (vLog_ne_zero_of_condP hp w)
  · exact hn
  · have h1 := huniq (w + 1) (by simp [vLog, e0, e1])
    linarith

/-- Appendix A, Part III, log-linear model: "agent `i`'s velocity either vanishes identically
(full indifference) or possesses an interior zero if and only if `Δ₀ⁱΔ₁ⁱ < 0`". -/
theorem exists_vLog_eq_zero_iff_of_not_indifferent (h : ¬ (Δ₀ = 0 ∧ Δ₁ = 0)) :
    (∃ w, vLog Δ₀ Δ₁ w = 0) ↔ Δ₀ * Δ₁ < 0 := by
  refine ⟨fun ⟨w, hw⟩ => ?_, exists_vLog_eq_zero⟩
  rcases trichotomy Δ₀ Δ₁ with hp | hn | he
  · exact absurd hw (vLog_ne_zero_of_condP hp w)
  · exact hn
  · exact absurd he h

/-- `v̇_Lin = -Δ₁ + (Δ₁ - Δ₀) y₁`. -/
lemma vLin_eq (Δ₀ Δ₁ w : ℝ) : vLin Δ₀ Δ₁ w = -Δ₁ + (Δ₁ - Δ₀) * Real.sigmoid w := by
  unfold vLin; ring

/-! DEVIATION: the two statements below assume `Δ₀ ≠ Δ₁`, where the printed fraction
`Δ₁/(Δ₁ - Δ₀)` is defined (in Lean `x / 0 = 0`). For `Δ₀ = Δ₁` the linear velocity is the
constant `-Δ₁`, treated by `zeroSet_vLin_eq_empty_iff` and `zeroSet_vLin_eq_univ_iff`. -/

/-- Appendix A, Part II Step 1: for `Δ₀ ≠ Δ₁` the linear model "has an interior zero at
`y₁ = Δ₁ⁱ/(Δ₁ⁱ - Δ₀ⁱ)`", when this lies in `(0, 1)`. -/
theorem vLin_eq_zero_iff_sigmoid_eq (hne : Δ₀ ≠ Δ₁) (w : ℝ) :
    vLin Δ₀ Δ₁ w = 0 ↔ Real.sigmoid w = Δ₁ / (Δ₁ - Δ₀) := by
  have hd : Δ₁ - Δ₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [vLin_eq, eq_div_iff hd]
  constructor <;> intro h <;> linarith

/-- Appendix A, Part II Step 1: `Δ₁/(Δ₁ - Δ₀)` "lies in the open interval `(0, 1)` if and only if
`Δ₀Δ₁ < 0`" (for `Δ₀ ≠ Δ₁`, where the fraction is defined). -/
theorem div_sub_mem_Ioo_iff (hne : Δ₀ ≠ Δ₁) :
    Δ₁ / (Δ₁ - Δ₀) ∈ Ioo (0 : ℝ) 1 ↔ Δ₀ * Δ₁ < 0 := by
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr (Ne.symm hne) : Δ₁ - Δ₀ ≠ 0) with hd | hd
  · rw [mem_Ioo, div_pos_iff, div_lt_one_of_neg hd, mul_neg_iff]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exfalso; linarith [h1.2]
      · exact Or.inl ⟨by linarith, h1.1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inr ⟨h2, hd⟩, by linarith⟩
      · exfalso; linarith
  · rw [mem_Ioo, div_pos_iff, div_lt_one hd, mul_neg_iff]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inr ⟨by linarith, h1.1⟩
      · exfalso; linarith [h1.2]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exfalso; linarith
      · exact ⟨Or.inl ⟨h2, hd⟩, by linarith⟩

/-- Appendix A, Part II Step 1, linear model: for `Δ₀Δ₁ < 0` exactly one interior zero. -/
theorem existsUnique_vLin_eq_zero (h : Δ₀ * Δ₁ < 0) : ∃! w, vLin Δ₀ Δ₁ w = 0 := by
  have hne : Δ₀ ≠ Δ₁ := by
    rintro rfl
    nlinarith [mul_self_nonneg Δ₀]
  have hmem := (div_sub_mem_Ioo_iff hne).mpr h
  rw [← Real.range_sigmoid] at hmem
  obtain ⟨w, hw⟩ := hmem
  refine ⟨w, (vLin_eq_zero_iff_sigmoid_eq hne w).mpr hw, fun w' hw' => ?_⟩
  have hw'' : vLin Δ₀ Δ₁ w' = 0 := hw'
  rw [vLin_eq_zero_iff_sigmoid_eq hne] at hw''
  exact Real.sigmoid_injective (hw''.trans hw.symm)

lemma vLin_ne_zero_of_condP (h : 0 < Δ₀ * Δ₁ ∨ (Δ₀ * Δ₁ = 0 ∧ Δ₀ ≠ Δ₁)) (w : ℝ) :
    vLin Δ₀ Δ₁ w ≠ 0 := by
  unfold vLin
  have hs := Real.sigmoid_pos w
  have hs1 := Real.sigmoid_lt_one w
  rcases h with h | ⟨h0, hne⟩
  · rcases mul_pos_iff.mp h with ⟨a0, a1⟩ | ⟨a0, a1⟩
    · nlinarith
    · nlinarith
  · rcases mul_eq_zero.mp h0 with e | e
    · rw [e] at hne ⊢
      have : Δ₁ * (1 - Real.sigmoid w) ≠ 0 := mul_ne_zero (Ne.symm hne) (by linarith)
      intro hc
      apply this
      linarith
    · rw [e] at hne ⊢
      have : Δ₀ * Real.sigmoid w ≠ 0 := mul_ne_zero hne hs.ne'
      intro hc
      apply this
      linarith

/-- The zero set of `v̇_Lin` is empty iff `𝒫_i` (eq. (8)) holds. -/
theorem zeroSet_vLin_eq_empty_iff (Δ₀ Δ₁ : ℝ) :
    {w | vLin Δ₀ Δ₁ w = 0} = ∅ ↔ (0 < Δ₀ * Δ₁ ∨ (Δ₀ * Δ₁ = 0 ∧ Δ₀ ≠ Δ₁)) := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h
    rcases trichotomy Δ₀ Δ₁ with hp | hn | ⟨e0, e1⟩
    · exact hp
    · obtain ⟨w, hw, -⟩ := existsUnique_vLin_eq_zero hn
      exact absurd hw (h w)
    · exact absurd (by simp [vLin, e0, e1]) (h 0)
  · intro h w hw
    exact vLin_ne_zero_of_condP h w hw

/-- The zero set of `v̇_Lin` is all of `ℝ` iff the agent is fully indifferent. -/
theorem zeroSet_vLin_eq_univ_iff (Δ₀ Δ₁ : ℝ) :
    {w | vLin Δ₀ Δ₁ w = 0} = univ ↔ Δ₀ = 0 ∧ Δ₁ = 0 := by
  rw [eq_univ_iff_forall]
  constructor
  · intro h
    rcases trichotomy Δ₀ Δ₁ with hp | hn | he
    · exact absurd (h 0) (vLin_ne_zero_of_condP hp 0)
    · obtain ⟨w, -, huniq⟩ := existsUnique_vLin_eq_zero hn
      have := (huniq 0 (h 0)).trans (huniq 1 (h 1)).symm
      norm_num at this
    · exact he
  · rintro ⟨e0, e1⟩ w
    simp [vLin, e0, e1]

/-- Appendix A, Part II Step 1: the linear model has exactly one interior nullcline for agent
`i` iff `Δ₀ⁱΔ₁ⁱ < 0`. -/
theorem existsUnique_vLin_eq_zero_iff (Δ₀ Δ₁ : ℝ) :
    (∃! w, vLin Δ₀ Δ₁ w = 0) ↔ Δ₀ * Δ₁ < 0 := by
  refine ⟨fun h => ?_, existsUnique_vLin_eq_zero⟩
  obtain ⟨w, hw, huniq⟩ := h
  rcases trichotomy Δ₀ Δ₁ with hp | hn | ⟨e0, e1⟩
  · exact absurd hw (vLin_ne_zero_of_condP hp w)
  · exact hn
  · have h1 := huniq (w + 1) (by simp [vLin, e0, e1])
    linarith

/-- Appendix A, Part III, linear model: "agent `i`'s velocity either vanishes identically (full
indifference) or possesses an interior zero if and only if `Δ₀ⁱΔ₁ⁱ < 0`". -/
theorem exists_vLin_eq_zero_iff_of_not_indifferent (h : ¬ (Δ₀ = 0 ∧ Δ₁ = 0)) :
    (∃ w, vLin Δ₀ Δ₁ w = 0) ↔ Δ₀ * Δ₁ < 0 := by
  refine ⟨fun ⟨w, hw⟩ => ?_, fun hn => (existsUnique_vLin_eq_zero hn).exists⟩
  rcases trichotomy Δ₀ Δ₁ with hp | hn | he
  · exact absurd hw (vLin_ne_zero_of_condP hp w)
  · exact hn
  · exact absurd he h

/-- Appendix A, Part II Step 1: "both models contain exactly one interior nullcline for agent `i`
if and only if `Δ₀ⁱΔ₁ⁱ < 0`". -/
theorem existsUnique_vLog_iff_vLin (Δ₀ Δ₁ : ℝ) :
    (∃! w, vLog Δ₀ Δ₁ w = 0) ↔ ∃! w, vLin Δ₀ Δ₁ w = 0 := by
  rw [existsUnique_vLog_eq_zero_iff, existsUnique_vLin_eq_zero_iff]

/-- The log-linear velocity has a zero iff `𝒫_i` fails. -/
theorem exists_vLog_eq_zero_iff_not_condP (a : Payoffs) :
    (∃ w, vLog a.Δ₀ a.Δ₁ w = 0) ↔ ¬ a.CondP := by
  unfold Payoffs.CondP
  rw [← zeroSet_vLog_eq_empty_iff, ← Ne, ← nonempty_iff_ne_empty]
  rfl

/-- The linear velocity has a zero iff `𝒫_i` fails. -/
theorem exists_vLin_eq_zero_iff_not_condP (a : Payoffs) :
    (∃ w, vLin a.Δ₀ a.Δ₁ w = 0) ↔ ¬ a.CondP := by
  unfold Payoffs.CondP
  rw [← zeroSet_vLin_eq_empty_iff, ← Ne, ← nonempty_iff_ne_empty]
  rfl

/-- The zero set of `v̇_Log` of agent `a` is empty iff `a` satisfies `𝒫_i` (eq. (8)). -/
theorem zeroSet_vLog_eq_empty_iff_condP (a : Payoffs) :
    {w | vLog a.Δ₀ a.Δ₁ w = 0} = ∅ ↔ a.CondP :=
  zeroSet_vLog_eq_empty_iff a.Δ₀ a.Δ₁

/-- The zero set of `v̇_Lin` of agent `a` is empty iff `a` satisfies `𝒫_i` (eq. (8)). -/
theorem zeroSet_vLin_eq_empty_iff_condP (a : Payoffs) :
    {w | vLin a.Δ₀ a.Δ₁ w = 0} = ∅ ↔ a.CondP :=
  zeroSet_vLin_eq_empty_iff a.Δ₀ a.Δ₁

end ZeroCounting

/-! ## Rest points (Theorem 3.1, Appendix A Part III) -/

section RestPoints

lemma fieldLog_eq_zero_iff (G : Game) (z : ℝ × ℝ) :
    G.fieldLog z = 0 ↔ vLog G.A.Δ₀ G.A.Δ₁ z.2 = 0 ∧ vLog G.B.Δ₀ G.B.Δ₁ z.1 = 0 := by
  unfold Game.fieldLog decoupled
  rw [Prod.ext_iff]
  rfl

lemma fieldLin_eq_zero_iff (G : Game) (z : ℝ × ℝ) :
    G.fieldLin z = 0 ↔ vLin G.A.Δ₀ G.A.Δ₁ z.2 = 0 ∧ vLin G.B.Δ₀ G.B.Δ₁ z.1 = 0 := by
  unfold Game.fieldLin decoupled
  rw [Prod.ext_iff]
  rfl

/-- Theorem 3.1: "Equivalently, `𝒟` is the set of games with no interior rest point under
either model", for the log-linear model in log-odds coordinates. Appendix A, Part III: "a joint
interior rest point therefore exists if and only if every agent fails `𝒫_i`". -/
theorem inD_iff_not_exists_fieldLog_eq_zero (G : Game) : G.InD ↔ ¬ ∃ z, G.fieldLog z = 0 := by
  have : (∃ z, G.fieldLog z = 0) ↔ ¬ G.A.CondP ∧ ¬ G.B.CondP := by
    rw [← exists_vLog_eq_zero_iff_not_condP, ← exists_vLog_eq_zero_iff_not_condP]
    constructor
    · rintro ⟨z, hz⟩
      rw [fieldLog_eq_zero_iff] at hz
      exact ⟨⟨z.2, hz.1⟩, ⟨z.1, hz.2⟩⟩
    · rintro ⟨⟨w, hw⟩, ⟨v, hv⟩⟩
      exact ⟨(v, w), (fieldLog_eq_zero_iff G (v, w)).mpr ⟨hw, hv⟩⟩
  rw [this, not_and_or, not_not, not_not]
  rfl

/-- Theorem 3.1: "Equivalently, `𝒟` is the set of games with no interior rest point under
either model", for the linear model in log-odds coordinates. -/
theorem inD_iff_not_exists_fieldLin_eq_zero (G : Game) : G.InD ↔ ¬ ∃ z, G.fieldLin z = 0 := by
  have : (∃ z, G.fieldLin z = 0) ↔ ¬ G.A.CondP ∧ ¬ G.B.CondP := by
    rw [← exists_vLin_eq_zero_iff_not_condP, ← exists_vLin_eq_zero_iff_not_condP]
    constructor
    · rintro ⟨z, hz⟩
      rw [fieldLin_eq_zero_iff] at hz
      exact ⟨⟨z.2, hz.1⟩, ⟨z.1, hz.2⟩⟩
    · rintro ⟨⟨w, hw⟩, ⟨v, hv⟩⟩
      exact ⟨(v, w), (fieldLin_eq_zero_iff G (v, w)).mpr ⟨hw, hv⟩⟩
  rw [this, not_and_or, not_not, not_not]
  rfl

/-- The two models have interior rest points for the same games. -/
theorem exists_fieldLog_eq_zero_iff_exists_fieldLin_eq_zero (G : Game) :
    (∃ z, G.fieldLog z = 0) ↔ ∃ z, G.fieldLin z = 0 := by
  rw [← not_iff_not, ← inD_iff_not_exists_fieldLog_eq_zero,
    ← inD_iff_not_exists_fieldLin_eq_zero]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `(x, y)` is an interior rest point of the coupled replicator dynamics eq. (3) with
fitnesses `f^A`, `f^B`: both strategies are in the open simplices and both right-hand sides of
eq. (3) vanish. -/
def IsInteriorRestPoint (fA : (ι → ℝ) → (κ → ℝ) → ι → ℝ) (fB : (ι → ℝ) → (κ → ℝ) → κ → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  x ∈ openSimplex ι ∧ y ∈ openSimplex κ ∧ replicatorField (fA x y) x = 0 ∧
    replicatorField (fB x y) y = 0

/-- For two strategies, the replicator field vanishes at an interior point iff the two
fitnesses are equal. -/
lemma replicatorField_eq_zero_iff {f x : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2)) :
    replicatorField f x = 0 ↔ f 0 = f 1 := by
  obtain ⟨hpos, hsum⟩ := hx
  rw [Fin.sum_univ_two] at hsum
  have h0 := hpos 0
  have h1 := hpos 1
  unfold replicatorField
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Fin.sum_univ_two, Pi.zero_apply, mul_eq_zero, h0.ne', h1.ne', false_or]
  constructor
  · rintro ⟨e, -⟩
    have : x 1 * (f 0 - f 1) = 0 := by
      have hx0 : x 0 = 1 - x 1 := by linarith
      rw [hx0] at e
      linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h h1.ne'
    · linarith
  · intro e
    rw [e]
    constructor
    · have : f 1 - (x 0 * f 1 + x 1 * f 1) = f 1 * (1 - (x 0 + x 1)) := by ring
      rw [this, hsum, sub_self, mul_zero]
    · have : f 1 - (x 0 * f 1 + x 1 * f 1) = f 1 * (1 - (x 0 + x 1)) := by ring
      rw [this, hsum, sub_self, mul_zero]

/-- `(Ay)₁ - (Ay)₂ = -Δ₀ y₁ - Δ₁ y₂` (Section 3.2). -/
lemma linFit_sub (a : Payoffs) (y : Fin 2 → ℝ) :
    linFit a.toMatrix y 0 - linFit a.toMatrix y 1 = -a.Δ₀ * y 0 - a.Δ₁ * y 1 := by
  simp only [linFit, Matrix.mulVec, dotProduct, Fin.sum_univ_two, toMatrix_zero_zero,
    toMatrix_zero_one, toMatrix_one_zero, toMatrix_one_one, Payoffs.Δ₀, Payoffs.Δ₁]
  ring

/-- `(A ln y)₁ - (A ln y)₂ = -Δ₀ ln y₁ - Δ₁ ln y₂` (Section 3.2). -/
lemma logFit_sub (a : Payoffs) (y : Fin 2 → ℝ) :
    logFit a.toMatrix y 0 - logFit a.toMatrix y 1 =
      -a.Δ₀ * Real.log (y 0) - a.Δ₁ * Real.log (y 1) := by
  simp only [logFit, Fin.sum_univ_two, toMatrix_zero_zero, toMatrix_zero_one, toMatrix_one_zero,
    toMatrix_one_one, Payoffs.Δ₀, Payoffs.Δ₁]
  ring

/-- The open simplex `𝓢°₂` is parametrised by the log-odds: `y = (σ(w), 1 - σ(w))`. -/
lemma exists_openSimplex_iff {p : ℝ → ℝ → Prop} :
    (∃ y ∈ openSimplex (Fin 2), p (y 0) (y 1)) ↔ ∃ w, p (Real.sigmoid w) (1 - Real.sigmoid w) := by
  constructor
  · rintro ⟨y, ⟨hpos, hsum⟩, hp⟩
    rw [Fin.sum_univ_two] at hsum
    have hy : y 0 ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨hpos 0, by linarith [hpos 1]⟩
    obtain ⟨w, hw⟩ := hy
    refine ⟨w, ?_⟩
    rw [hw, show 1 - y 0 = y 1 by linarith]
    exact hp
  · rintro ⟨w, hp⟩
    refine ⟨![Real.sigmoid w, 1 - Real.sigmoid w], ⟨?_, ?_⟩, hp⟩
    · rw [Fin.forall_fin_two]
      exact ⟨Real.sigmoid_pos w, by simp [Real.sigmoid_lt_one w]⟩
    · simp

/-- Theorem 3.1: "Equivalently, `𝒟` is the set of games with no interior rest point under
either model", for the linear model eq. (4) on the joint strategy manifold `𝓜`. -/
theorem inD_iff_not_exists_interiorRestPoint_lin (G : Game) :
    G.InD ↔ ¬ ∃ x y, IsInteriorRestPoint (fun _ y => linFit G.A.toMatrix y)
      (fun x _ => linFit G.B.toMatrix x) x y := by
  have key : ∀ a : Payoffs, (∃ y ∈ openSimplex (Fin 2),
      linFit a.toMatrix y 0 = linFit a.toMatrix y 1) ↔ ∃ w, vLin a.Δ₀ a.Δ₁ w = 0 := by
    intro a
    have : ∀ y : Fin 2 → ℝ, linFit a.toMatrix y 0 = linFit a.toMatrix y 1 ↔
        -a.Δ₀ * y 0 - a.Δ₁ * y 1 = 0 := by
      intro y
      rw [← linFit_sub, sub_eq_zero]
    simp only [this]
    exact exists_openSimplex_iff (p := fun u v => -a.Δ₀ * u - a.Δ₁ * v = 0)
  rw [inD_iff_not_exists_fieldLin_eq_zero, not_iff_not]
  constructor
  · rintro ⟨z, hz⟩
    rw [fieldLin_eq_zero_iff] at hz
    obtain ⟨y, hy, hy'⟩ := (key G.A).mpr ⟨z.2, hz.1⟩
    obtain ⟨x, hx, hx'⟩ := (key G.B).mpr ⟨z.1, hz.2⟩
    exact ⟨x, y, hx, hy, (replicatorField_eq_zero_iff hx).mpr hy',
      (replicatorField_eq_zero_iff hy).mpr hx'⟩
  · rintro ⟨x, y, hx, hy, hA, hB⟩
    obtain ⟨w, hw⟩ := (key G.A).mp ⟨y, hy, (replicatorField_eq_zero_iff hx).mp hA⟩
    obtain ⟨v, hv⟩ := (key G.B).mp ⟨x, hx, (replicatorField_eq_zero_iff hy).mp hB⟩
    exact ⟨(v, w), (fieldLin_eq_zero_iff G (v, w)).mpr ⟨hw, hv⟩⟩

/-- Theorem 3.1: "Equivalently, `𝒟` is the set of games with no interior rest point under
either model", for the log-linear model eq. (5) on the joint strategy manifold `𝓜`. -/
theorem inD_iff_not_exists_interiorRestPoint_log (G : Game) :
    G.InD ↔ ¬ ∃ x y, IsInteriorRestPoint (fun _ y => logFit G.A.toMatrix y)
      (fun x _ => logFit G.B.toMatrix x) x y := by
  have key : ∀ a : Payoffs, (∃ y ∈ openSimplex (Fin 2),
      logFit a.toMatrix y 0 = logFit a.toMatrix y 1) ↔ ∃ w, vLog a.Δ₀ a.Δ₁ w = 0 := by
    intro a
    have : ∀ y : Fin 2 → ℝ, logFit a.toMatrix y 0 = logFit a.toMatrix y 1 ↔
        -a.Δ₀ * Real.log (y 0) - a.Δ₁ * Real.log (y 1) = 0 := by
      intro y
      rw [← logFit_sub, sub_eq_zero]
    simp only [this]
    exact exists_openSimplex_iff
      (p := fun u v => -a.Δ₀ * Real.log u - a.Δ₁ * Real.log v = 0)
  rw [inD_iff_not_exists_fieldLog_eq_zero, not_iff_not]
  constructor
  · rintro ⟨z, hz⟩
    rw [fieldLog_eq_zero_iff] at hz
    obtain ⟨y, hy, hy'⟩ := (key G.A).mpr ⟨z.2, hz.1⟩
    obtain ⟨x, hx, hx'⟩ := (key G.B).mpr ⟨z.1, hz.2⟩
    exact ⟨x, y, hx, hy, (replicatorField_eq_zero_iff hx).mpr hy',
      (replicatorField_eq_zero_iff hy).mpr hx'⟩
  · rintro ⟨x, y, hx, hy, hA, hB⟩
    obtain ⟨w, hw⟩ := (key G.A).mp ⟨y, hy, (replicatorField_eq_zero_iff hx).mp hA⟩
    obtain ⟨v, hv⟩ := (key G.B).mp ⟨x, hx, (replicatorField_eq_zero_iff hy).mp hB⟩
    exact ⟨(v, w), (fieldLog_eq_zero_iff G (v, w)).mpr ⟨hw, hv⟩⟩

end RestPoints

/-! ## Corollary 3.1: taxonomy of games -/

section Taxonomy

variable (a : Payoffs)

/-- The Prisoner's Dilemma ordering `T > R > P > S` (Strategy 1 is cooperation). -/
def IsPrisonersDilemma : Prop := a.R < a.T ∧ a.P < a.R ∧ a.S < a.P

/-- The Deadlock ordering `T > P > R > S`. -/
def IsDeadlock : Prop := a.P < a.T ∧ a.R < a.P ∧ a.S < a.R

/-- Harmony: `R > T` and `S > P` (cooperation dominates; this contains the ordering
`R > T > S > P`). -/
def IsHarmony : Prop := a.T < a.R ∧ a.P < a.S

/-- A coordination-type agent, Corollary 3.1 (1): `R > T` and `P > S`. -/
def IsCoordination : Prop := a.T < a.R ∧ a.S < a.P

/-- An anti-coordination-type agent, Corollary 3.1 (2): `T > R` and `S > P`. -/
def IsAntiCoordination : Prop := a.R < a.T ∧ a.P < a.S

/-- Corollary 3.1 (3), a cyclic game: "Agent A seeks to coordinate ... Agent B seeks to
anti-coordinate". -/
def IsCyclic (G : Game) : Prop := IsCoordination G.A ∧ IsAntiCoordination G.B

variable {a}

/-- In the Prisoner's Dilemma Strategy 2 (defection) is strictly dominant: `Δ₀, Δ₁ > 0`. -/
theorem IsPrisonersDilemma.strictlyDominant (h : IsPrisonersDilemma a) :
    StrictlyDominant a.toMatrix 1 :=
  (strictlyDominant_two_iff a).mpr
    ⟨by unfold Payoffs.Δ₀; linarith [h.1], by unfold Payoffs.Δ₁; linarith [h.2.1, h.2.2]⟩

/-- In Deadlock Strategy 2 is strictly dominant: `Δ₀, Δ₁ > 0`. -/
theorem IsDeadlock.strictlyDominant (h : IsDeadlock a) : StrictlyDominant a.toMatrix 1 :=
  (strictlyDominant_two_iff a).mpr
    ⟨by unfold Payoffs.Δ₀; linarith [h.1, h.2.1], by unfold Payoffs.Δ₁; linarith [h.2.1, h.2.2]⟩

/-- In Harmony Strategy 1 (cooperation) is strictly dominant: `Δ₀, Δ₁ < 0`. -/
theorem IsHarmony.strictlyDominant (h : IsHarmony a) : StrictlyDominant a.toMatrix 0 :=
  (strictlyDominant_one_iff a).mpr
    ⟨by unfold Payoffs.Δ₀; linarith [h.1], by unfold Payoffs.Δ₁; linarith [h.2]⟩

/-- Corollary 3.1: the Prisoner's Dilemma ordering `T > R > P > S` gives `Δ₀, Δ₁ > 0`, hence
`Δ₀Δ₁ > 0`. -/
theorem IsPrisonersDilemma.mul_pos (h : IsPrisonersDilemma a) :
    0 < a.Δ₀ ∧ 0 < a.Δ₁ ∧ 0 < a.Δ₀ * a.Δ₁ := by
  obtain ⟨h0, h1⟩ := (strictlyDominant_two_iff a).mp h.strictlyDominant
  exact ⟨h0, h1, _root_.mul_pos h0 h1⟩

/-- Corollary 3.1: the Deadlock ordering `T > P > R > S` gives `Δ₀, Δ₁ > 0`, hence
`Δ₀Δ₁ > 0`. -/
theorem IsDeadlock.mul_pos (h : IsDeadlock a) : 0 < a.Δ₀ ∧ 0 < a.Δ₁ ∧ 0 < a.Δ₀ * a.Δ₁ := by
  obtain ⟨h0, h1⟩ := (strictlyDominant_two_iff a).mp h.strictlyDominant
  exact ⟨h0, h1, _root_.mul_pos h0 h1⟩

/-- Corollary 3.1: Harmony (`R > T`, `S > P`) gives `Δ₀, Δ₁ < 0`, hence `Δ₀Δ₁ > 0`. -/
theorem IsHarmony.mul_pos (h : IsHarmony a) : a.Δ₀ < 0 ∧ a.Δ₁ < 0 ∧ 0 < a.Δ₀ * a.Δ₁ := by
  obtain ⟨h0, h1⟩ := (strictlyDominant_one_iff a).mp h.strictlyDominant
  exact ⟨h0, h1, mul_pos_of_neg_of_neg h0 h1⟩

/-- Corollary 3.1: "For any single agent `i` with a strictly dominant pure strategy, the
boundary incentives point in the same direction: `Δ₀ⁱ` and `Δ₁ⁱ` share the same strict sign.
Therefore, their product is positive: `Δ₀ⁱ·Δ₁ⁱ > 0`." -/
theorem mul_pos_of_strictlyDominant {i : Fin 2} (h : StrictlyDominant a.toMatrix i) :
    0 < a.Δ₀ * a.Δ₁ :=
  (mul_pos_iff_exists_strictlyDominant a).mpr ⟨i, h⟩

/-- Corollary 3.1: "Any game containing a strictly dominant strategy belongs to `𝒟`" (a strictly
dominant strategy of either agent suffices). -/
theorem inD_of_exists_strictlyDominant (G : Game)
    (h : (∃ i, StrictlyDominant G.A.toMatrix i) ∨ ∃ i, StrictlyDominant G.B.toMatrix i) :
    G.InD := by
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl (Or.inl (mul_pos_of_strictlyDominant hi))
  · exact Or.inr (Or.inl (mul_pos_of_strictlyDominant hi))

/-- Corollary 3.1: "Set `𝒟` ... contains every strict-dominance game (Prisoner's Dilemma, ...)";
one agent with the ordering `T > R > P > S` suffices. -/
theorem inD_of_prisonersDilemma (G : Game)
    (h : IsPrisonersDilemma G.A ∨ IsPrisonersDilemma G.B) : G.InD :=
  inD_of_exists_strictlyDominant G (h.imp (fun h => ⟨1, h.strictlyDominant⟩)
    (fun h => ⟨1, h.strictlyDominant⟩))

/-- Corollary 3.1: Deadlock games (`T > P > R > S`) are in `𝒟`. -/
theorem inD_of_deadlock (G : Game) (h : IsDeadlock G.A ∨ IsDeadlock G.B) : G.InD :=
  inD_of_exists_strictlyDominant G (h.imp (fun h => ⟨1, h.strictlyDominant⟩)
    (fun h => ⟨1, h.strictlyDominant⟩))

/-- Corollary 3.1: Harmony games (`R > T`, `S > P`) are in `𝒟`. -/
theorem inD_of_harmony (G : Game) (h : IsHarmony G.A ∨ IsHarmony G.B) : G.InD :=
  inD_of_exists_strictlyDominant G (h.imp (fun h => ⟨0, h.strictlyDominant⟩)
    (fun h => ⟨0, h.strictlyDominant⟩))

/-- Corollary 3.1: "conversely, by the characterisation in Theorem 3.1, every game in `𝒟`
contains a weakly dominant pure strategy for some agent". -/
theorem exists_weaklyDominant_of_inD (G : Game) (h : G.InD) :
    (∃ i, WeaklyDominant G.A.toMatrix i) ∨ ∃ i, WeaklyDominant G.B.toMatrix i :=
  (inD_iff_exists_weaklyDominant G).mp h

theorem isCoordination_iff : IsCoordination a ↔ a.Δ₀ < 0 ∧ 0 < a.Δ₁ := by
  unfold IsCoordination Payoffs.Δ₀ Payoffs.Δ₁
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem isAntiCoordination_iff : IsAntiCoordination a ↔ 0 < a.Δ₀ ∧ a.Δ₁ < 0 := by
  unfold IsAntiCoordination Payoffs.Δ₀ Payoffs.Δ₁
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Corollary 3.1 (1): "For both agents, `R > T ⟹ Δ₀ < 0` and `P > S ⟹ Δ₁ > 0`, making
`Δ₀ · Δ₁ < 0`." -/
theorem IsCoordination.mul_neg (h : IsCoordination a) :
    a.Δ₀ < 0 ∧ 0 < a.Δ₁ ∧ a.Δ₀ * a.Δ₁ < 0 := by
  obtain ⟨h0, h1⟩ := isCoordination_iff.mp h
  exact ⟨h0, h1, mul_neg_of_neg_of_pos h0 h1⟩

/-- Corollary 3.1 (2): "For both agents, `T > R ⟹ Δ₀ > 0` and `S > P ⟹ Δ₁ < 0`, making
`Δ₀ · Δ₁ < 0`." -/
theorem IsAntiCoordination.mul_neg (h : IsAntiCoordination a) :
    0 < a.Δ₀ ∧ a.Δ₁ < 0 ∧ a.Δ₀ * a.Δ₁ < 0 := by
  obtain ⟨h0, h1⟩ := isAntiCoordination_iff.mp h
  exact ⟨h0, h1, mul_neg_of_pos_of_neg h0 h1⟩

lemma not_condP_of_mul_neg (h : a.Δ₀ * a.Δ₁ < 0) : ¬ a.CondP := by
  rintro (h' | ⟨h', -⟩) <;> linarith

/-- Corollary 3.1 (1): coordination games are in `ℰ`. -/
theorem not_inD_of_coordination (G : Game) (hA : IsCoordination G.A)
    (hB : IsCoordination G.B) : ¬ G.InD := by
  rintro (h | h)
  · exact not_condP_of_mul_neg hA.mul_neg.2.2 h
  · exact not_condP_of_mul_neg hB.mul_neg.2.2 h

/-- Corollary 3.1 (2): anti-coordination games are in `ℰ`. -/
theorem not_inD_of_antiCoordination (G : Game) (hA : IsAntiCoordination G.A)
    (hB : IsAntiCoordination G.B) : ¬ G.InD := by
  rintro (h | h)
  · exact not_condP_of_mul_neg hA.mul_neg.2.2 h
  · exact not_condP_of_mul_neg hB.mul_neg.2.2 h

/-- Corollary 3.1 (3): cyclic games are in `ℰ`. -/
theorem not_inD_of_cyclic (G : Game) (h : IsCyclic G) : ¬ G.InD := by
  rintro (h' | h')
  · exact not_condP_of_mul_neg h.1.mul_neg.2.2 h'
  · exact not_condP_of_mul_neg h.2.mul_neg.2.2 h'

/-- An agent fails `𝒫_i` iff it is of coordination type, of anti-coordination type, or fully
indifferent. -/
theorem not_condP_iff (a : Payoffs) :
    ¬ a.CondP ↔ IsCoordination a ∨ IsAntiCoordination a ∨ FullyIndifferent a := by
  rw [isCoordination_iff, isAntiCoordination_iff, fullyIndifferent_iff]
  constructor
  · intro h
    rcases trichotomy a.Δ₀ a.Δ₁ with hp | hn | he
    · exact absurd hp h
    · rcases mul_neg_iff.mp hn with hh | hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inl hh
    · exact Or.inr (Or.inr he)
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact not_condP_of_mul_neg (mul_neg_of_neg_of_pos h0 h1)
    · exact not_condP_of_mul_neg (mul_neg_of_pos_of_neg h0 h1)
    · rintro (h | ⟨-, h⟩)
      · rw [h0, zero_mul] at h; exact lt_irrefl _ h
      · exact h (by rw [h0, h1])

/-- The set `ℰ`, agent by agent: a game is in `ℰ` iff each agent is of coordination type, of
anti-coordination type, or fully indifferent. -/
theorem not_inD_iff (G : Game) :
    ¬ G.InD ↔ (IsCoordination G.A ∨ IsAntiCoordination G.A ∨ FullyIndifferent G.A) ∧
      (IsCoordination G.B ∨ IsAntiCoordination G.B ∨ FullyIndifferent G.B) := by
  unfold Game.InD
  rw [not_or, not_condP_iff, not_condP_iff]

/-- Corollary 3.1, the wording "Set `ℰ` ... consists of (1) ..., (2) ..., (3) ...", taken
literally with the agents in the printed roles: the game in which Agent A anti-coordinates and
Agent B coordinates lies in `ℰ` and in none of the three classes as printed. This witness is the
cyclic class (3) with the agents exchanged (`Game.exchangeAgents` of `Symmetry.lean`), so it is
an artefact of fixing the roles; the paper relabels agents freely (Appendix A, Part I). The
games that no relabelling brings into the three numbered classes are those with a fully
indifferent agent, which the corollary lists separately:
`exists_not_inD_indifferent_outside_classes`. -/
theorem exists_not_inD_outside_classes :
    ∃ G : Game, ¬ G.InD ∧ ¬ (IsCoordination G.A ∧ IsCoordination G.B) ∧
      ¬ (IsAntiCoordination G.A ∧ IsAntiCoordination G.B) ∧ ¬ IsCyclic G := by
  refine ⟨⟨⟨0, 1, 1, 0⟩, ⟨1, 0, 0, 1⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [not_inD_iff]
    refine ⟨Or.inr (Or.inl ?_), Or.inl ?_⟩ <;> norm_num [IsCoordination, IsAntiCoordination]
  · rintro ⟨h, -⟩; norm_num [IsCoordination] at h
  · rintro ⟨-, h⟩; norm_num [IsAntiCoordination] at h
  · rintro ⟨h, -⟩; norm_num [IsCoordination] at h

/-- The game belongs to one of the three classes listed for `ℰ` in Corollary 3.1, with the
agents in the printed roles: (1) both agents coordinate, (2) both anti-coordinate, (3) Agent A
coordinates and Agent B anti-coordinates (`IsCyclic`). -/
def InPrintedClasses (G : Game) : Prop :=
  (IsCoordination G.A ∧ IsCoordination G.B) ∨
    (IsAntiCoordination G.A ∧ IsAntiCoordination G.B) ∨ IsCyclic G

/-- One relabelling step of `Symmetry.lean`: exchange the two agents (`Game.exchangeAgents`),
relabel Agent A's strategies (`Game.relabelA`), or relabel Agent B's strategies
(`Game.relabelB`). Its reflexive-transitive closure relates a game to every game obtained from it
by relabelling agents and strategies. -/
def RelabelStep (G G' : Game) : Prop :=
  G' = G.exchangeAgents ∨ G' = G.relabelA ∨ G' = G.relabelB

lemma fullyIndifferent_exchangeRows_iff (a : Payoffs) :
    FullyIndifferent a.exchangeRows ↔ FullyIndifferent a := by
  rw [fullyIndifferent_iff, fullyIndifferent_iff, Payoffs.Δ₀_exchangeRows,
    Payoffs.Δ₁_exchangeRows, neg_eq_zero, neg_eq_zero]

lemma fullyIndifferent_exchangeCols_iff (a : Payoffs) :
    FullyIndifferent a.exchangeCols ↔ FullyIndifferent a := by
  rw [fullyIndifferent_iff, fullyIndifferent_iff, Payoffs.Δ₀_exchangeCols,
    Payoffs.Δ₁_exchangeCols, and_comm]

/-- A fully indifferent agent is neither of coordination nor of anti-coordination type. -/
lemma not_coordination_of_fullyIndifferent {a : Payoffs} (h : FullyIndifferent a) :
    ¬ IsCoordination a ∧ ¬ IsAntiCoordination a := by
  rw [fullyIndifferent_iff] at h
  rw [isCoordination_iff, isAntiCoordination_iff, h.1, h.2]
  exact ⟨fun h' => lt_irrefl 0 h'.1, fun h' => lt_irrefl 0 h'.1⟩

/-- A game with a fully indifferent agent is in none of the three printed classes. -/
lemma not_inPrintedClasses_of_fullyIndifferent {G : Game}
    (h : FullyIndifferent G.A ∨ FullyIndifferent G.B) : ¬ InPrintedClasses G := by
  have hA := not_coordination_of_fullyIndifferent (a := G.A)
  have hB := not_coordination_of_fullyIndifferent (a := G.B)
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases h with h | h
  · exact (hA h).1 h1
  · exact (hB h).1 h2
  · exact (hA h).2 h1
  · exact (hB h).2 h2
  · exact (hA h).1 h1
  · exact (hB h).2 h2

/-- Being in `ℰ` with a fully indifferent agent is invariant under every relabelling step. -/
lemma relabelStep_preserves {G G' : Game} (hs : RelabelStep G G')
    (h : ¬ G.InD ∧ (FullyIndifferent G.A ∨ FullyIndifferent G.B)) :
    ¬ G'.InD ∧ (FullyIndifferent G'.A ∨ FullyIndifferent G'.B) := by
  obtain ⟨hD, hI⟩ := h
  rcases hs with rfl | rfl | rfl
  · exact ⟨by rwa [Game.inD_exchangeAgents_iff], hI.symm⟩
  · refine ⟨by rwa [Game.inD_relabelA_iff], ?_⟩
    simp only [Game.relabelA, fullyIndifferent_exchangeRows_iff,
      fullyIndifferent_exchangeCols_iff]
    exact hI
  · refine ⟨by rwa [Game.inD_relabelB_iff], ?_⟩
    simp only [Game.relabelB, fullyIndifferent_exchangeRows_iff,
      fullyIndifferent_exchangeCols_iff]
    exact hI

/-- **Corollary 3.1, "Set `ℰ` (topologically equivalent flows) consists of the games in which
some agent is fully indifferent (`Δ₀ⁱ = Δ₁ⁱ = 0`) and neither agent satisfies `𝒫_i`, together
with (1) coordination games (Stag Hunt) ... (2) anti-coordination games (Chicken) ... (3) cyclic
games (Matching Pennies)"**: the first clause is needed, since the three numbered classes do not
exhaust `ℰ`, even up to relabelling. The game with Agent A fully
indifferent (`R = S = T = P = 0`) and Agent B the Stag Hunt agent `(5, 0, 3, 3)` lies in `ℰ`,
and so does every game obtained from it by exchanging the agents and/or relabelling either
agent's strategies (any finite sequence of the relabellings `Game.exchangeAgents`,
`Game.relabelA`, `Game.relabelB` of `Symmetry.lean`); every such game still has a fully
indifferent agent and is in none of the three numbered classes. The exact description of `ℰ` is
`not_inD_iff`: each agent is of coordination type, of anti-coordination type, or fully
indifferent. -/
theorem exists_not_inD_indifferent_outside_classes :
    ∃ G : Game, FullyIndifferent G.A ∧ IsCoordination G.B ∧
      ∀ G' : Game, Relation.ReflTransGen RelabelStep G G' →
        ¬ G'.InD ∧ (FullyIndifferent G'.A ∨ FullyIndifferent G'.B) ∧ ¬ InPrintedClasses G' := by
  have hA : FullyIndifferent (⟨0, 0, 0, 0⟩ : Payoffs) := by
    rw [fullyIndifferent_iff]; norm_num [Payoffs.Δ₀, Payoffs.Δ₁]
  have hB : IsCoordination (⟨5, 0, 3, 3⟩ : Payoffs) := by norm_num [IsCoordination]
  refine ⟨⟨⟨0, 0, 0, 0⟩, ⟨5, 0, 3, 3⟩⟩, hA, hB, fun G' hG' => ?_⟩
  have key : ¬ G'.InD ∧ (FullyIndifferent G'.A ∨ FullyIndifferent G'.B) := by
    induction hG' with
    | refl => exact ⟨(not_inD_iff _).2 ⟨Or.inr (Or.inr hA), Or.inl hB⟩, Or.inl hA⟩
    | tail _ hs ih => exact relabelStep_preserves hs ih
  exact ⟨key.1, key.2, not_inPrintedClasses_of_fullyIndifferent key.2⟩

/-- Corollary 3.1, "Any game containing a strictly dominant strategy belongs to `𝒟`" (that is
`inD_of_exists_strictlyDominant`), extends to weakly dominant strategies in the sense of
`RowDominates` (`inD_iff_exists_weaklyDominant`), but not to weak dominance read as entrywise
`≥` without a strict entry: a fully indifferent agent has such a strategy, and the game with
Agent A fully indifferent and Agent B of coordination type lies in `ℰ`. -/
theorem exists_weaklyDominantLe_not_inD :
    ∃ G : Game, (∃ i, WeaklyDominantLe G.A.toMatrix i) ∧ ¬ G.InD := by
  refine ⟨⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩⟩, ⟨0, ?_⟩, ?_⟩
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [Payoffs.toMatrix]
  · rw [not_inD_iff]
    refine ⟨Or.inr (Or.inr ?_), Or.inl ?_⟩
    · rw [fullyIndifferent_iff]
      norm_num [Payoffs.Δ₀, Payoffs.Δ₁]
    · norm_num [IsCoordination]

/-! ### The examples of the paper -/

/-- The Prisoner's Dilemma `(R, S, T, P) = (3, 0, 5, 1)` of Remark 2.2. -/
def pdExample : Payoffs := ⟨3, 0, 5, 1⟩

theorem pdExample_isPrisonersDilemma : IsPrisonersDilemma pdExample := by
  norm_num [IsPrisonersDilemma, pdExample]

theorem pdExample_Δ : pdExample.Δ₀ = 2 ∧ pdExample.Δ₁ = 1 := by
  norm_num [pdExample, Payoffs.Δ₀, Payoffs.Δ₁]

/-- The symmetric Prisoner's Dilemma `(3, 0, 5, 1)` lies in `𝒟`. -/
theorem pdGame_inD : (⟨pdExample, pdExample⟩ : Game).InD :=
  inD_of_prisonersDilemma _ (Or.inl pdExample_isPrisonersDilemma)

/-- The opponent of a zero-sum game, `B = -Aᵀ` written from B's perspective:
`R_B = -R_A`, `S_B = -T_A`, `T_B = -S_A`, `P_B = -P_A`. -/
def zeroSumOpponent (a : Payoffs) : Payoffs := ⟨-a.R, -a.T, -a.S, -a.P⟩

theorem zeroSumOpponent_toMatrix (a : Payoffs) :
    (zeroSumOpponent a).toMatrix = -(a.toMatrix).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Agent A of the Matching Pennies game of Figure 3: `R_A = P_A = 1`, `S_A = T_A = -1`. -/
def mpA : Payoffs := ⟨1, -1, -1, 1⟩

/-- The Matching Pennies game of Figure 3, `B = -Aᵀ`. -/
def mpGame : Game := ⟨mpA, zeroSumOpponent mpA⟩

theorem mpGame_B : mpGame.B = ⟨-1, 1, 1, -1⟩ := by
  simp [mpGame, zeroSumOpponent, mpA]

theorem mpGame_Δ :
    mpGame.A.Δ₀ = -2 ∧ mpGame.A.Δ₁ = 2 ∧ mpGame.B.Δ₀ = 2 ∧ mpGame.B.Δ₁ = -2 := by
  norm_num [mpGame, zeroSumOpponent, mpA, Payoffs.Δ₀, Payoffs.Δ₁]

/-- The Matching Pennies game of Figure 3 is cyclic in the sense of Corollary 3.1 (3) as
printed: Agent A coordinates (`R_A > T_A`, `P_A > S_A`) and Agent B anti-coordinates
(`T_B > R_B`, `S_B > P_B`). -/
theorem mpGame_isCyclic : IsCyclic mpGame := by
  norm_num [IsCyclic, IsCoordination, IsAntiCoordination, mpGame, zeroSumOpponent, mpA]

theorem mpGame_not_inD : ¬ mpGame.InD := not_inD_of_cyclic _ mpGame_isCyclic

end Taxonomy

end Characterisation

end DominanceInversion

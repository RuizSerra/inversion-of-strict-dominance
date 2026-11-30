import DominanceInversion.Defs
import DominanceInversion.ODE
import DominanceInversion.Replicator

/-!
# Dominance inversion (Section 2.5)

* `prop_2_3` : Proposition 2.3 (inversion of pure-strategy dominance), with its hypothesis
  `m ≥ 2` (an opponent with at least two actions); `prop_2_3_fails_one_action`,
  `prop_2_3_fails_one_action_trajectory`, `Inversion.logFit_sub_eq_zero_of_card_eq_one`: the
  hypothesis `m ≥ 2` cannot be dropped, since for `m = 1` the two log-linear fitnesses are
  equal; `prop_2_3_iff`: the hypothesis `m ≥ 2` is exactly what is needed.
* `cor_2_2` : Corollary 2.2 (elimination of strictly dominant strategies), with its
  hypothesis `n, m ≥ 2`; `cor_2_2_fails_one_strategy`: the hypothesis `n ≥ 2` cannot be
  dropped (for `n = 1` the hypothesis "strictly dominates every other strategy" is vacuous);
  `cor_2_2_needs_two_actions`: nor can the hypothesis `m ≥ 2`. The steps of
  the proof: `Inversion.sum_log_le`, `prod_le_inv_card_pow` (on the open simplex) and
  `prod_le_inv_card_pow_closed` (on the closed simplex) ("`Π_k y_k ≤ m^{−m}` on the simplex"),
  `Inversion.fit_gap_le` (`f_i^A − f_j^A ≤ δ_j Σ_k ln y_k ≤ −δ_j m ln m`), `cor_2_2_rate`
  ("`ln(x_i/x_j)` decreases at least linearly in `t`"), `cor_2_2_ratio` ("`x_i/x_j → 0` for
  every `j ≠ i`"). `cor_2_2_univ` : the same for trajectories defined for all real
  times (via `IsCoupledSolution.mono`); such trajectories exist from every interior start
  (`exists_logSolution_univ`).
* `exists_logSolution`, `logSolution_unique` : footnote 6 to Corollary 2.2, existence and
  uniqueness of interior trajectories of the log-linear model on `[0, ∞)` from every interior
  start; `logSolution_unique_Ico` : a trajectory on `[0, T)` is the restriction of that one (no
  exit from the interior in finite time); `exists_logSolution_univ` : existence of interior
  trajectories defined for all real times (backward in time through the log-linear model of
  `−A`, `−B`, `Inversion.isLogSolution_neg_comp_neg`); `exists_linSolution`,
  `linSolution_unique` : the same for the linear model on `[0, ∞)`;
  `Inversion.abs_excess_logFit_le` : the bound of footnote 6.
* `linFit_le_of_rowDominates`, `linFit_lt_of_rowDominates`, `linFit_lt_of_strictlyDominant` :
  "Entrywise row dominance is dominance against every pure opponent strategy and hence ...
  against every mixed strategy as well" (Section 2.5, after Corollary 2.2);
  `dominance_reversed` : the sentence of Section 2.5 before Proposition 2.3.

Conventions: `Real.log 0 = 0` in Mathlib, so every statement that takes the logarithm of a
probability restricts it to the open simplex.
-/

open Set Filter Topology

namespace DominanceInversion

namespace Inversion

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma nonempty_of_mem_openSimplex {y : κ → ℝ} (hy : y ∈ openSimplex κ) : Nonempty κ := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hy.2
  simp at this

lemma le_one_of_mem_openSimplex {y : κ → ℝ} (hy : y ∈ openSimplex κ) (k : κ) : y k ≤ 1 := by
  rw [← hy.2]
  exact Finset.single_le_sum (f := y) (fun l _ => (hy.1 l).le) (Finset.mem_univ k)

/-- On the open simplex of an agent with at least two actions every probability is below `1`. -/
lemma lt_one_of_mem_openSimplex (hm : 2 ≤ Fintype.card κ) {y : κ → ℝ} (hy : y ∈ openSimplex κ)
    (k : κ) : y k < 1 := by
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp hm
  obtain ⟨l, hl⟩ := exists_ne k
  classical
  have hle : y k + y l ≤ ∑ k, y k := by
    rw [← Finset.sum_pair (f := y) hl.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => (hy.1 i).le)
  linarith [hy.1 l, hy.2]

/-- "`ln y_k < 0` on the open simplex", for an opponent with at least two actions. -/
lemma log_neg_of_mem_openSimplex (hm : 2 ≤ Fintype.card κ) {y : κ → ℝ} (hy : y ∈ openSimplex κ)
    (k : κ) : Real.log (y k) < 0 :=
  Real.log_neg (hy.1 k) (lt_one_of_mem_openSimplex hm hy k)

lemma log_nonpos_of_mem_openSimplex {y : κ → ℝ} (hy : y ∈ openSimplex κ) (k : κ) :
    Real.log (y k) ≤ 0 :=
  Real.log_nonpos (hy.1 k).le (le_one_of_mem_openSimplex hy k)

/-- With one action the open simplex is the single point `y = 1`. -/
lemma eq_one_of_card_eq_one (hm : Fintype.card κ = 1) {y : κ → ℝ} (hy : y ∈ openSimplex κ)
    (k : κ) : y k = 1 := by
  obtain ⟨k₀, hk₀⟩ := Fintype.card_eq_one_iff.mp hm
  have hs : ∑ l, y l = y k :=
    Finset.sum_eq_single k (fun l _ hl => absurd ((hk₀ l).trans (hk₀ k).symm) hl)
      (fun h => absurd (Finset.mem_univ k) h)
  rw [← hs, hy.2]

omit [Fintype ι] in
/-- The difference of two log-linear fitnesses, eq. (5):
`f_i^A − f_j^A = Σ_k (A_ik − A_jk) ln y_k`. -/
lemma logFit_sub (A : Matrix ι κ ℝ) (y : κ → ℝ) (i j : ι) :
    logFit A y i - logFit A y j = ∑ k, (A i k - A j k) * Real.log (y k) := by
  simp only [logFit, sub_mul, Finset.sum_sub_distrib]

omit [Fintype ι] in
/-- With one opponent action every log-linear fitness vanishes on the open simplex, so no
strategy is ahead of another: `f_i^A − f_j^A = 0`. -/
lemma logFit_sub_eq_zero_of_card_eq_one (hm : Fintype.card κ = 1) (A : Matrix ι κ ℝ)
    {y : κ → ℝ} (hy : y ∈ openSimplex κ) (i j : ι) : logFit A y i - logFit A y j = 0 := by
  rw [logFit_sub]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [eq_one_of_card_eq_one hm hy k, Real.log_one, mul_zero]

/-- A constant pair of strategies at which both replicator fields vanish is an interior
trajectory of eq. (3) on any set of times. -/
lemma isCoupledSolution_const {fA : (ι → ℝ) → (κ → ℝ) → ι → ℝ}
    {fB : (ι → ℝ) → (κ → ℝ) → κ → ℝ} {s : Set ℝ} {x₀ : ι → ℝ} {y₀ : κ → ℝ}
    (hx₀ : x₀ ∈ openSimplex ι) (hy₀ : y₀ ∈ openSimplex κ)
    (hA : replicatorField (fA x₀ y₀) x₀ = 0) (hB : replicatorField (fB x₀ y₀) y₀ = 0) :
    IsCoupledSolution fA fB s (fun _ => x₀) (fun _ => y₀) where
  interior _ _ := ⟨hx₀, hy₀⟩
  derivA t _ := by rw [hA]; exact hasDerivWithinAt_const t s x₀
  derivB t _ := by rw [hB]; exact hasDerivWithinAt_const t s y₀

/-- The replicator field of a fitness vector that vanishes is zero. -/
lemma replicatorField_zero (x : ι → ℝ) : replicatorField (0 : ι → ℝ) x = 0 := by
  funext i
  simp [replicatorField]

end Inversion

open Inversion

section Prop23

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! Proposition 2.3 has the hypothesis `m ≥ 2` (`2 ≤ Fintype.card κ`), which the proof uses in
the step "`ln y_k < 0` on the open simplex because `m ≥ 2`". It cannot be dropped: for `m = 1`
the open simplex `𝓢°₁` is the single point `y = 1`, `ln y = 0`, and `f_i^A − f_j^A = 0`
(`prop_2_3_fails_one_action`, `prop_2_3_fails_one_action_trajectory`); `prop_2_3_iff` shows
that `m ≥ 2` is exactly the hypothesis needed. The derivative statement is proved along every
interior trajectory of the
log-linear model on any set of times `s` (any `B`), with the derivative taken within `s`;
interior trajectories on `[0, ∞)` exist from every interior start (`exists_logSolution`). -/

/-- **Proposition 2.3** (Inversion of pure-strategy dominance), with `m ≥ 2` written
`2 ≤ Fintype.card κ`. "Let `A ∈ ℝ^{n×m}` with `m ≥ 2`, and suppose row `i` dominates row
`j` entrywise: `A_ik ≥ A_jk` for all `k`, with at least one strict inequality. Then, under the
log-linear fitness (5), `f_i^A(x, y) − f_j^A(x, y) = Σ_{k=1}^m (A_ik − A_jk) ln y_k < 0` for
every `y ∈ 𝓢°ₘ`, so that `d/dt ln(x_i/x_j) < 0` along every interior trajectory: the dominant
strategy loses probability share to the dominated one throughout the interior."

The hypothesis `m ≥ 2` cannot be dropped (`prop_2_3_fails_one_action`,
`prop_2_3_fails_one_action_trajectory`); `prop_2_3_iff` shows that it is exactly the hypothesis
needed. -/
theorem prop_2_3 (hm : 2 ≤ Fintype.card κ) {A : Matrix ι κ ℝ} {i j : ι}
    (hij : RowDominates A i j) :
    (∀ y ∈ openSimplex κ, logFit A y i - logFit A y j = ∑ k, (A i k - A j k) * Real.log (y k) ∧
      logFit A y i - logFit A y j < 0) ∧
    ∀ (B : Matrix κ ι ℝ) (s : Set ℝ) (x : ℝ → ι → ℝ) (y : ℝ → κ → ℝ), IsLogSolution A B s x y →
      ∀ t ∈ s, HasDerivWithinAt (fun τ => Real.log (x τ i / x τ j))
        (logFit A (y t) i - logFit A (y t) j) s t ∧ logFit A (y t) i - logFit A (y t) j < 0 := by
  have hneg : ∀ y ∈ openSimplex κ, logFit A y i - logFit A y j < 0 := by
    intro y hy
    rw [logFit_sub]
    obtain ⟨k₀, hk₀⟩ := hij.2
    have hle : ∀ k, (A i k - A j k) * Real.log (y k) ≤ 0 := fun k =>
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hij.1 k)) (log_nonpos_of_mem_openSimplex hy k)
    have hlt : (A i k₀ - A j k₀) * Real.log (y k₀) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hk₀) (log_neg_of_mem_openSimplex hm hy k₀)
    calc ∑ k, (A i k - A j k) * Real.log (y k)
        ≤ (A i k₀ - A j k₀) * Real.log (y k₀) := by
          classical
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
          have : ∑ k ∈ Finset.univ.erase k₀, (A i k - A j k) * Real.log (y k) ≤ 0 :=
            Finset.sum_nonpos fun k _ => hle k
          linarith
      _ < 0 := hlt
  refine ⟨fun y hy => ⟨logFit_sub A y i j, hneg y hy⟩, ?_⟩
  intro B s x y h t ht
  exact ⟨h.hasDerivWithinAt_log_ratio_x ht i j, hneg _ (h.interior t ht).2⟩

/-- The hypothesis `m ≥ 2` of Proposition 2.3 cannot be dropped. For `m = 1`, row `0` of
`A = [[1], [0]]` dominates row `1` entrywise with a strict inequality, yet at the only point
`y = (1)` of the open simplex `𝓢°₁` the difference `f_0^A − f_1^A` is `0`, not `< 0`. -/
theorem prop_2_3_fails_one_action :
    ¬ ∀ (A : Matrix (Fin 2) (Fin 1) ℝ) (i j : Fin 2), RowDominates A i j →
      ∀ y ∈ openSimplex (Fin 1), logFit A y i - logFit A y j < 0 := by
  intro h
  have hd : RowDominates (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) 0 1 :=
    ⟨fun k => by fin_cases k; simp, ⟨0, by simp⟩⟩
  have hy : (fun _ => (1:ℝ)) ∈ openSimplex (Fin 1) := ⟨fun _ => one_pos, by simp⟩
  have := h _ 0 1 hd _ hy
  simp [logFit] at this

/-- Nor can it be dropped from the derivative statement of Proposition 2.3: for `m = 1`,
`A = [[1], [0]]` (row `0` dominates row `1`) and `B = 0`, the constant pair `x = (1/2, 1/2)`,
`y = (1)` is an interior trajectory of the log-linear model for all real times, and along it
`d/dt ln(x_0/x_1) = 0`, not `< 0`. -/
theorem prop_2_3_fails_one_action_trajectory :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ) (x : ℝ → Fin 2 → ℝ)
      (y : ℝ → Fin 1 → ℝ), RowDominates A 0 1 ∧ IsLogSolution A B univ x y ∧
      ∀ t, HasDerivAt (fun τ => Real.log (x τ 0 / x τ 1)) 0 t := by
  refine ⟨!![1; 0], 0, fun _ => ![1/2, 1/2], fun _ => fun _ => 1,
    ⟨fun k => by fin_cases k; simp, ⟨0, by simp⟩⟩, ?_, fun t => hasDerivAt_const t _⟩
  have hx : (![1/2, 1/2] : Fin 2 → ℝ) ∈ openSimplex (Fin 2) :=
    ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hy : (fun _ => (1:ℝ)) ∈ openSimplex (Fin 1) := ⟨fun _ => one_pos, by simp⟩
  refine isCoupledSolution_const hx hy ?_ ?_
  · have : logFit (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) (fun _ => 1) = 0 := by
      funext i; simp [logFit]
    rw [this, replicatorField_zero]
  · have : logFit (0 : Matrix (Fin 1) (Fin 2) ℝ) ![1/2, 1/2] = 0 := by
      funext k; simp [logFit]
    rw [this, replicatorField_zero]

/-- The hypothesis `m ≥ 2` of Proposition 2.3 is exactly what is needed: for a row `i`
that dominates row `j` entrywise, the inequality `f_i^A − f_j^A < 0` holds on the whole open
simplex if and only if the opponent has at least two actions. -/
theorem prop_2_3_iff {A : Matrix ι κ ℝ} {i j : ι} (hij : RowDominates A i j) :
    (∀ y ∈ openSimplex κ, logFit A y i - logFit A y j < 0) ↔ 2 ≤ Fintype.card κ := by
  refine ⟨fun h => ?_, fun hm y hy => ((prop_2_3 hm hij).1 y hy).2⟩
  by_contra hm
  obtain ⟨k₀, _⟩ := hij.2
  have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨k₀⟩
  have h1 : Fintype.card κ = 1 := by omega
  have hy : (fun _ => (1:ℝ)) ∈ openSimplex κ := ⟨fun _ => one_pos, by simp [h1]⟩
  have := h _ hy
  rw [logFit_sub_eq_zero_of_card_eq_one h1 A hy] at this
  exact lt_irrefl 0 this

end Prop23

/-! ## Corollary 2.2 -/

namespace Inversion

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- "`Π_k y_k ≤ m^{−m}` on the simplex" (proof of Corollary 2.2), in logarithmic form, on the
open simplex: `Σ_k ln y_k ≤ −m ln m`. From `ln(m y_k) ≤ m y_k − 1` summed over `k`. -/
lemma sum_log_le {y : κ → ℝ} (hy : y ∈ openSimplex κ) :
    ∑ k, Real.log (y k) ≤ -((Fintype.card κ : ℝ) * Real.log (Fintype.card κ)) := by
  have : Nonempty κ := nonempty_of_mem_openSimplex hy
  set m : ℝ := (Fintype.card κ : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast Fintype.card_pos
  have hk : ∀ k, Real.log (y k) ≤ m * y k - 1 - Real.log m := by
    intro k
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hm0 (hy.1 k))
    rw [Real.log_mul hm0.ne' (hy.1 k).ne'] at h1
    linarith
  calc ∑ k, Real.log (y k) ≤ ∑ k, (m * y k - 1 - Real.log m) := Finset.sum_le_sum fun k _ => hk k
    _ = m * ∑ k, y k - m - m * Real.log m := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, hm]
    _ = -(m * Real.log m) := by rw [hy.2]; ring

omit [Fintype ι] in
/-- The fitness gap in the proof of Corollary 2.2: if `0 ≤ δ ≤ A_ik − A_jk` for every `k`, then
`f_i^A − f_j^A ≤ δ Σ_k ln y_k ≤ −δ m ln m` on the open simplex. (No hypothesis on `m`: for
`m = 1` the bound is `0`.) -/
lemma fit_gap_le {A : Matrix ι κ ℝ} {i j : ι} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ k, δ ≤ A i k - A j k) {y : κ → ℝ} (hy : y ∈ openSimplex κ) :
    logFit A y i - logFit A y j ≤ δ * ∑ k, Real.log (y k) ∧
      δ * ∑ k, Real.log (y k) ≤ -(δ * Fintype.card κ * Real.log (Fintype.card κ)) := by
  constructor
  · rw [logFit_sub, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonpos_right (hδ k) (log_nonpos_of_mem_openSimplex hy k)
  · have := mul_le_mul_of_nonneg_left (sum_log_le hy) hδ0
    linarith

end Inversion

section Cor22

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- "the second inequality because `Π_k y_k ≤ m^{−m}` on the simplex" (proof of Corollary 2.2),
on the open simplex: the arithmetic-geometric mean inequality. -/
theorem prod_le_inv_card_pow {y : κ → ℝ} (hy : y ∈ openSimplex κ) :
    ∏ k, y k ≤ ((Fintype.card κ : ℝ) ^ Fintype.card κ)⁻¹ := by
  have : Nonempty κ := nonempty_of_mem_openSimplex hy
  have hm0 : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hprod : ∏ k, y k = Real.exp (∑ k, Real.log (y k)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ => (Real.exp_log (hy.1 k)).symm
  have hpow : ((Fintype.card κ : ℝ) ^ Fintype.card κ)⁻¹
      = Real.exp (-((Fintype.card κ : ℝ) * Real.log (Fintype.card κ))) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hm0 _)]
  rw [hprod, hpow]
  exact Real.exp_le_exp.mpr (sum_log_le hy)

/-- "the second inequality because `Π_k y_k ≤ m^{−m}` on the simplex" (proof of Corollary 2.2),
on the closed simplex `𝓢ₘ`, as printed: on the boundary some `y_k` is `0` and the product is
`0`; in the interior this is `prod_le_inv_card_pow`. -/
theorem prod_le_inv_card_pow_closed {y : κ → ℝ} (hy : y ∈ closedSimplex κ) :
    ∏ k, y k ≤ ((Fintype.card κ : ℝ) ^ Fintype.card κ)⁻¹ := by
  by_cases hpos : ∀ k, 0 < y k
  · exact prod_le_inv_card_pow ⟨hpos, hy.2⟩
  · push Not at hpos
    obtain ⟨k, hk⟩ := hpos
    have hk0 : y k = 0 := le_antisymm hk (hy.1 k)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hk0]
    exact inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)

/-- The rate in the proof of Corollary 2.2: "Hence `ln(x_i/x_j)` decreases at least linearly in
`t`", with slope `−δ m ln m`. Along every interior trajectory of the log-linear model on
`[0, ∞)`, if `0 ≤ δ ≤ A_ik − A_jk` for all `k` (for strict dominance, `δ_j = min_k (A_ik − A_jk)`
qualifies), then `ln(x_i(t)/x_j(t)) ≤ ln(x_i(0)/x_j(0)) − δ m ln m · t` for `t ≥ 0`.
For `m = 1` the slope `−δ m ln m` is `0`, so the bound gives no decrease; for `m ≥ 2` and `δ > 0`
it is negative. -/
theorem cor_2_2_rate {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ} {x : ℝ → ι → ℝ} {y : ℝ → κ → ℝ}
    (hxy : IsLogSolution A B (Ici 0) x y) {i j : ι} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ k, δ ≤ A i k - A j k) :
    ∀ t ∈ Ici (0:ℝ), Real.log (x t i / x t j)
      ≤ Real.log (x 0 i / x 0 j) - δ * Fintype.card κ * Real.log (Fintype.card κ) * t := by
  set r := δ * Fintype.card κ * Real.log (Fintype.card κ) with hr
  set g : ℝ → ℝ := fun t => Real.log (x t i / x t j) + r * t with hg
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt g (logFit A (y t) i - logFit A (y t) j + r)
      (Ici 0) t := fun t ht =>
    (hxy.hasDerivWithinAt_log_ratio_x ht i j).add (by
      simpa using ((hasDerivWithinAt_id t (Ici 0)).const_mul r))
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => logFit A (y t) i - logFit A (y t) j + r) (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht ⊢
      exact (hd t (Ioi_subset_Ici_self ht)).mono Ioi_subset_Ici_self
    · rw [interior_Ici] at ht
      have := fit_gap_le hδ0 hδ ((hxy.interior t (Ioi_subset_Ici_self ht)).2)
      linarith [this.1, this.2]
  intro t ht
  have := hanti (mem_Ici.mpr le_rfl) ht ht
  simp only [hg, mul_zero, add_zero] at this
  linarith

/-! Corollary 2.2 has the hypothesis `n, m ≥ 2`. The proof's last step
`x_i = (1 + Σ_{j≠i} x_j/x_i)^{−1} → 0` needs some `j ≠ i`, hence `n ≥ 2`: for `n = 1` the
hypothesis "strategy `i` strictly dominates every other strategy" is vacuous and `x_i ≡ 1`
(`cor_2_2_fails_one_strategy`). The other steps need only `m ≥ 2` (`fit_gap_le`,
`prod_le_inv_card_pow`, `cor_2_2_rate`), and that hypothesis cannot be dropped either
(`cor_2_2_needs_two_actions`). The statement is about every interior
trajectory on `[0, ∞)`; such trajectories exist from every interior start
(`exists_logSolution`). -/

/-- The step "so `x_i/x_j → 0` for every `j ≠ i`" of the proof of Corollary 2.2 (with the
corollary's hypotheses `A_ik > A_jk` for all `k` and `m ≥ 2`; no hypothesis on `n`), along every
interior trajectory of the log-linear model on `[0, ∞)`. -/
theorem cor_2_2_ratio (hm : 2 ≤ Fintype.card κ) {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ} {i : ι}
    (hA : StrictlyDominant A i) {x : ℝ → ι → ℝ} {y : ℝ → κ → ℝ}
    (hxy : IsLogSolution A B (Ici 0) x y) {j : ι} (hj : j ≠ i) :
    Tendsto (fun t => x t i / x t j) atTop (𝓝 0) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  set δ := Finset.univ.inf' Finset.univ_nonempty (fun k => A i k - A j k) with hδdef
  have hδ : ∀ k, δ ≤ A i k - A j k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  have hδ0 : 0 < δ := (Finset.lt_inf'_iff _).mpr fun k _ => sub_pos.mpr (hA j hj k)
  set r := δ * Fintype.card κ * Real.log (Fintype.card κ) with hr
  have hm1 : (1:ℝ) < Fintype.card κ := by exact_mod_cast hm
  have hr0 : 0 < r := mul_pos (mul_pos hδ0 (by linarith)) (Real.log_pos hm1)
  have hrate := cor_2_2_rate hxy hδ0.le hδ
  set g0 := Real.log (x 0 i / x 0 j)
  -- `0 < x_i / x_j ≤ exp(g0 − r t)`
  have hup : ∀ t ∈ Ici (0:ℝ), x t i / x t j ≤ Real.exp g0 * Real.exp (-(r * t)) := by
    intro t ht
    have hx := (hxy.interior t ht).1
    rw [← Real.exp_add, ← Real.exp_log (div_pos (hx.1 i) (hx.1 j))]
    exact Real.exp_le_exp.mpr (by linarith [hrate t ht])
  have hlim : Tendsto (fun t => Real.exp g0 * Real.exp (-(r * t))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hr0)).const_mul (Real.exp g0)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have hx := (hxy.interior t ht).1
    exact (div_pos (hx.1 i) (hx.1 j)).le
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact hup t ht

/-- **Corollary 2.2** (Elimination of strictly dominant strategies), with `n, m ≥ 2` written
`2 ≤ Fintype.card ι`, `2 ≤ Fintype.card κ`. "Suppose strategy `i` strictly dominates every
other strategy of Agent A: `A_ik > A_jk` for all `j ≠ i` and all `k`, with `n, m ≥ 2`. Then,
under the log-linear fitness (5), `x_i(t) → 0` along every interior trajectory, so the strictly
dominant strategy is eliminated."

The hypothesis `n ≥ 2` cannot be dropped: for `n = 1` the hypothesis "strictly dominates every
other strategy" is vacuous (`cor_2_2_fails_one_strategy`). Here "every interior
trajectory" is every interior trajectory on `[0, ∞)` (they exist from every interior start,
`exists_logSolution`). The last step of the proof uses `x_i ≤ x_i/x_j` (as `x_j ≤ 1`) in place of
the identity `x_i = (1 + Σ_{j≠i} x_j/x_i)^{−1}`; either needs some `j ≠ i`. -/
theorem cor_2_2 (hn : 2 ≤ Fintype.card ι) (hm : 2 ≤ Fintype.card κ) {A : Matrix ι κ ℝ}
    {B : Matrix κ ι ℝ} {i : ι} (hA : StrictlyDominant A i) {x : ℝ → ι → ℝ} {y : ℝ → κ → ℝ}
    (hxy : IsLogSolution A B (Ici 0) x y) : Tendsto (fun t => x t i) atTop (𝓝 0) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨j, hj⟩ := exists_ne i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (cor_2_2_ratio hm hA hxy hj) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact ((hxy.interior t ht).1.1 i).le
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have hx := (hxy.interior t ht).1
    rw [le_div_iff₀ (hx.1 j)]
    exact mul_le_of_le_one_right (hx.1 i).le (le_one_of_mem_openSimplex hx j)

/-- Restriction of an interior trajectory to a smaller set of times. -/
theorem IsCoupledSolution.mono {fA : (ι → ℝ) → (κ → ℝ) → ι → ℝ}
    {fB : (ι → ℝ) → (κ → ℝ) → κ → ℝ} {s s' : Set ℝ} {x : ℝ → ι → ℝ} {y : ℝ → κ → ℝ}
    (h : IsCoupledSolution fA fB s x y) (hs : s' ⊆ s) : IsCoupledSolution fA fB s' x y where
  interior t ht := h.interior t (hs ht)
  derivA t ht := (h.derivA t (hs ht)).mono hs
  derivB t ht := (h.derivB t (hs ht)).mono hs

/-- **Corollary 2.2** (Elimination of strictly dominant strategies), as in `cor_2_2`, for
interior trajectories defined for all real times. "Suppose strategy `i` strictly dominates every
other strategy of Agent A: `A_ik > A_jk` for all `j ≠ i` and all `k`, with `n, m ≥ 2`. Then,
under the log-linear fitness (5), `x_i(t) → 0` along every interior trajectory, so the strictly
dominant strategy is eliminated." The hypothesis `n ≥ 2` cannot be dropped
(`cor_2_2_fails_one_strategy`).

The statement is not vacuous: interior trajectories defined for all real times exist from every
interior start, for every `n × m` game (`exists_logSolution_univ`; for `2 × 2` games also
`NecessityHalf.exists_logSolution_univ`). -/
theorem cor_2_2_univ (hn : 2 ≤ Fintype.card ι) (hm : 2 ≤ Fintype.card κ)
    {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ} {i : ι} (hA : StrictlyDominant A i)
    {x : ℝ → ι → ℝ} {y : ℝ → κ → ℝ} (hxy : IsLogSolution A B univ x y) :
    Tendsto (fun t => x t i) atTop (𝓝 0) :=
  cor_2_2 hn hm hA (IsCoupledSolution.mono hxy (subset_univ _))

/-- The hypothesis `n ≥ 2` of Corollary 2.2 cannot be dropped, even with `m = 2`. For `n = 1`
the hypothesis "strategy `i` strictly dominates every other strategy" is vacuous (there is no
other strategy). Here it holds vacuously for strategy `0`, and the constant pair `x = (1)`,
`y = (1/2, 1/2)` is an interior
trajectory of the log-linear model on `[0, ∞)` (for `A = 0`, `B = 0`) along which `x_0 ≡ 1` does
not tend to `0`. -/
theorem cor_2_2_fails_one_strategy :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ) (x : ℝ → Fin 1 → ℝ)
      (y : ℝ → Fin 2 → ℝ), StrictlyDominant A 0 ∧ IsLogSolution A B (Ici 0) x y ∧
      (∀ t, x t 0 = 1) ∧ ¬ Tendsto (fun t => x t 0) atTop (𝓝 0) := by
  have hx : (fun _ => (1:ℝ)) ∈ openSimplex (Fin 1) := ⟨fun _ => one_pos, by simp⟩
  have hy : (![1/2, 1/2] : Fin 2 → ℝ) ∈ openSimplex (Fin 2) :=
    ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  refine ⟨0, 0, fun _ => fun _ => 1, fun _ => ![1/2, 1/2], fun j hj => absurd (Subsingleton.elim
    j 0) hj, isCoupledSolution_const hx hy ?_ ?_, fun _ => rfl, ?_⟩
  · have : logFit (0 : Matrix (Fin 1) (Fin 2) ℝ) ![1/2, 1/2] = 0 := by
      funext i; simp [logFit]
    rw [this, replicatorField_zero]
  · have : logFit (0 : Matrix (Fin 2) (Fin 1) ℝ) (fun _ => 1) = 0 := by
      funext k; simp [logFit]
    rw [this, replicatorField_zero]
  · intro h
    have : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 0) := h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-- The hypothesis `m ≥ 2` of Corollary 2.2 cannot be dropped: for `A = [[1], [0]]` (strategy
`0` strictly dominates strategy `1`, `m = 1`) and `B = 0`, the constant pair `x = (1/2, 1/2)`,
`y = (1)` is an interior trajectory of the log-linear model on `[0, ∞)` along which
`x_0 ≡ 1/2`. -/
theorem cor_2_2_needs_two_actions :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ) (x : ℝ → Fin 2 → ℝ)
      (y : ℝ → Fin 1 → ℝ), StrictlyDominant A 0 ∧ IsLogSolution A B (Ici 0) x y ∧
      ∀ t, x t 0 = 1 / 2 := by
  have hx : (![1/2, 1/2] : Fin 2 → ℝ) ∈ openSimplex (Fin 2) :=
    ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hy : (fun _ => (1:ℝ)) ∈ openSimplex (Fin 1) := ⟨fun _ => one_pos, by simp⟩
  refine ⟨!![1; 0], 0, fun _ => ![1/2, 1/2], fun _ => fun _ => 1, fun j hj k => ?_,
    isCoupledSolution_const hx hy ?_ ?_, fun _ => rfl⟩
  · fin_cases j
    · exact absurd rfl hj
    · fin_cases k; simp
  · have : logFit (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) (fun _ => 1) = 0 := by
      funext i; simp [logFit]
    rw [this, replicatorField_zero]
  · have : logFit (0 : Matrix (Fin 1) (Fin 2) ℝ) ![1/2, 1/2] = 0 := by
      funext k; simp [logFit]
    rw [this, replicatorField_zero]

end Cor22

/-! ## Dominance under the linear model (Section 2.5) -/

section Linear

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
lemma Inversion.linFit_sub (A : Matrix ι κ ℝ) (y : κ → ℝ) (i j : ι) :
    linFit A y i - linFit A y j = ∑ k, (A i k - A j k) * y k := by
  simp only [linFit, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

omit [Fintype ι] in
/-- Section 2.5, after Corollary 2.2: "Entrywise row dominance is dominance against every pure
opponent strategy and hence, the payoff comparison being linear in `y` under the linear model,
against every mixed strategy as well." Under the linear fitness (4), a row that dominates
another entrywise earns at least as much against every mixed strategy `y ∈ 𝓢ₘ`. -/
theorem linFit_le_of_rowDominates {A : Matrix ι κ ℝ} {i j : ι} (hij : RowDominates A i j)
    {y : κ → ℝ} (hy : y ∈ closedSimplex κ) : linFit A y j ≤ linFit A y i := by
  have := Inversion.linFit_sub A y i j
  have h : 0 ≤ ∑ k, (A i k - A j k) * y k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sub_nonneg.mpr (hij.1 k)) (hy.1 k)
  linarith

omit [Fintype ι] in
/-- The same, strictly, against every interior mixed strategy `y ∈ 𝓢°ₘ` (the column of the
strict inequality has positive weight). -/
theorem linFit_lt_of_rowDominates {A : Matrix ι κ ℝ} {i j : ι} (hij : RowDominates A i j)
    {y : κ → ℝ} (hy : y ∈ openSimplex κ) : linFit A y j < linFit A y i := by
  classical
  have := Inversion.linFit_sub A y i j
  obtain ⟨k₀, hk₀⟩ := hij.2
  have h : 0 < ∑ k, (A i k - A j k) * y k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have h1 : 0 < (A i k₀ - A j k₀) * y k₀ := mul_pos (sub_pos.mpr hk₀) (hy.1 k₀)
    have h2 : 0 ≤ ∑ k ∈ Finset.univ.erase k₀, (A i k - A j k) * y k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (sub_nonneg.mpr (hij.1 k)) (hy.1 k).le
    linarith
  linarith

omit [Fintype ι] in
/-- For strict dominance (`A_ik > A_jk` for every `k`) the linear comparison is strict against
every mixed strategy `y ∈ 𝓢ₘ`, boundary included. -/
theorem linFit_lt_of_strictlyDominant {A : Matrix ι κ ℝ} {i : ι} (hA : StrictlyDominant A i)
    {j : ι} (hj : j ≠ i) {y : κ → ℝ} (hy : y ∈ closedSimplex κ) :
    linFit A y j < linFit A y i := by
  have := Inversion.linFit_sub A y i j
  obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < y k := by
    by_contra h
    push Not at h
    have : ∑ k, y k = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (h k) (hy.1 k)
    rw [hy.2] at this
    exact one_ne_zero this
  classical
  have h : 0 < ∑ k, (A i k - A j k) * y k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have h1 : 0 < (A i k₀ - A j k₀) * y k₀ := mul_pos (sub_pos.mpr (hA j hj k₀)) hk₀
    have h2 : 0 ≤ ∑ k ∈ Finset.univ.erase k₀, (A i k - A j k) * y k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (sub_pos.mpr (hA j hj k)).le (hy.1 k)
    linarith
  linarith

/-! As for Proposition 2.3, the reversal under log-linear fitness needs `m ≥ 2`; for `m = 1` the
two log-linear fitnesses are equal on the interior
(`Inversion.logFit_sub_eq_zero_of_card_eq_one`). -/

/-- Section 2.5, before Proposition 2.3: "Under linear fitness, entrywise dominance of one payoff
row over another makes the dominating strategy the better reply against every opponent
behaviour. Under log-linear fitness this ordering is reversed: everywhere on the interior, and in
every bimatrix game in which the opponent has at least two actions." For `m ≥ 2` and every
interior `y`: `(Ay)_j < (Ay)_i` and `(A ln y)_i < (A ln y)_j`. -/
theorem dominance_reversed (hm : 2 ≤ Fintype.card κ) {A : Matrix ι κ ℝ} {i j : ι}
    (hij : RowDominates A i j) {y : κ → ℝ} (hy : y ∈ openSimplex κ) :
    linFit A y j < linFit A y i ∧ logFit A y i < logFit A y j :=
  ⟨linFit_lt_of_rowDominates hij hy, sub_neg.mp ((prop_2_3 hm hij).1 y hy).2⟩

end Linear

/-! ## Interior trajectories exist and are unique (footnote 6 to Corollary 2.2)

The existence proof works in log-evidence coordinates `u` with `x = softmax u` (no centring):
along a solution of `u̇ = f^A(softmax ũ)`, `ũ̇ = f^B(softmax u)` the strategies
`x = softmax u`, `y = softmax ũ` solve eq. (3). For the log-linear fitness the field is smooth and
grows at most linearly, because `ln softmax(ũ)_k = ũ_k − ln Σ_l e^{ũ_l}`; for the linear fitness
it is smooth and bounded. The softmax lemmas below are adapted from `RiskDominance/NM.lean`,
`RiskDominance/NMThreshold.lean` and `RiskDominance/Learner.lean` of the formalisation of
*Selection against risk dominance* (commit `a74037b`, MIT licence, same author), with the
forgetting rates set to `0` and the sensitivities to `1`.

Uniqueness works in the coordinates `(ln x, ln y)`, in which eq. (3) has a smooth field
(`d/dt ln x_i = f_i − f̄`, eq. (2)). -/

namespace Inversion

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `softmax u`, the strategy with log-evidence `u`. -/
noncomputable def softmax (u : ι → ℝ) (i : ι) : ℝ := Real.exp (u i) / ∑ j, Real.exp (u j)

lemma sum_exp_pos [Nonempty ι] (u : ι → ℝ) : 0 < ∑ j, Real.exp (u j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma softmax_mem_openSimplex [Nonempty ι] (u : ι → ℝ) : softmax u ∈ openSimplex ι := by
  have hS := sum_exp_pos u
  refine ⟨fun k => div_pos (Real.exp_pos _) hS, ?_⟩
  unfold softmax
  rw [← Finset.sum_div, div_self hS.ne']

/-- On the open simplex `softmax (ln x) = x`. -/
lemma softmax_log {x : ι → ℝ} (hx : x ∈ openSimplex ι) :
    softmax (fun i => Real.log (x i)) = x := by
  have he : ∀ j, Real.exp (Real.log (x j)) = x j := fun j => Real.exp_log (hx.1 j)
  funext i
  simp only [softmax, he, hx.2, div_one]

/-- `ln softmax(ũ)_k = ũ_k − ln Σ_l e^{ũ_l}`. -/
lemma log_softmax [Nonempty κ] (ut : κ → ℝ) (k : κ) :
    Real.log (softmax ut k) = ut k - Real.log (∑ l, Real.exp (ut l)) := by
  rw [softmax, Real.log_div (Real.exp_pos _).ne' (sum_exp_pos ut).ne', Real.log_exp]

/-- The log-sum-exp function is smooth. -/
lemma contDiff_logSumExp [Nonempty κ] :
    ContDiff ℝ 1 (fun ut : κ → ℝ => Real.log (∑ l, Real.exp (ut l))) := by
  refine ContDiff.log ?_ fun ut => (sum_exp_pos ut).ne'
  exact ContDiff.sum fun l _ => Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : κ => ℝ) l)

/-- `softmax` is smooth. -/
lemma contDiff_softmax [Nonempty κ] : ContDiff ℝ 1 (softmax : (κ → ℝ) → κ → ℝ) := by
  refine contDiff_pi.mpr fun k => ?_
  unfold softmax
  exact (Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : κ => ℝ) k)).div
    (ContDiff.sum fun l _ => Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : κ => ℝ) l))
    (fun x => (sum_exp_pos x).ne')

omit [Fintype ι] in
/-- `ũ ↦ (A ln softmax ũ)_i` is smooth. -/
lemma contDiff_logFit_softmax [Nonempty κ] (A : Matrix ι κ ℝ) (i : ι) :
    ContDiff ℝ 1 (fun ut : κ → ℝ => logFit A (softmax ut) i) := by
  have e : (fun ut : κ → ℝ => logFit A (softmax ut) i)
      = fun ut => ∑ k, A i k * (ut k - Real.log (∑ l, Real.exp (ut l))) := by
    funext ut
    simp only [logFit, log_softmax]
  rw [e]
  exact ContDiff.sum fun k _ =>
    contDiff_const.mul ((contDiff_apply ℝ (fun _ : κ => ℝ) k).sub contDiff_logSumExp)

omit [Fintype ι] in
/-- `ũ ↦ (A softmax ũ)_i` is smooth. -/
lemma contDiff_linFit_softmax [Nonempty κ] (A : Matrix ι κ ℝ) (i : ι) :
    ContDiff ℝ 1 (fun ut : κ → ℝ => linFit A (softmax ut) i) := by
  have e : (fun ut : κ → ℝ => linFit A (softmax ut) i)
      = fun ut => ∑ k, A i k * softmax ut k := by
    funext ut
    simp only [linFit, Matrix.mulVec, dotProduct]
  rw [e]
  exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_pi.mp contDiff_softmax k)

/-- `|ln softmax(ũ)_k| ≤ 2 ‖ũ‖ + ln m`. -/
lemma abs_log_softmax_le (ut : κ → ℝ) (k : κ) :
    |Real.log (softmax ut k)| ≤ 2 * ‖ut‖ + Real.log (Fintype.card κ) := by
  have : Nonempty κ := ⟨k⟩
  have hS := sum_exp_pos ut
  have hk : |ut k| ≤ ‖ut‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ut k
  have hlow : ut k ≤ Real.log (∑ l, Real.exp (ut l)) := by
    rw [Real.le_log_iff_exp_le hS]
    exact Finset.single_le_sum (f := fun l => Real.exp (ut l)) (fun l _ => (Real.exp_pos _).le)
      (Finset.mem_univ k)
  have hcard : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hup : Real.log (∑ l, Real.exp (ut l)) ≤ Real.log (Fintype.card κ) + ‖ut‖ := by
    have hle : ∑ l, Real.exp (ut l) ≤ Fintype.card κ * Real.exp ‖ut‖ := by
      have := Finset.sum_le_sum (s := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
        Real.exp_le_exp.mpr ((le_abs_self (ut l)).trans
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ut l))
      simpa using this
    calc Real.log (∑ l, Real.exp (ut l)) ≤ Real.log (Fintype.card κ * Real.exp ‖ut‖) :=
          Real.log_le_log hS hle
      _ = Real.log (Fintype.card κ) + ‖ut‖ := by
          rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [log_softmax, abs_sub_comm, abs_of_nonneg (by linarith)]
  have := (abs_le.mp hk).1
  linarith

lemma sum_abs_le_total (A : Matrix ι κ ℝ) (i : ι) :
    ∑ k, |A i k| ≤ ∑ i', ∑ k, |A i' k| :=
  Finset.single_le_sum (f := fun i' => ∑ k, |A i' k|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- `‖A ln softmax ũ‖ ≤ (Σ_{i,k} |A_ik|)(2 ‖ũ‖ + ln m)`. -/
lemma norm_logFit_softmax_le (A : Matrix ι κ ℝ) (ut : κ → ℝ) :
    ‖logFit A (softmax ut)‖
      ≤ (∑ i', ∑ k, |A i' k|) * (2 * ‖ut‖ + Real.log (Fintype.card κ)) := by
  have hC : 0 ≤ ∑ i', ∑ k, |A i' k| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlog : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  have h1 : |logFit A (softmax ut) i|
      ≤ (∑ k, |A i k|) * (2 * ‖ut‖ + Real.log (Fintype.card κ)) := by
    unfold logFit
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_log_softmax_le ut k) (abs_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right (sum_abs_le_total A i) (by positivity))

/-- `‖A softmax ũ‖ ≤ Σ_{i,k} |A_ik|`. -/
lemma norm_linFit_softmax_le [Nonempty κ] (A : Matrix ι κ ℝ) (ut : κ → ℝ) :
    ‖linFit A (softmax ut)‖ ≤ ∑ i', ∑ k, |A i' k| := by
  have hC : 0 ≤ ∑ i', ∑ k, |A i' k| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [pi_norm_le_iff_of_nonneg hC]
  intro i
  rw [Real.norm_eq_abs]
  have hs := softmax_mem_openSimplex ut
  have h1 : |linFit A (softmax ut) i| ≤ ∑ k, |A i k| := by
    simp only [linFit, Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_pos (hs.1 k)]
    exact mul_le_of_le_one_right (abs_nonneg _) (le_one_of_mem_openSimplex hs k)
  exact h1.trans (sum_abs_le_total A i)

/-- The derivative of `softmax` along a differentiable curve of log-evidences:
`d/dt softmax(u)_i = x_i (u̇_i − Σ_j x_j u̇_j)`. -/
lemma softmax_hasDerivWithinAt {u : ℝ → ι → ℝ} {u' : ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (i : ι) :
    HasDerivWithinAt (fun τ => softmax (u τ) i)
      (softmax (u t) i * (u' i - ∑ j, softmax (u t) j * u' j)) s t := by
  have : Nonempty ι := ⟨i⟩
  have hj := hasDerivWithinAt_pi.mp hu
  have hnum : HasDerivWithinAt (fun τ => Real.exp (u τ i)) (Real.exp (u t i) * u' i) s t :=
    (hj i).exp
  have hden : HasDerivWithinAt (fun τ => ∑ j, Real.exp (u τ j))
      (∑ j, Real.exp (u t j) * u' j) s t :=
    HasDerivWithinAt.fun_sum (fun j _ => (hj j).exp)
  have h := hnum.fun_div hden (sum_exp_pos (u t)).ne'
  show HasDerivWithinAt (fun τ => Real.exp (u τ i) / ∑ j, Real.exp (u τ j)) _ s t
  convert h using 1
  unfold softmax
  have hZ := (sum_exp_pos (u t)).ne'
  rw [Finset.sum_congr rfl (fun j _ => div_mul_eq_mul_div (Real.exp (u t j)) _ (u' j)),
    ← Finset.sum_div]
  field_simp

/-- The field in log-evidence coordinates: `(u, ũ) ↦ (f^A(softmax ũ), f^B(softmax u))`. -/
noncomputable def evField (fA : (κ → ℝ) → ι → ℝ) (fB : (ι → ℝ) → κ → ℝ)
    (z : (ι → ℝ) × (κ → ℝ)) : (ι → ℝ) × (κ → ℝ) :=
  (fA (softmax z.2), fB (softmax z.1))

/-- Global existence of interior trajectories of eq. (3), for fitnesses `f^A(y)`, `f^B(x)` whose
field in log-evidence coordinates is locally Lipschitz and grows at most linearly. -/
theorem exists_coupledSolution_of_evField {fA : (κ → ℝ) → ι → ℝ} {fB : (ι → ℝ) → κ → ℝ}
    (hf : LocallyLipschitz (evField fA fB)) {a b : ℝ}
    (hg : ∀ z, ‖evField fA fB z‖ ≤ a * ‖z‖ + b) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ openSimplex ι)
    {y₀ : κ → ℝ} (hy₀ : y₀ ∈ openSimplex κ) :
    ∃ x y, IsCoupledSolution (fun _ y => fA y) (fun x _ => fB x) (Ici 0) x y ∧
      x 0 = x₀ ∧ y 0 = y₀ := by
  have : Nonempty ι := nonempty_of_mem_openSimplex hx₀
  have : Nonempty κ := nonempty_of_mem_openSimplex hy₀
  obtain ⟨γ, hγ, h0⟩ := AutoODE.exists_global_of_linear_growth hf hg
    ((fun i => Real.log (x₀ i)), (fun k => Real.log (y₀ k)))
  have hcomp : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (fun τ => (γ τ).1) (fA (softmax (γ t).2))
      (Ici 0) t ∧ HasDerivWithinAt (fun τ => (γ τ).2) (fB (softmax (γ t).1)) (Ici 0) t := by
    intro t ht
    have h : HasDerivWithinAt (fun τ => ((γ τ).1, (γ τ).2))
        (fA (softmax (γ t).2), fB (softmax (γ t).1)) (Ici 0) t := (hγ t ht).1
    exact AutoODE.hasDerivWithinAt_prodMk_iff.mp h
  refine ⟨fun t => softmax (γ t).1, fun t => softmax (γ t).2, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t _
    exact ⟨softmax_mem_openSimplex _, softmax_mem_openSimplex _⟩
  · intro t ht
    exact hasDerivWithinAt_pi.mpr fun i => softmax_hasDerivWithinAt (hcomp t ht).1 i
  · intro t ht
    exact hasDerivWithinAt_pi.mpr fun k => softmax_hasDerivWithinAt (hcomp t ht).2 k
  · show softmax (γ 0).1 = x₀
    rw [h0]
    exact softmax_log hx₀
  · show softmax (γ 0).2 = y₀
    rw [h0]
    exact softmax_log hy₀

/-- The field of eq. (3) in the coordinates `(ln x, ln y)`, for fitnesses `f^A(y) = g_A(ln y)`,
`f^B(x) = g_B(ln x)`. -/
noncomputable def logField (gA : (κ → ℝ) → ι → ℝ) (gB : (ι → ℝ) → κ → ℝ)
    (z : (ι → ℝ) × (κ → ℝ)) : (ι → ℝ) × (κ → ℝ) :=
  (fun i => gA z.2 i - ∑ j, Real.exp (z.1 j) * gA z.2 j,
    fun k => gB z.1 k - ∑ l, Real.exp (z.2 l) * gB z.1 l)

lemma contDiff_logField {gA : (κ → ℝ) → ι → ℝ} {gB : (ι → ℝ) → κ → ℝ}
    (hA : ContDiff ℝ 1 gA) (hB : ContDiff ℝ 1 gB) : ContDiff ℝ 1 (logField gA gB) := by
  have hfst : ∀ i : ι, ContDiff ℝ 1 (fun z : (ι → ℝ) × (κ → ℝ) => z.1 i) := fun i =>
    (contDiff_apply ℝ (fun _ : ι => ℝ) i).comp contDiff_fst
  have hsnd : ∀ k : κ, ContDiff ℝ 1 (fun z : (ι → ℝ) × (κ → ℝ) => z.2 k) := fun k =>
    (contDiff_apply ℝ (fun _ : κ => ℝ) k).comp contDiff_snd
  have hgA : ∀ i, ContDiff ℝ 1 (fun z : (ι → ℝ) × (κ → ℝ) => gA z.2 i) := fun i =>
    (contDiff_pi.mp hA i).comp contDiff_snd
  have hgB : ∀ k, ContDiff ℝ 1 (fun z : (ι → ℝ) × (κ → ℝ) => gB z.1 k) := fun k =>
    (contDiff_pi.mp hB k).comp contDiff_fst
  refine ContDiff.prodMk (contDiff_pi.mpr fun i => ?_) (contDiff_pi.mpr fun k => ?_)
  · exact (hgA i).sub (ContDiff.sum fun j _ => (Real.contDiff_exp.comp (hfst j)).mul (hgA j))
  · exact (hgB k).sub (ContDiff.sum fun l _ => (Real.contDiff_exp.comp (hsnd l)).mul (hgB l))

/-- `[0, T)` is a neighbourhood within `[0, ∞)` of each of its points. -/
lemma Ico_mem_nhdsWithin_Ici {T t : ℝ} (ht : t ∈ Ico (0:ℝ) T) : Ico (0:ℝ) T ∈ 𝓝[Ici 0] t := by
  rw [← Ici_inter_Iio]
  exact inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)

/-- Uniqueness of interior trajectories of eq. (3) on `[0, T)`, for fitnesses `f^A(y)`, `f^B(x)`
such that `v ↦ f^A(exp v)` and `u ↦ f^B(exp u)` are smooth. -/
theorem coupledSolution_unique_Ico {fA : (κ → ℝ) → ι → ℝ} {fB : (ι → ℝ) → κ → ℝ}
    (hA : ContDiff ℝ 1 (fun v : κ → ℝ => fA (fun k => Real.exp (v k))))
    (hB : ContDiff ℝ 1 (fun u : ι → ℝ => fB (fun i => Real.exp (u i))))
    {T : ℝ} {x x' : ℝ → ι → ℝ} {y y' : ℝ → κ → ℝ}
    (h : IsCoupledSolution (fun _ y => fA y) (fun x _ => fB x) (Ico 0 T) x y)
    (h' : IsCoupledSolution (fun _ y => fA y) (fun x _ => fB x) (Ico 0 T) x' y')
    (hx : x 0 = x' 0) (hy : y 0 = y' 0) : ∀ t ∈ Ico (0:ℝ) T, x t = x' t ∧ y t = y' t := by
  set G := logField (fun v : κ → ℝ => fA (fun k => Real.exp (v k)))
    (fun u : ι → ℝ => fB (fun i => Real.exp (u i))) with hG
  have hGl : LocallyLipschitz G := (contDiff_logField hA hB).locallyLipschitz
  have key : ∀ (x : ℝ → ι → ℝ) (y : ℝ → κ → ℝ),
      IsCoupledSolution (fun _ y => fA y) (fun x _ => fB x) (Ico 0 T) x y →
      AutoODE.IsSolOn G univ T
        (fun t => ((fun i => Real.log (x t i)), (fun k => Real.log (y t k)))) := by
    intro x y h
    rw [AutoODE.isSolOn_univ_iff]
    intro t ht
    have hN := Ico_mem_nhdsWithin_Ici ht
    have hxp := (h.interior t ht).1.1
    have hyp := (h.interior t ht).2.1
    have ex : (fun i => Real.exp (Real.log (x t i))) = x t := funext fun i => Real.exp_log (hxp i)
    have ey : (fun k => Real.exp (Real.log (y t k))) = y t := funext fun k => Real.exp_log (hyp k)
    have hval : G ((fun i => Real.log (x t i)), (fun k => Real.log (y t k)))
        = ((fun i => fA (y t) i - ∑ j, x t j * fA (y t) j),
          (fun k => fB (x t) k - ∑ l, y t l * fB (x t) l)) := by
      simp only [hG, logField, ex, ey]
      refine Prod.ext ?_ ?_
      · funext i
        simp only [Real.exp_log (hxp _)]
      · funext k
        simp only [Real.exp_log (hyp _)]
    rw [hval]
    exact AutoODE.hasDerivWithinAt_prodMk_iff.mpr
      ⟨hasDerivWithinAt_pi.mpr fun i => (h.hasDerivWithinAt_log_x ht i).mono_of_mem_nhdsWithin hN,
        hasDerivWithinAt_pi.mpr fun k => (h.hasDerivWithinAt_log_y ht k).mono_of_mem_nhdsWithin hN⟩
  have heq := AutoODE.IsSolOn.eqOn hGl.locallyLipschitzOn (key x y h) (key x' y' h')
    (by simp only [hx, hy])
  intro t ht
  have h1 := heq ht
  simp only [Prod.mk.injEq] at h1
  constructor
  · funext i
    have := congrFun h1.1 i
    rw [← Real.exp_log ((h.interior t ht).1.1 i), ← Real.exp_log ((h'.interior t ht).1.1 i),
      this]
  · funext k
    have := congrFun h1.2 k
    rw [← Real.exp_log ((h.interior t ht).2.1 k), ← Real.exp_log ((h'.interior t ht).2.1 k),
      this]

/-- Uniqueness of interior trajectories of eq. (3) on `[0, ∞)`, for fitnesses `f^A(y)`, `f^B(x)`
such that `v ↦ f^A(exp v)` and `u ↦ f^B(exp u)` are smooth. -/
theorem coupledSolution_unique {fA : (κ → ℝ) → ι → ℝ} {fB : (ι → ℝ) → κ → ℝ}
    (hA : ContDiff ℝ 1 (fun v : κ → ℝ => fA (fun k => Real.exp (v k))))
    (hB : ContDiff ℝ 1 (fun u : ι → ℝ => fB (fun i => Real.exp (u i))))
    {x x' : ℝ → ι → ℝ} {y y' : ℝ → κ → ℝ}
    (h : IsCoupledSolution (fun _ y => fA y) (fun x _ => fB x) (Ici 0) x y)
    (h' : IsCoupledSolution (fun _ y => fA y) (fun x _ => fB x) (Ici 0) x' y')
    (hx : x 0 = x' 0) (hy : y 0 = y' 0) : ∀ t ∈ Ici (0:ℝ), x t = x' t ∧ y t = y' t :=
  fun t ht => coupledSolution_unique_Ico (T := t + 1) hA hB (h.mono Ico_subset_Ici_self)
    (h'.mono Ico_subset_Ici_self) hx hy t ⟨ht, lt_add_one t⟩

/-! ### Time reversal and trajectories for all real times -/

omit [Fintype ι] in
/-- The log-linear fitness of `−A` is minus that of `A`. -/
lemma logFit_neg (A : Matrix ι κ ℝ) (y : κ → ℝ) : logFit (-A) y = -logFit A y := by
  funext i
  simp only [logFit, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.neg_apply]

/-- The replicator field of `−f` is minus that of `f`. -/
lemma replicatorField_neg (f x : ι → ℝ) : replicatorField (-f) x = -replicatorField f x := by
  funext i
  simp only [replicatorField, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Time reversal: if `(x, y)` is an interior trajectory of the log-linear model for `−A`, `−B`
on `[0, ∞)`, then `t ↦ (x(−t), y(−t))` is an interior trajectory of the log-linear model for
`A`, `B` on `(−∞, 0]`. -/
lemma isLogSolution_neg_comp_neg {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ} {x : ℝ → ι → ℝ}
    {y : ℝ → κ → ℝ} (h : IsLogSolution (-A) (-B) (Ici 0) x y) :
    IsLogSolution A B (Iic 0) (fun t => x (-t)) (fun t => y (-t)) := by
  have hmaps : MapsTo (fun t : ℝ => -t) (Iic 0) (Ici 0) := fun s hs => by
    simpa using hs
  have hmem : ∀ t ∈ Iic (0:ℝ), -t ∈ Ici (0:ℝ) := fun t ht => hmaps ht
  refine ⟨fun t ht => h.interior (-t) (hmem t ht), fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : HasDerivWithinAt (fun s => x (-s))
        ((-1 : ℝ) • replicatorField (logFit (-A) (y (-t))) (x (-t))) (Iic 0) t :=
      (h.derivA (-t) (hmem t ht)).scomp t (hasDerivAt_neg' (x := t)).hasDerivWithinAt hmaps
    rw [logFit_neg, replicatorField_neg, neg_one_smul, neg_neg] at h1
    exact h1
  · have h1 : HasDerivWithinAt (fun s => y (-s))
        ((-1 : ℝ) • replicatorField (logFit (-B) (x (-t))) (y (-t))) (Iic 0) t :=
      (h.derivB (-t) (hmem t ht)).scomp t (hasDerivAt_neg' (x := t)).hasDerivWithinAt hmaps
    rw [logFit_neg, replicatorField_neg, neg_one_smul, neg_neg] at h1
    exact h1

/-- Gluing a curve given on `[0, ∞)` and one given on `(−∞, 0]`: if `f` agrees with `f₁` on
`[0, ∞)` and with `f₂` on `(−∞, 0]`, and both have derivative `D` within their half-lines at
`t` (when `t` lies in them), then `f` has derivative `D` at `t`. -/
lemma hasDerivWithinAt_univ_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f₁ f₂ : ℝ → E} {D : E} {t : ℝ} (e₁ : EqOn f f₁ (Ici 0)) (e₂ : EqOn f f₂ (Iic 0))
    (d₁ : 0 ≤ t → HasDerivWithinAt f₁ D (Ici 0) t) (d₂ : t ≤ 0 → HasDerivWithinAt f₂ D (Iic 0) t) :
    HasDerivWithinAt f D univ t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (((d₂ ht.le).congr_of_mem (fun s hs => e₂ hs) ht.le).hasDerivAt
      (Iic_mem_nhds ht)).hasDerivWithinAt
  · have h1 := (d₁ le_rfl).congr_of_mem (fun s hs => e₁ hs) (mem_Ici.2 le_rfl)
    have h2 := (d₂ le_rfl).congr_of_mem (fun s hs => e₂ hs) (mem_Iic.2 le_rfl)
    simpa only [Iic_union_Ici] using h2.union h1
  · exact (((d₁ ht.le).congr_of_mem (fun s hs => e₁ hs) ht.le).hasDerivAt
      (Ici_mem_nhds ht)).hasDerivWithinAt

/-- Gluing an interior trajectory of eq. (3) on `[0, ∞)` and one on `(−∞, 0]`: a pair `(x, y)`
that agrees with the first on `[0, ∞)` and with the second on `(−∞, 0]` is an interior
trajectory defined for all real times. -/
lemma isCoupledSolution_glue {fA : (ι → ℝ) → (κ → ℝ) → ι → ℝ}
    {fB : (ι → ℝ) → (κ → ℝ) → κ → ℝ} {x x₁ x₂ : ℝ → ι → ℝ} {y y₁ y₂ : ℝ → κ → ℝ}
    (h₁ : IsCoupledSolution fA fB (Ici 0) x₁ y₁) (h₂ : IsCoupledSolution fA fB (Iic 0) x₂ y₂)
    (ex₁ : EqOn x x₁ (Ici 0)) (ex₂ : EqOn x x₂ (Iic 0)) (ey₁ : EqOn y y₁ (Ici 0))
    (ey₂ : EqOn y y₂ (Iic 0)) : IsCoupledSolution fA fB univ x y := by
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · by_cases h0 : 0 ≤ t
    · rw [ex₁ (mem_Ici.2 h0), ey₁ (mem_Ici.2 h0)]
      exact h₁.interior t h0
    · have h0' : t ∈ Iic (0:ℝ) := (not_le.1 h0).le
      rw [ex₂ h0', ey₂ h0']
      exact h₂.interior t h0'
  · refine hasDerivWithinAt_univ_glue ex₁ ex₂ (fun ht => ?_) (fun ht => ?_)
    · rw [ex₁ (mem_Ici.2 ht), ey₁ (mem_Ici.2 ht)]; exact h₁.derivA t ht
    · rw [ex₂ (mem_Iic.2 ht), ey₂ (mem_Iic.2 ht)]; exact h₂.derivA t ht
  · refine hasDerivWithinAt_univ_glue ey₁ ey₂ (fun ht => ?_) (fun ht => ?_)
    · rw [ex₁ (mem_Ici.2 ht), ey₁ (mem_Ici.2 ht)]; exact h₁.derivB t ht
    · rw [ex₂ (mem_Iic.2 ht), ey₂ (mem_Iic.2 ht)]; exact h₂.derivB t ht

/-- The curve equal to `f₁` on `[0, ∞)` and to `t ↦ f₂(−t)` on `(−∞, 0)`, which agrees with
`t ↦ f₂(−t)` on `(−∞, 0]` when `f₁ 0 = f₂ 0`. -/
lemma eqOn_ite_neg {α : Type*} {f₁ f₂ : ℝ → α} (h : f₁ 0 = f₂ 0) :
    EqOn (fun t => if 0 ≤ t then f₁ t else f₂ (-t)) (fun t => f₂ (-t)) (Iic 0) := by
  intro t ht
  by_cases h0 : 0 ≤ t
  · have : t = 0 := le_antisymm ht h0
    subst this
    simp [h]
  · simp [h0]

end Inversion

section Existence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Footnote 6 to Corollary 2.2: "Each log-coordinate velocity is bounded by an affine function
of the largest absolute log-probability, so trajectories stay in the interior of the simplex in
finite time." For every `A`, `B` and every interior start `(x₀, y₀) ∈ 𝓢°ₙ × 𝓢°ₘ` there is an
interior trajectory of the log-linear model, eq. (6) "and likewise for B", defined for all
`t ≥ 0`. -/
theorem exists_logSolution (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ openSimplex ι) {y₀ : κ → ℝ} (hy₀ : y₀ ∈ openSimplex κ) :
    ∃ x y, IsLogSolution A B (Ici 0) x y ∧ x 0 = x₀ ∧ y 0 = y₀ := by
  have : Nonempty ι := nonempty_of_mem_openSimplex hx₀
  have : Nonempty κ := nonempty_of_mem_openSimplex hy₀
  have hsmooth : ContDiff ℝ 1 (evField (logFit A) (logFit B)) := by
    unfold evField
    exact ContDiff.prodMk (contDiff_pi.mpr fun i => (contDiff_logFit_softmax A i).comp
      contDiff_snd) (contDiff_pi.mpr fun k => (contDiff_logFit_softmax B k).comp contDiff_fst)
  set CA := ∑ i', ∑ k, |A i' k|
  set CB := ∑ k', ∑ i, |B k' i|
  have hCA : 0 ≤ CA := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCB : 0 ≤ CB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlA : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have hlB : 0 ≤ Real.log (Fintype.card ι) := Real.log_natCast_nonneg _
  have hg : ∀ z, ‖evField (logFit A) (logFit B) z‖ ≤ (2 * CA + 2 * CB) * ‖z‖
      + (CA * Real.log (Fintype.card κ) + CB * Real.log (Fintype.card ι)) := by
    intro z
    have h1 := norm_logFit_softmax_le A z.2
    have h2 := norm_logFit_softmax_le B z.1
    have hz1 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    have hz2 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have hz := norm_nonneg z
    rw [Prod.norm_def]
    refine max_le (h1.trans ?_) (h2.trans ?_)
    · nlinarith [mul_le_mul_of_nonneg_left hz1 hCA, mul_nonneg hCB hz, mul_nonneg hCB hlB]
    · nlinarith [mul_le_mul_of_nonneg_left hz2 hCB, mul_nonneg hCA hz, mul_nonneg hCA hlA]
  exact exists_coupledSolution_of_evField hsmooth.locallyLipschitz hg hx₀ hy₀

/-- Footnote 6 to Corollary 2.2, for all real times: for every `A`, `B` and every interior start
`(x₀, y₀) ∈ 𝓢°ₙ × 𝓢°ₘ` there is an interior trajectory of the log-linear model defined for all
`t ∈ ℝ`. Forward in time it is the trajectory of `exists_logSolution`; backward in time it is
`t ↦ (x(−t), y(−t))` for a forward trajectory `(x, y)` of the log-linear model of `−A`, `−B`
(`Inversion.isLogSolution_neg_comp_neg`). So `cor_2_2_univ` is not vacuous. -/
theorem exists_logSolution_univ (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ openSimplex ι) {y₀ : κ → ℝ} (hy₀ : y₀ ∈ openSimplex κ) :
    ∃ x y, IsLogSolution A B univ x y ∧ x 0 = x₀ ∧ y 0 = y₀ := by
  obtain ⟨xf, yf, hf, hxf, hyf⟩ := exists_logSolution A B hx₀ hy₀
  obtain ⟨xb, yb, hb, hxb, hyb⟩ := exists_logSolution (-A) (-B) hx₀ hy₀
  refine ⟨fun t => if 0 ≤ t then xf t else xb (-t), fun t => if 0 ≤ t then yf t else yb (-t),
    isCoupledSolution_glue hf (isLogSolution_neg_comp_neg hb) (fun t ht => by simp [mem_Ici.1 ht])
      (eqOn_ite_neg (hxf.trans hxb.symm)) (fun t ht => by simp [mem_Ici.1 ht])
      (eqOn_ite_neg (hyf.trans hyb.symm)), ?_, ?_⟩
  · simp [hxf]
  · simp [hyf]

/-- `v ↦ A ln(exp v) = A v` is smooth. -/
lemma Inversion.contDiff_logFit_exp (A : Matrix ι κ ℝ) :
    ContDiff ℝ 1 (fun v : κ → ℝ => logFit A (fun k => Real.exp (v k))) := by
  have eA : (fun v : κ → ℝ => logFit A (fun k => Real.exp (v k)))
      = fun v i => ∑ k, A i k * v k := by
    funext v i
    simp only [logFit, Real.log_exp]
  rw [eA]
  exact contDiff_pi.mpr fun i => ContDiff.sum fun k _ =>
    contDiff_const.mul (contDiff_apply ℝ (fun _ : κ => ℝ) k)

/-- Footnote 6 to Corollary 2.2, uniqueness: two interior trajectories of the log-linear model on
`[0, ∞)` with the same start agree for all `t ≥ 0`. -/
theorem logSolution_unique {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ} {x x' : ℝ → ι → ℝ}
    {y y' : ℝ → κ → ℝ} (h : IsLogSolution A B (Ici 0) x y) (h' : IsLogSolution A B (Ici 0) x' y')
    (hx : x 0 = x' 0) (hy : y 0 = y' 0) : ∀ t ∈ Ici (0:ℝ), x t = x' t ∧ y t = y' t :=
  coupledSolution_unique (Inversion.contDiff_logFit_exp A) (Inversion.contDiff_logFit_exp B) h h'
    hx hy

/-- Footnote 6 to Corollary 2.2, "trajectories stay in the interior of the simplex in finite
time", in the form of uniqueness on finite intervals: an interior trajectory of the log-linear
model on `[0, T)` agrees there with the interior trajectory on `[0, ∞)` that has the same start
(which exists, `exists_logSolution`). So no solution started in the interior reaches the boundary
at a finite time. -/
theorem logSolution_unique_Ico {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ} {T : ℝ}
    {x x' : ℝ → ι → ℝ} {y y' : ℝ → κ → ℝ} (h : IsLogSolution A B (Ico 0 T) x y)
    (h' : IsLogSolution A B (Ici 0) x' y') (hx : x 0 = x' 0) (hy : y 0 = y' 0) :
    ∀ t ∈ Ico (0:ℝ) T, x t = x' t ∧ y t = y' t :=
  coupledSolution_unique_Ico (Inversion.contDiff_logFit_exp A) (Inversion.contDiff_logFit_exp B)
    h (IsCoupledSolution.mono h' Ico_subset_Ici_self) hx hy

/-- The same for the linear model (Section 2.1): for every `A`, `B` and every interior start there
is an interior trajectory of the bimatrix replicator equations defined for all `t ≥ 0`. -/
theorem exists_linSolution (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ openSimplex ι) {y₀ : κ → ℝ} (hy₀ : y₀ ∈ openSimplex κ) :
    ∃ x y, IsLinSolution A B (Ici 0) x y ∧ x 0 = x₀ ∧ y 0 = y₀ := by
  have : Nonempty ι := nonempty_of_mem_openSimplex hx₀
  have : Nonempty κ := nonempty_of_mem_openSimplex hy₀
  have hsmooth : ContDiff ℝ 1 (evField (linFit A) (linFit B)) := by
    unfold evField
    exact ContDiff.prodMk (contDiff_pi.mpr fun i => (contDiff_linFit_softmax A i).comp
      contDiff_snd) (contDiff_pi.mpr fun k => (contDiff_linFit_softmax B k).comp contDiff_fst)
  have hg : ∀ z, ‖evField (linFit A) (linFit B) z‖
      ≤ 0 * ‖z‖ + ((∑ i', ∑ k, |A i' k|) + ∑ k', ∑ i, |B k' i|) := by
    intro z
    have h1 := norm_linFit_softmax_le A z.2
    have h2 := norm_linFit_softmax_le B z.1
    have hCA : 0 ≤ ∑ i', ∑ k, |A i' k| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hCB : 0 ≤ ∑ k', ∑ i, |B k' i| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Prod.norm_def, zero_mul, zero_add]
    exact max_le (h1.trans (by linarith)) (h2.trans (by linarith))
  exact exists_coupledSolution_of_evField hsmooth.locallyLipschitz hg hx₀ hy₀

/-- Uniqueness for the linear model on `[0, ∞)`. -/
theorem linSolution_unique {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ} {x x' : ℝ → ι → ℝ}
    {y y' : ℝ → κ → ℝ} (h : IsLinSolution A B (Ici 0) x y) (h' : IsLinSolution A B (Ici 0) x' y')
    (hx : x 0 = x' 0) (hy : y 0 = y' 0) : ∀ t ∈ Ici (0:ℝ), x t = x' t ∧ y t = y' t := by
  have eA : (fun v : κ → ℝ => linFit A (fun k => Real.exp (v k)))
      = fun v i => ∑ k, A i k * Real.exp (v k) := by
    funext v i
    simp only [linFit, Matrix.mulVec, dotProduct]
  have eB : (fun u : ι → ℝ => linFit B (fun i => Real.exp (u i)))
      = fun u k => ∑ i, B k i * Real.exp (u i) := by
    funext u k
    simp only [linFit, Matrix.mulVec, dotProduct]
  refine coupledSolution_unique ?_ ?_ h h' hx hy
  · rw [eA]
    exact contDiff_pi.mpr fun i => ContDiff.sum fun k _ =>
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : κ => ℝ) k))
  · rw [eB]
    exact contDiff_pi.mpr fun k => ContDiff.sum fun i _ =>
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : ι => ℝ) i))

/-- The bound of footnote 6 to Corollary 2.2: "Each log-coordinate velocity is bounded by an
affine function of the largest absolute log-probability". If `|ln y_k| ≤ M` for every `k`, then
`|d/dt ln x_i| = |f_i^A − f̄^A| ≤ 2 (Σ_{i,k} |A_ik|) M` for every `x` in the simplex. -/
theorem Inversion.abs_excess_logFit_le (A : Matrix ι κ ℝ) {x : ι → ℝ}
    (hx : x ∈ closedSimplex ι) (y : κ → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ k, |Real.log (y k)| ≤ M) (i : ι) :
    |logFit A y i - ∑ j, x j * logFit A y j| ≤ 2 * (∑ i', ∑ k, |A i' k|) * M := by
  set C := ∑ i', ∑ k, |A i' k|
  have hf : ∀ j, |logFit A y j| ≤ C * M := by
    intro j
    have h1 : |logFit A y j| ≤ (∑ k, |A j k|) * M := by
      unfold logFit
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM k) (abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right (sum_abs_le_total A j) hM0)
  have hbar : |∑ j, x j * logFit A y j| ≤ C * M := by
    calc |∑ j, x j * logFit A y j| ≤ ∑ j, x j * (C * M) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_of_nonneg (hx.1 j)]
          exact mul_le_mul_of_nonneg_left (hf j) (hx.1 j)
      _ = C * M := by rw [← Finset.sum_mul, hx.2, one_mul]
  calc |logFit A y i - ∑ j, x j * logFit A y j|
      ≤ |logFit A y i| + |∑ j, x j * logFit A y j| := abs_sub _ _
    _ ≤ C * M + C * M := add_le_add (hf i) hbar
    _ = 2 * C * M := by ring

end Existence

end DominanceInversion

import DominanceInversion.Defs

/-!
# The payoff gauge (Sections 2.3 and 2.4)

The transformations `A ↦ A + 𝟏cᵀ`, `B ↦ B + 𝟏dᵀ` of Section 2.3 ("gauge transformations") and
the unnumbered claims of Sections 2.3 and 2.4 about them.

Contents (all unnumbered in the paper; the place is given). Everything is in the namespace
`DominanceInversion.Gauge`.
* Section 2.3, invariance of both models: `linFit_gauge` (the common term `cᵀy`),
  `logFit_gauge` (the common term `cᵀ ln y`), `excessFitness_add_const`,
  `replicatorField_add_const`, `replicatorField_linFit_gauge`, `replicatorField_logFit_gauge`,
  and at the level of trajectories `isLinSolution_gauge_iff`, `isLogSolution_gauge_iff`.
* Section 2.4, the likelihood `lᵢ(y) = Πₖ yₖ^{Aᵢₖ}`: `logFit_eq_log_lik`, `lik_gauge` (the
  common factor `Πₖ yₖ^{cₖ}`), `lik_gauge_div` (likelihood ratios are gauge invariant),
  `posterior_gauge` (the factor cancels in the Bayesian posterior, for a prior in the simplex;
  `posterior_denom_pos`: the normalising sum is then strictly positive).
* Section 2.4, non-negative representatives: `gauge_nonneg_of_le`, `gauge_nonneg_iff`
  (`cₖ ≥ maxᵢ(-Aᵢₖ)`), `exists_gauge_nonneg`, `exists_gauge_nonneg_bimatrix`.
* Section 2.4 and footnote 5, the Prisoner's Dilemma `(R, S, T, P) = (3, 0, 5, 1)`:
  `pd_rowNormalise`, `pd_shift`, `pd_shift_rowNormalise`, `pd_profiles_differ`,
  `pd_shift_same_field_lin`, `pd_shift_same_field_log`, `pd_shift_same_solutions_lin`,
  `pd_shift_same_solutions_log`; row rescaling `linFit_scaleRows`, `logFit_scaleRows`,
  `pd_scaleRows_changes_lin`, `pd_scaleRows_changes_log`, `pd_rowNormalise_changes_field_lin`,
  `pd_rowNormalise_changes_field_log`.
* Section 2.4, the conventional representation `Aᵢₖ = ln pᵢ(k)`: `linFit_logProb`,
  `convRepresentable_iff_expectedLogLik`, `convRepresentable_iff_expectedLogLik_common`.
-/

open Matrix

namespace DominanceInversion

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Gauge

/-! ## Section 2.3: both models are gauge invariant -/

omit [Fintype ι] in
/-- Section 2.3: under the linear model the gauge `A ↦ A + 𝟏cᵀ` "adds a common term to
every component of the corresponding fitness vector"; the term is `cᵀy`. Holds for every `y`. -/
theorem linFit_gauge (A : Matrix ι κ ℝ) (c y : κ → ℝ) (i : ι) :
    linFit (gauge A c) y i = linFit A y i + c ⬝ᵥ y := by
  simp only [linFit, gauge, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

omit [Fintype ι] in
/-- Section 2.3: "Under the log-linear model, the added common term is `cᵀ ln y`."
Holds for every `y` (it is an identity of finite sums). -/
theorem logFit_gauge (A : Matrix ι κ ℝ) (c y : κ → ℝ) (i : ι) :
    logFit (gauge A c) y i = logFit A y i + ∑ k, c k * Real.log (y k) := by
  simp only [logFit, gauge, add_mul, Finset.sum_add_distrib]

/-- Section 2.3: "the common term cancels in the excess fitness". The excess fitness
`fᵢ - Σⱼ xⱼ fⱼ` is unchanged by adding a constant `a` to every `fᵢ`, when `Σⱼ xⱼ = 1`. -/
theorem excessFitness_add_const (f x : ι → ℝ) (a : ℝ) (hx : ∑ j, x j = 1) (i : ι) :
    (f i + a) - ∑ j, x j * (f j + a) = f i - ∑ j, x j * f j := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx, one_mul]
  ring

/-- The right-hand side of eq. (1) is unchanged by adding a common term to the fitness,
when `Σⱼ xⱼ = 1`. -/
theorem replicatorField_add_const (f x : ι → ℝ) (a : ℝ) (hx : ∑ j, x j = 1) :
    replicatorField (fun i => f i + a) x = replicatorField f x := by
  funext i
  simp only [replicatorField]
  rw [excessFitness_add_const f x a hx i]

/-- Section 2.3: "The replicator equations are invariant under the transformations
`A ↦ A + 𝟏ₙcᵀ`", linear model, at every `x` with `Σⱼ xⱼ = 1` and every `y`. -/
theorem replicatorField_linFit_gauge (A : Matrix ι κ ℝ) (c : κ → ℝ) {x : ι → ℝ}
    (hx : ∑ j, x j = 1) (y : κ → ℝ) :
    replicatorField (linFit (gauge A c) y) x = replicatorField (linFit A y) x := by
  have : linFit (gauge A c) y = fun i => linFit A y i + c ⬝ᵥ y := funext (linFit_gauge A c y)
  rw [this, replicatorField_add_const _ _ _ hx]

/-- Section 2.3: the same invariance for the log-linear model eq. (5), at every `x` with
`Σⱼ xⱼ = 1` and every `y`. -/
theorem replicatorField_logFit_gauge (A : Matrix ι κ ℝ) (c : κ → ℝ) {x : ι → ℝ}
    (hx : ∑ j, x j = 1) (y : κ → ℝ) :
    replicatorField (logFit (gauge A c) y) x = replicatorField (logFit A y) x := by
  have : logFit (gauge A c) y = fun i => logFit A y i + ∑ k, c k * Real.log (y k) :=
    funext (logFit_gauge A c y)
  rw [this, replicatorField_add_const _ _ _ hx]

/-- Interior trajectories of eq. (3) depend on the fitnesses only through the right-hand sides
of eq. (1) on the open simplices. -/
theorem isCoupledSolution_congr {fA fA' : (ι → ℝ) → (κ → ℝ) → ι → ℝ}
    {fB fB' : (ι → ℝ) → (κ → ℝ) → κ → ℝ}
    (hA : ∀ x ∈ openSimplex ι, ∀ y ∈ openSimplex κ,
      replicatorField (fA x y) x = replicatorField (fA' x y) x)
    (hB : ∀ x ∈ openSimplex ι, ∀ y ∈ openSimplex κ,
      replicatorField (fB x y) y = replicatorField (fB' x y) y)
    (s : Set ℝ) (x : ℝ → ι → ℝ) (y : ℝ → κ → ℝ) :
    IsCoupledSolution fA fB s x y ↔ IsCoupledSolution fA' fB' s x y := by
  constructor
  · intro h
    refine ⟨h.interior, fun t ht => ?_, fun t ht => ?_⟩
    · rw [← hA _ (h.interior t ht).1 _ (h.interior t ht).2]; exact h.derivA t ht
    · rw [← hB _ (h.interior t ht).1 _ (h.interior t ht).2]; exact h.derivB t ht
  · intro h
    refine ⟨h.interior, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hA _ (h.interior t ht).1 _ (h.interior t ht).2]; exact h.derivA t ht
    · rw [hB _ (h.interior t ht).1 _ (h.interior t ht).2]; exact h.derivB t ht

/-- Section 2.3: "The replicator equations are invariant under the transformations
`A ↦ A + 𝟏ₙcᵀ`, `B ↦ B + 𝟏ₘdᵀ`, `c ∈ ℝᵐ`, `d ∈ ℝⁿ`": the interior trajectories of the
bimatrix replicator equations of Section 2.1 (linear model) are the same for gauge-equivalent
payoff matrices, on any set of times. -/
theorem isLinSolution_gauge_iff (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (c : κ → ℝ) (d : ι → ℝ)
    (s : Set ℝ) (x : ℝ → ι → ℝ) (y : ℝ → κ → ℝ) :
    IsLinSolution (gauge A c) (gauge B d) s x y ↔ IsLinSolution A B s x y :=
  Gauge.isCoupledSolution_congr
    (fun _ hx y _ => replicatorField_linFit_gauge A c hx.2 y)
    (fun x _ _ hy => replicatorField_linFit_gauge B d hy.2 x) s x y

/-- Section 2.3: the same invariance for the log-linear model, eq. (6) "and likewise
for B": interior trajectories are the same for gauge-equivalent payoff matrices. -/
theorem isLogSolution_gauge_iff (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (c : κ → ℝ) (d : ι → ℝ)
    (s : Set ℝ) (x : ℝ → ι → ℝ) (y : ℝ → κ → ℝ) :
    IsLogSolution (gauge A c) (gauge B d) s x y ↔ IsLogSolution A B s x y :=
  Gauge.isCoupledSolution_congr
    (fun _ hx y _ => replicatorField_logFit_gauge A c hx.2 y)
    (fun x _ _ hy => replicatorField_logFit_gauge B d hy.2 x) s x y

/-! ## Section 2.4: the multinomial likelihood -/

/-- The likelihood `lᵢ(y) = Πₖ yₖ^{Aᵢₖ}` of Section 2.4 (real powers). -/
noncomputable def lik (A : Matrix ι κ ℝ) (y : κ → ℝ) (i : ι) : ℝ := ∏ k, y k ^ A i k

/-- The Bayesian posterior `xᵢ lᵢ / Σⱼ xⱼ lⱼ` with prior `x` and likelihoods `lᵢ`. -/
noncomputable def posterior (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) (i : ι) : ℝ :=
  x i * lik A y i / ∑ j, x j * lik A y j

omit [Fintype ι] in
theorem lik_pos (A : Matrix ι κ ℝ) {y : κ → ℝ} (hy : ∀ k, 0 < y k) (i : ι) : 0 < lik A y i :=
  Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hy k) _

omit [Fintype ι] in
/-- Section 2.4: `fᵢᴬ(x, y) = Σₖ Aᵢₖ ln yₖ = ln Πₖ yₖ^{Aᵢₖ} = ln lᵢ(y)`, for `y` with
strictly positive entries (in particular on the open simplex). -/
theorem logFit_eq_log_lik (A : Matrix ι κ ℝ) {y : κ → ℝ} (hy : ∀ k, 0 < y k) (i : ι) :
    logFit A y i = Real.log (lik A y i) := by
  rw [lik, Real.log_prod (fun k _ => (Real.rpow_pos_of_pos (hy k) _).ne')]
  simp only [logFit]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.log_rpow (hy k)]

omit [Fintype ι] in
/-- Section 2.4: "Under the likelihood interpretation, the gauge multiplies every `lᵢ`
by the common factor `Πₖ yₖ^{cₖ}`." For `y` with strictly positive entries. -/
theorem lik_gauge (A : Matrix ι κ ℝ) (c : κ → ℝ) {y : κ → ℝ} (hy : ∀ k, 0 < y k) (i : ι) :
    lik (gauge A c) y i = lik A y i * ∏ k, y k ^ c k := by
  simp only [lik, gauge, Real.rpow_add (hy _), Finset.prod_mul_distrib]

omit [Fintype ι] in
/-- Section 2.4: "The operative content of the fitness is the likelihood ratios
`lᵢ/lⱼ`, and these are gauge-invariant." -/
theorem lik_gauge_div (A : Matrix ι κ ℝ) (c : κ → ℝ) {y : κ → ℝ} (hy : ∀ k, 0 < y k)
    (i j : ι) : lik (gauge A c) y i / lik (gauge A c) y j = lik A y i / lik A y j := by
  have hC : 0 < ∏ k, y k ^ c k := Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hy k) _
  rw [lik_gauge A c hy, lik_gauge A c hy, mul_div_mul_right _ _ hC.ne']

/-- The normalising sum `Σⱼ xⱼ lⱼ(y)` of the Bayesian posterior is strictly positive for a prior
`x` in the simplex `𝓢ₙ` and `y` with strictly positive entries, so the posterior is a genuine
quotient (no use of the convention `a / 0 = 0`). -/
theorem posterior_denom_pos (A : Matrix ι κ ℝ) {x : ι → ℝ} (hx : x ∈ closedSimplex ι)
    {y : κ → ℝ} (hy : ∀ k, 0 < y k) : 0 < ∑ j, x j * lik A y j := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < x j := by
    by_contra h
    push Not at h
    have : ∑ j, x j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hx.1 j)
    rw [hx.2] at this
    exact one_ne_zero this
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hx.1 j) (lik_pos A hy j).le)
    ⟨j₀, Finset.mem_univ _, mul_pos hj₀ (lik_pos A hy j₀)⟩

/-- Section 2.4: the common factor `Πₖ yₖ^{cₖ}` "cancels in the Bayesian posterior". For a
prior `x` in the simplex `𝓢ₙ` and `y` with strictly positive entries both normalising sums are
strictly positive (`posterior_denom_pos`), so the identity does not rest on the convention
`a / 0 = 0`. -/
theorem posterior_gauge (A : Matrix ι κ ℝ) (c : κ → ℝ) {x : ι → ℝ} (hx : x ∈ closedSimplex ι)
    {y : κ → ℝ} (hy : ∀ k, 0 < y k) (i : ι) : posterior (gauge A c) x y i = posterior A x y i := by
  have hC : 0 < ∏ k, y k ^ c k := Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hy k) _
  have hS := posterior_denom_pos A hx hy
  have hSg := posterior_denom_pos (gauge A c) hx hy
  simp only [posterior] at hSg ⊢
  rw [div_eq_div_iff hSg.ne' hS.ne']
  simp only [lik_gauge A c hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Section 2.4: non-negative representatives -/

omit [Fintype ι] [Fintype κ] in
/-- Section 2.4: "Negative payoff entries are removed by the same mechanism, as choosing
`cₖ ≥ maxᵢ(-Aᵢₖ)` gives a gauge-equivalent matrix with every entry non-negative." Stated with
`cₖ ≥ -Aᵢₖ` for every `i`, which is the same condition when there is at least one row and
needs no maximum (see `gauge_nonneg_iff`). -/
theorem gauge_nonneg_of_le (A : Matrix ι κ ℝ) (c : κ → ℝ) (hc : ∀ i k, -A i k ≤ c k) :
    ∀ i k, 0 ≤ gauge A c i k := by
  intro i k
  simp only [gauge]
  linarith [hc i k]

omit [Fintype κ] in
/-- Section 2.4, with the maximum: for at least one row, the representative `A + 𝟏cᵀ`
has every entry non-negative if and only if `cₖ ≥ maxᵢ(-Aᵢₖ)` for every `k`.
(With no rows the maximum is undefined and the claim is vacuous: every gauge representative
of the empty matrix has non-negative entries, see `exists_gauge_nonneg`.) -/
theorem gauge_nonneg_iff [Nonempty ι] (A : Matrix ι κ ℝ) (c : κ → ℝ) :
    (∀ i k, 0 ≤ gauge A c i k) ↔
      ∀ k, Finset.univ.sup' Finset.univ_nonempty (fun i => -A i k) ≤ c k := by
  constructor
  · intro h k
    rw [Finset.sup'_le_iff]
    intro i _
    have := h i k
    simp only [gauge] at this
    linarith
  · intro h
    apply gauge_nonneg_of_le
    intro i k
    exact (Finset.le_sup' (fun i => -A i k) (Finset.mem_univ i)).trans (h k)

omit [Fintype κ] in
/-- Section 2.4: every payoff matrix has a gauge representative with every entry
non-negative (no hypothesis on the number of rows). -/
theorem exists_gauge_nonneg (A : Matrix ι κ ℝ) : ∃ c : κ → ℝ, ∀ i k, 0 ≤ gauge A c i k := by
  refine ⟨fun k => ∑ i, |A i k|, gauge_nonneg_of_le A _ fun i k => ?_⟩
  calc -A i k ≤ |A i k| := neg_le_abs _
    _ ≤ ∑ j, |A j k| :=
      Finset.single_le_sum (f := fun j => |A j k|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

/-- Section 2.4: "Each bimatrix game, including the zero-sum games of §3, has a
representative in which every row is a pseudo-count vector", i.e. both payoff matrices have
non-negative gauge representatives at once; by `isLinSolution_gauge_iff` and
`isLogSolution_gauge_iff` the representative has the same trajectories in both models. -/
theorem exists_gauge_nonneg_bimatrix (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) :
    ∃ (c : κ → ℝ) (d : ι → ℝ), (∀ i k, 0 ≤ gauge A c i k) ∧ ∀ k i, 0 ≤ gauge B d k i := by
  obtain ⟨c, hc⟩ := exists_gauge_nonneg A
  obtain ⟨d, hd⟩ := exists_gauge_nonneg B
  exact ⟨c, d, hc, hd⟩

/-! ## Section 2.4 and footnote 5: row normalisation is not a gauge transformation -/

/-- The Prisoner's Dilemma of footnote 5: `(R, S, T, P) = (3, 0, 5, 1)`. -/
def pd : Payoffs := ⟨3, 0, 5, 1⟩

/-- Rescaling the rows of `A`: row `i` is multiplied by `λᵢ` (Section 2.4, "rescaling a single
row (`fᵢ ↦ λᵢ fᵢ`)"). -/
def scaleRows (A : Matrix ι κ ℝ) (lam : ι → ℝ) : Matrix ι κ ℝ := fun i k => lam i * A i k

/-- Row normalisation: each row divided by its sum ("row-normalising", footnote 5). -/
noncomputable def rowNormalise (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  fun i k => A i k / ∑ l, A i l

omit [Fintype ι] in
theorem rowNormalise_eq_scaleRows (A : Matrix ι κ ℝ) :
    rowNormalise A = scaleRows A (fun i => (∑ l, A i l)⁻¹) := by
  funext i k
  simp [rowNormalise, scaleRows, div_eq_inv_mul]

omit [Fintype ι] in
/-- Section 2.4: rescaling row `i` multiplies the linear fitness `fᵢ` by `λᵢ`. -/
theorem linFit_scaleRows (A : Matrix ι κ ℝ) (lam : ι → ℝ) (y : κ → ℝ) (i : ι) :
    linFit (scaleRows A lam) y i = lam i * linFit A y i := by
  simp only [linFit, scaleRows, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

omit [Fintype ι] in
/-- Section 2.4: rescaling row `i` multiplies the log-linear fitness `fᵢ` by `λᵢ`. -/
theorem logFit_scaleRows (A : Matrix ι κ ℝ) (lam : ι → ℝ) (y : κ → ℝ) (i : ι) :
    logFit (scaleRows A lam) y i = lam i * logFit A y i := by
  simp only [logFit, scaleRows, Finset.mul_sum, mul_assoc]

/-- Footnote 5: "in a Prisoner's Dilemma with payoffs `(R, S, T, P) = (3, 0, 5, 1)`,
row-normalising gives the profiles `(1, 0)` and `(5/6, 1/6)`". -/
theorem pd_rowNormalise : rowNormalise pd.toMatrix = !![1, 0; 5 / 6, 1 / 6] := by
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [rowNormalise, pd, Payoffs.toMatrix, Fin.sum_univ_two] <;> norm_num

/-- Footnote 5: "first shifting all payoffs by `+10` (with `c = (10, 10)` and
`A ↦ A + 𝟏cᵀ`)" gives the matrix `[[13, 10], [15, 11]]`. -/
theorem pd_shift : gauge pd.toMatrix (fun _ => 10) = !![13, 10; 15, 11] := by
  funext i k
  fin_cases i <;> fin_cases k <;> simp [gauge, pd, Payoffs.toMatrix] <;> norm_num

/-- Footnote 5: after the shift, row-normalising "gives `(13/23, 10/23)` and
`(15/26, 11/26)`". -/
theorem pd_shift_rowNormalise :
    rowNormalise (gauge pd.toMatrix (fun _ => 10)) = !![13 / 23, 10 / 23; 15 / 26, 11 / 26] := by
  rw [pd_shift]
  funext i k
  fin_cases i <;> fin_cases k <;> simp [rowNormalise, Fin.sum_univ_two] <;> norm_num

/-- Footnote 5: "their profiles are different (e.g. `(1, 0) ≠ (13/23, 10/23)`)". -/
theorem pd_profiles_differ :
    rowNormalise pd.toMatrix 0 ≠ rowNormalise (gauge pd.toMatrix (fun _ => 10)) 0 := by
  rw [pd_rowNormalise, pd_shift_rowNormalise]
  intro h
  have := congrFun h 1
  norm_num at this

/-- Footnote 5: "The dynamics for these two examples are identical": the linear
replicator field of the shifted Prisoner's Dilemma equals that of the original one. -/
theorem pd_shift_same_field_lin {x : Fin 2 → ℝ} (hx : ∑ j, x j = 1) (y : Fin 2 → ℝ) :
    replicatorField (linFit !![13, 10; 15, 11] y) x = replicatorField (linFit pd.toMatrix y) x := by
  rw [← pd_shift, replicatorField_linFit_gauge _ _ hx]

/-- Footnote 5, log-linear model: the same identity of replicator fields. -/
theorem pd_shift_same_field_log {x : Fin 2 → ℝ} (hx : ∑ j, x j = 1) (y : Fin 2 → ℝ) :
    replicatorField (logFit !![13, 10; 15, 11] y) x = replicatorField (logFit pd.toMatrix y) x := by
  rw [← pd_shift, replicatorField_logFit_gauge _ _ hx]

/-- Footnote 5: "same orbits, velocities, etc.": against any opponent matrix `B`, the
shifted and the original Prisoner's Dilemma have the same interior trajectories (linear
model). -/
theorem pd_shift_same_solutions_lin (B : Matrix (Fin 2) (Fin 2) ℝ) (s : Set ℝ)
    (x y : ℝ → Fin 2 → ℝ) :
    IsLinSolution !![13, 10; 15, 11] B s x y ↔ IsLinSolution pd.toMatrix B s x y := by
  have h := isLinSolution_gauge_iff pd.toMatrix B (fun _ => 10) 0 s x y
  have hB : gauge B 0 = B := by funext i k; simp [gauge]
  rwa [pd_shift, hB] at h

/-- Footnote 5, log-linear model: the same trajectories. -/
theorem pd_shift_same_solutions_log (B : Matrix (Fin 2) (Fin 2) ℝ) (s : Set ℝ)
    (x y : ℝ → Fin 2 → ℝ) :
    IsLogSolution !![13, 10; 15, 11] B s x y ↔ IsLogSolution pd.toMatrix B s x y := by
  have h := isLogSolution_gauge_iff pd.toMatrix B (fun _ => 10) 0 s x y
  have hB : gauge B 0 = B := by funext i k; simp [gauge]
  rwa [pd_shift, hB] at h

/-- Section 2.4: "rescaling a single row (`fᵢ ↦ λᵢ fᵢ`) changes relative fitness
differences", linear model, on the Prisoner's Dilemma of footnote 5 at `y = (1/2, 1/2)`:
the difference `f₁ - f₂` is `-3/2`; after multiplying the first row by `1/3` (the factor that
normalises it) it is `-5/2`; after row-normalising both rows it is `0`. -/
theorem pd_scaleRows_changes_lin :
    linFit pd.toMatrix ![1 / 2, 1 / 2] 0 - linFit pd.toMatrix ![1 / 2, 1 / 2] 1 = -3 / 2 ∧
    linFit (scaleRows pd.toMatrix ![1 / 3, 1]) ![1 / 2, 1 / 2] 0 -
      linFit (scaleRows pd.toMatrix ![1 / 3, 1]) ![1 / 2, 1 / 2] 1 = -5 / 2 ∧
    linFit (rowNormalise pd.toMatrix) ![1 / 2, 1 / 2] 0 -
      linFit (rowNormalise pd.toMatrix) ![1 / 2, 1 / 2] 1 = 0 := by
  rw [pd_rowNormalise]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [linFit, scaleRows, pd, Payoffs.toMatrix, mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- Section 2.4, log-linear model: on the same example at `y = (1/2, 1/2)`, the
difference `f₁ - f₂` is `3 ln 2`; after multiplying the first row by `1/3` it is `5 ln 2`;
after row-normalising both rows it is `0`. -/
theorem pd_scaleRows_changes_log :
    logFit pd.toMatrix ![1 / 2, 1 / 2] 0 - logFit pd.toMatrix ![1 / 2, 1 / 2] 1 =
      3 * Real.log 2 ∧
    logFit (scaleRows pd.toMatrix ![1 / 3, 1]) ![1 / 2, 1 / 2] 0 -
      logFit (scaleRows pd.toMatrix ![1 / 3, 1]) ![1 / 2, 1 / 2] 1 = 5 * Real.log 2 ∧
    logFit (rowNormalise pd.toMatrix) ![1 / 2, 1 / 2] 0 -
      logFit (rowNormalise pd.toMatrix) ![1 / 2, 1 / 2] 1 = 0 := by
  rw [pd_rowNormalise]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [logFit, scaleRows, pd, Payoffs.toMatrix, Fin.sum_univ_two] <;> ring

/-- Section 2.4: row normalisation changes the dynamics (it is not a gauge
transformation), linear model: at `x = y = (1/2, 1/2)` the replicator field of the Prisoner's
Dilemma is non-zero, that of its row-normalised matrix is zero. -/
theorem pd_rowNormalise_changes_field_lin :
    replicatorField (linFit pd.toMatrix ![1 / 2, 1 / 2]) ![1 / 2, 1 / 2] 0 = -3 / 8 ∧
    replicatorField (linFit (rowNormalise pd.toMatrix) ![1 / 2, 1 / 2]) ![1 / 2, 1 / 2] = 0 := by
  rw [pd_rowNormalise]
  refine ⟨?_, ?_⟩
  · simp [replicatorField, linFit, pd, Payoffs.toMatrix, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · funext i
    fin_cases i <;>
      simp [replicatorField, linFit, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Section 2.4, log-linear model: at `x = y = (1/2, 1/2)` the replicator field of the
Prisoner's Dilemma is `(3/4) ln 2 ≠ 0` in the first component, that of its row-normalised
matrix is zero. -/
theorem pd_rowNormalise_changes_field_log :
    replicatorField (logFit pd.toMatrix ![1 / 2, 1 / 2]) ![1 / 2, 1 / 2] 0 =
      3 / 4 * Real.log 2 ∧
    replicatorField (logFit (rowNormalise pd.toMatrix) ![1 / 2, 1 / 2]) ![1 / 2, 1 / 2] = 0 := by
  rw [pd_rowNormalise]
  refine ⟨?_, ?_⟩
  · simp [replicatorField, logFit, pd, Payoffs.toMatrix, Fin.sum_univ_two]
    ring
  · funext i
    fin_cases i <;>
      simp [replicatorField, logFit, Fin.sum_univ_two] <;> ring

/-! ## Section 2.4: the conventional Bayesian representation -/

omit [Fintype ι] in
/-- Section 2.4: "setting `Aᵢₖ = ln pᵢ(k)` makes `(Ay)ᵢ = Σₖ yₖ ln pᵢ(k)` an expected
log-likelihood". -/
theorem linFit_logProb (p : ι → κ → ℝ) (y : κ → ℝ) (i : ι) :
    linFit (fun i k => Real.log (p i k)) y i = ∑ k, y k * Real.log (p i k) := by
  simp only [linFit, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

omit [Fintype ι] in
/-- Section 2.4: `ConvRepresentable A` is exactly the conventional Bayesian
representation as described in the text: for some gauge vector `c` and some assignment of
predictive distributions `pᵢ` (strictly positive, so that their logarithms are real), the
gauge representative's linear fitness is the expected log-likelihood `Σₖ yₖ ln pᵢ(k)` for every
strategy `i` simultaneously and every opponent strategy `y` in the simplex. -/
theorem convRepresentable_iff_expectedLogLik (A : Matrix ι κ ℝ) :
    ConvRepresentable A ↔
      ∃ (c : κ → ℝ) (p : ι → κ → ℝ), (∀ i, p i ∈ openSimplex κ) ∧
        ∀ y ∈ closedSimplex κ, ∀ i, linFit (gauge A c) y i = ∑ k, y k * Real.log (p i k) := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    choose p hp hpr using hc
    refine ⟨c, p, hp, fun y _ i => ?_⟩
    have : gauge A c = fun i k => Real.log (p i k) := funext fun i => funext fun k => hpr i k
    rw [this, linFit_logProb]
  · rintro ⟨c, p, hp, h⟩
    refine ⟨c, fun i => ⟨p i, hp i, fun k => ?_⟩⟩
    have hy : (Pi.single k 1 : κ → ℝ) ∈ closedSimplex κ := by
      refine ⟨fun j => ?_, by simp⟩
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    have := h _ hy i
    simpa [linFit, mulVec_single_one, Pi.single_apply] using this

omit [Fintype ι] in
/-- Section 2.4, robustness of "modulo the gauge": the representation exists even if
"modulo the gauge" is read as "up to an arbitrary common term `g(y)`" added to every
component of the fitness. Such a common term can always be taken of the form `cᵀy`. -/
theorem convRepresentable_iff_expectedLogLik_common (A : Matrix ι κ ℝ) :
    ConvRepresentable A ↔
      ∃ (g : (κ → ℝ) → ℝ) (p : ι → κ → ℝ), (∀ i, p i ∈ openSimplex κ) ∧
        ∀ y ∈ closedSimplex κ, ∀ i, linFit A y i + g y = ∑ k, y k * Real.log (p i k) := by
  classical
  rw [convRepresentable_iff_expectedLogLik]
  constructor
  · rintro ⟨c, p, hp, h⟩
    refine ⟨fun y => c ⬝ᵥ y, p, hp, fun y hy i => ?_⟩
    rw [← h y hy i, linFit_gauge]
  · rintro ⟨g, p, hp, h⟩
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨0, p, hp, fun y _ i => (IsEmpty.false i).elim⟩
    -- the gauge vector `cₖ = ln p_{i₀}(k) - A_{i₀ k}`
    refine ⟨fun k => Real.log (p i₀ k) - A i₀ k, p, hp, fun y hy i => ?_⟩
    have hsingle : ∀ k, (Pi.single k 1 : κ → ℝ) ∈ closedSimplex κ := by
      intro k
      refine ⟨fun j => ?_, by simp⟩
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    have hrow : ∀ i k, A i k + g (Pi.single k 1) = Real.log (p i k) := by
      intro i k
      have := h _ (hsingle k) i
      simpa [linFit, mulVec_single_one, Pi.single_apply] using this
    have hentry : ∀ k, gauge A (fun k => Real.log (p i₀ k) - A i₀ k) i k = Real.log (p i k) := by
      intro k
      simp only [gauge]
      linarith [hrow i k, hrow i₀ k]
    have : gauge A (fun k => Real.log (p i₀ k) - A i₀ k) i = fun k => Real.log (p i k) :=
      funext hentry
    simp only [linFit, mulVec, this, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end Gauge

end DominanceInversion

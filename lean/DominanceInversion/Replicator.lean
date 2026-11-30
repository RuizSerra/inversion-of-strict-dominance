import DominanceInversion.Defs

/-!
# The replicator equation: invariance of the simplex and growth of log-probabilities

Section 1 of the paper, eq. (1) to eq. (3).

* `replicator_sum_eq_zero` : the computation after eq. (1), "since `Σ ẋ_i = Σ x_i f_i(x) −
  (Σ x_i) f̄(x) = f̄(x) − f̄(x) = 0`, the probabilities always sum to unity"; with
  `Replicator.sum_replicatorField` for a point off the hyperplane.
* `replicator_sum_invariant`, `replicator_pos_invariant`, `replicator_nonneg_invariant`,
  `replicator_openSimplex_invariant`, `replicator_closedSimplex_invariant` (and the versions on
  `[0, ∞)`): "the simplex is an invariant set under the dynamics", for a solution of
  `ẋ = x (f(t) − f̄(t))` with a fitness that is continuous in time: a solution that starts on the
  hyperplane `Σ x_i = 1` stays on it, and the sign of each `x_i` is preserved for as long as the
  solution exists, because `ẋ_i = x_i · c_i(t)` with `c_i` continuous
  (`Replicator.linear_mul_exp_eq`: `x_i(t) = x_i(0) exp ∫₀ᵗ c_i`).
* `linear_openSimplex_invariant` : the same for the bimatrix replicator equations of Section 2.1,
  whose fitness is continuous along any solution.
* `hasDerivWithinAt_log_replicator` : eq. (2), `d/dt ln x_i = f_i − f̄`.
* `IsCoupledSolution.hasDerivWithinAt_log_x`, `IsCoupledSolution.hasDerivWithinAt_log_y` :
  eq. (2) along an interior trajectory of eq. (3); `IsCoupledSolution.hasDerivWithinAt_log_ratio_x`,
  `IsCoupledSolution.hasDerivWithinAt_log_ratio_y` : `d/dt ln(x_i/x_j) = f_i − f_j` (used in the
  proof of Proposition 2.3).

Interior trajectories of the log-linear and linear models exist on `[0, ∞)` from every interior
start (`exists_logSolution`, `exists_linSolution` in `Inversion.lean`).
-/

open Set Filter Topology

namespace DominanceInversion

namespace Replicator

variable {ι : Type*} [Fintype ι]

/-- The sum of the components of the replicator field at any point:
`Σ_i x_i (f_i − f̄) = (1 − Σ_i x_i) f̄`, with `f̄ = Σ_j x_j f_j`. -/
lemma sum_replicatorField (f x : ι → ℝ) :
    ∑ i, replicatorField f x i = (1 - ∑ i, x i) * ∑ j, x j * f j := by
  simp only [replicatorField, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- A scalar linear equation `u' = c(t) u` on `[0, T)` with `c` continuous:
`u(t) exp(−∫₀ᵗ c) = u(0)`. The derivative is taken within `[0, ∞)` (one-sided at `0`). -/
lemma linear_mul_exp_eq {u c : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn c (Ico 0 T))
    (hu : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (c t * u t) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, u t * Real.exp (-∫ s in (0:ℝ)..t, c s) = u 0 := by
  intro t₁ ht₁
  have h0 : (0:ℝ) ≤ t₁ := ht₁.1
  have hsub : Icc 0 t₁ ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht₁.2⟩
  -- extend `c` from `[0, t₁]` to a continuous function on `ℝ`
  set ct : ℝ → ℝ := fun s => c (projIcc 0 t₁ h0 s) with hct
  have hctc : Continuous ct :=
    (hc.mono hsub).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun s => (projIcc 0 t₁ h0 s).2)
  have hcteq : ∀ s ∈ Icc 0 t₁, ct s = c s := fun s hs => by
    simp only [hct, projIcc_of_mem h0 hs]
  set E : ℝ → ℝ := fun s => ∫ r in (0:ℝ)..s, ct r with hE
  have hEd : ∀ s, HasDerivAt E (ct s) s := fun s =>
    (hctc.integral_hasStrictDerivAt 0 s).hasDerivAt
  set w : ℝ → ℝ := fun s => u s * Real.exp (-E s) with hw
  have hwd : ∀ s ∈ Ico 0 t₁, HasDerivWithinAt w 0 (Ici s) s := by
    intro s hs
    have hsT : s ∈ Ico 0 T := hsub ⟨hs.1, hs.2.le⟩
    have h1 := ((hu s hsT).mono (Ici_subset_Ici.mpr hs.1))
    have h2 : HasDerivWithinAt (fun r => Real.exp (-E r)) (Real.exp (-E s) * (-ct s))
        (Ici s) s := ((hEd s).neg.exp).hasDerivWithinAt
    have h3 := h1.mul h2
    rw [hcteq s ⟨hs.1, hs.2.le⟩] at h3
    convert h3 using 1
    ring
  have hwc : ContinuousOn w (Icc 0 t₁) := by
    intro s hs
    have hu' : ContinuousWithinAt u (Icc 0 t₁) s :=
      ((hu s (hsub hs)).continuousWithinAt).mono Icc_subset_Ici_self
    exact hu'.mul ((hEd s).continuousAt.neg.rexp.continuousWithinAt)
  have key := constant_of_has_deriv_right_zero hwc hwd t₁ ⟨h0, le_rfl⟩
  have hint : ∫ s in (0:ℝ)..t₁, c s = E t₁ := by
    simp only [hE]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h0] at hs
    exact (hcteq s hs).symm
  simp only [hw, hE, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at key
  rw [hint]
  exact key

end Replicator

open Replicator

section Algebra

variable {ι : Type*} [Fintype ι]

/-- Section 1, after eq. (1): "the simplex is an invariant set under the dynamics: since
`Σ ẋ_i = Σ x_i f_i(x) − (Σ x_i) f̄(x) = f̄(x) − f̄(x) = 0`, the probabilities always sum to
unity". The components of the replicator field sum to zero on the hyperplane `Σ x_i = 1`. -/
theorem replicator_sum_eq_zero (f : ι → ℝ) {x : ι → ℝ} (hx : ∑ i, x i = 1) :
    ∑ i, replicatorField f x i = 0 := by
  rw [sum_replicatorField, hx, sub_self, zero_mul]

end Algebra

section Invariance

variable {ι : Type*} [Fintype ι]

lemma Replicator.continuousOn_of_hasDerivWithinAt {x : ℝ → ι → ℝ} {v : ℝ → ι → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (v t) (Ici 0) t) : ContinuousOn x (Ico 0 T) :=
  fun t ht => ((hx t ht).continuousWithinAt).mono Ico_subset_Ici_self

lemma Replicator.continuousOn_meanFit {f x : ℝ → ι → ℝ} {T : ℝ} (hf : ContinuousOn f (Ico 0 T))
    (hx : ContinuousOn x (Ico 0 T)) : ContinuousOn (fun t => ∑ j, x t j * f t j) (Ico 0 T) := by
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact ((continuous_apply j).comp_continuousOn hx).mul ((continuous_apply j).comp_continuousOn hf)

/-! DEVIATION (Section 1, invariance of the simplex under eq. (1)): the paper's sentence is about
the dynamics without stated regularity. The statements below are for a solution on `[0, T)` (any
`T`, so "for as long as it exists"), forward in time, with the derivative taken within `[0, ∞)`,
and with the added hypothesis that the fitness `t ↦ f t` along the solution is continuous. Some
such hypothesis is needed: `u' = −f̄(t) u` with an unbounded `f̄` can leave `u = 0`. For the linear
model the hypothesis holds automatically (`linear_openSimplex_invariant`). -/

/-- Section 1, after eq. (1), as a statement about solutions: "the simplex is an invariant set
under the dynamics ... the probabilities always sum to unity". A solution of eq. (1),
`ẋ = replicatorField (f t) (x t)` on `[0, T)`, with a fitness `f` continuous in time, that starts
on the hyperplane `Σ x_i = 1` stays on it.

The hypothesis that `t ↦ f t` is continuous replaces the paper's tacit regularity of the fitness
along a trajectory (for eq. (3), `f t = f^A(x(t), y(t))`). -/
theorem replicator_sum_invariant {f x : ℝ → ι → ℝ} {T : ℝ} (hf : ContinuousOn f (Ico 0 T))
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (replicatorField (f t) (x t)) (Ici 0) t)
    (h0 : ∑ i, x 0 i = 1) : ∀ t ∈ Ico 0 T, ∑ i, x t i = 1 := by
  have hxc := Replicator.continuousOn_of_hasDerivWithinAt hx
  set c : ℝ → ℝ := fun t => -∑ j, x t j * f t j with hc
  have hcc : ContinuousOn c (Ico 0 T) := (Replicator.continuousOn_meanFit hf hxc).neg
  have hu : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => ∑ i, x s i - 1)
      (c t * (∑ i, x t i - 1)) (Ici 0) t := by
    intro t ht
    have hs := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun i _ => (hasDerivWithinAt_pi.mp (hx t ht)) i)
    have := hs.sub_const 1
    convert this using 1
    rw [sum_replicatorField, hc]
    ring
  intro t ht
  have key := linear_mul_exp_eq hcc hu t ht
  simp only [h0, sub_self] at key
  have hne := (Real.exp_pos (-∫ s in (0:ℝ)..t, c s)).ne'
  have : ∑ i, x t i - 1 = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h hne
  linarith

/-- The formula behind the invariance of the faces and the interior: along a solution of eq. (1)
on `[0, T)` with a fitness continuous in time, `x_i(t) exp(−∫₀ᵗ (f_i − f̄)) = x_i(0)`. -/
theorem replicator_component_formula {f x : ℝ → ι → ℝ} {T : ℝ} (hf : ContinuousOn f (Ico 0 T))
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (replicatorField (f t) (x t)) (Ici 0) t) (i : ι) :
    ∀ t ∈ Ico 0 T,
      x t i * Real.exp (-∫ s in (0:ℝ)..t, (f s i - ∑ j, x s j * f s j)) = x 0 i := by
  have hxc := Replicator.continuousOn_of_hasDerivWithinAt hx
  have hcc : ContinuousOn (fun t => f t i - ∑ j, x t j * f t j) (Ico 0 T) :=
    ((continuous_apply i).comp_continuousOn hf).sub (Replicator.continuousOn_meanFit hf hxc)
  refine linear_mul_exp_eq hcc fun t ht => ?_
  have := (hasDerivWithinAt_pi.mp (hx t ht)) i
  convert this using 1
  simp only [replicatorField]
  ring

/-- Positivity is preserved: "the simplex is an invariant set under the dynamics" (Section 1),
for the interior. A solution of eq. (1) on `[0, T)`, with a fitness continuous in time, whose
components are positive at `t = 0` keeps them positive for as long as it exists. -/
theorem replicator_pos_invariant {f x : ℝ → ι → ℝ} {T : ℝ} (hf : ContinuousOn f (Ico 0 T))
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (replicatorField (f t) (x t)) (Ici 0) t)
    (h0 : ∀ i, 0 < x 0 i) : ∀ t ∈ Ico 0 T, ∀ i, 0 < x t i := by
  intro t ht i
  have key := replicator_component_formula hf hx i t ht
  have he := Real.exp_pos (-∫ s in (0:ℝ)..t, (f s i - ∑ j, x s j * f s j))
  have := h0 i
  rw [← key] at this
  exact pos_of_mul_pos_left this he.le

/-- Non-negativity is preserved, so the faces of the simplex are invariant as well. -/
theorem replicator_nonneg_invariant {f x : ℝ → ι → ℝ} {T : ℝ} (hf : ContinuousOn f (Ico 0 T))
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (replicatorField (f t) (x t)) (Ici 0) t)
    (h0 : ∀ i, 0 ≤ x 0 i) : ∀ t ∈ Ico 0 T, ∀ i, 0 ≤ x t i := by
  intro t ht i
  have key := replicator_component_formula hf hx i t ht
  have he := Real.exp_pos (-∫ s in (0:ℝ)..t, (f s i - ∑ j, x s j * f s j))
  have := h0 i
  rw [← key] at this
  exact (mul_nonneg_iff_of_pos_right he).mp this

/-- Section 1: "the simplex is an invariant set under the dynamics", for the open simplex `𝓢°ₙ`:
a solution of eq. (1) on `[0, T)`, with a fitness continuous in time, that starts in the open
simplex stays in it for as long as it exists. -/
theorem replicator_openSimplex_invariant {f x : ℝ → ι → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Ico 0 T))
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (replicatorField (f t) (x t)) (Ici 0) t)
    (h0 : x 0 ∈ openSimplex ι) : ∀ t ∈ Ico 0 T, x t ∈ openSimplex ι := fun t ht =>
  ⟨replicator_pos_invariant hf hx h0.1 t ht, replicator_sum_invariant hf hx h0.2 t ht⟩

/-- Section 1: "the simplex is an invariant set under the dynamics", for the simplex `𝓢ₙ`: a
solution of eq. (1) on `[0, T)`, with a fitness continuous in time, that starts in the simplex
stays in it for as long as it exists. -/
theorem replicator_closedSimplex_invariant {f x : ℝ → ι → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Ico 0 T))
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (replicatorField (f t) (x t)) (Ici 0) t)
    (h0 : x 0 ∈ closedSimplex ι) : ∀ t ∈ Ico 0 T, x t ∈ closedSimplex ι := fun t ht =>
  ⟨replicator_nonneg_invariant hf hx h0.1 t ht, replicator_sum_invariant hf hx h0.2 t ht⟩

/-- The open simplex is invariant for a solution on `[0, ∞)`. -/
theorem replicator_openSimplex_invariant_Ici {f x : ℝ → ι → ℝ} (hf : ContinuousOn f (Ici 0))
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (replicatorField (f t) (x t)) (Ici 0) t)
    (h0 : x 0 ∈ openSimplex ι) : ∀ t ∈ Ici 0, x t ∈ openSimplex ι := fun t ht =>
  replicator_openSimplex_invariant (T := t + 1) (hf.mono Ico_subset_Ici_self)
    (fun s hs => hx s hs.1) h0 t ⟨ht, by linarith⟩

/-- The simplex is invariant for a solution on `[0, ∞)`. -/
theorem replicator_closedSimplex_invariant_Ici {f x : ℝ → ι → ℝ} (hf : ContinuousOn f (Ici 0))
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (replicatorField (f t) (x t)) (Ici 0) t)
    (h0 : x 0 ∈ closedSimplex ι) : ∀ t ∈ Ici 0, x t ∈ closedSimplex ι := fun t ht =>
  replicator_closedSimplex_invariant (T := t + 1) (hf.mono Ico_subset_Ici_self)
    (fun s hs => hx s hs.1) h0 t ⟨ht, by linarith⟩

/-- The invariance of the simplex for the bimatrix replicator equations of Section 2.1 (linear
model): a solution on `[0, T)` of `ẋ = replicatorField (A y) x`, `ẏ = replicatorField (B x) y`,
with no interior assumption, that starts in `𝓢°ₙ × 𝓢°ₘ` stays in it for as long as it exists. So
the interior condition built into `IsLinSolution` holds automatically. -/
theorem linear_openSimplex_invariant {κ : Type*} [Fintype κ] {A : Matrix ι κ ℝ}
    {B : Matrix κ ι ℝ} {x : ℝ → ι → ℝ} {y : ℝ → κ → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (replicatorField (linFit A (y t)) (x t)) (Ici 0) t)
    (hy : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (replicatorField (linFit B (x t)) (y t)) (Ici 0) t)
    (hx0 : x 0 ∈ openSimplex ι) (hy0 : y 0 ∈ openSimplex κ) :
    ∀ t ∈ Ico 0 T, x t ∈ openSimplex ι ∧ y t ∈ openSimplex κ := by
  have hxc := Replicator.continuousOn_of_hasDerivWithinAt hx
  have hyc := Replicator.continuousOn_of_hasDerivWithinAt hy
  have hA : ContinuousOn (fun t => linFit A (y t)) (Ico 0 T) := by
    refine continuousOn_pi.mpr fun a => ?_
    simp only [linFit, Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun b _ =>
      continuousOn_const.mul ((continuous_apply b).comp_continuousOn hyc)
  have hB : ContinuousOn (fun t => linFit B (x t)) (Ico 0 T) := by
    refine continuousOn_pi.mpr fun a => ?_
    simp only [linFit, Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun b _ =>
      continuousOn_const.mul ((continuous_apply b).comp_continuousOn hxc)
  intro t ht
  exact ⟨replicator_openSimplex_invariant hA hx hx0 t ht,
    replicator_openSimplex_invariant hB hy hy0 t ht⟩

end Invariance

section LogGrowth

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- eq. (2): "Dividing Equation (1) by `x_i` shows that the rate of change of the agent's
log-probability equals the excess fitness: `d/dt ln x_i = (1/x_i) d/dt x_i = f_i(x) − f̄(x)`".
At a time `t` where `x_i(t) > 0` and `ẋ = replicatorField f (x t)` (derivative within any set
`s`). -/
theorem hasDerivWithinAt_log_replicator {x : ℝ → ι → ℝ} {f : ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (replicatorField f (x t)) s t) {i : ι} (hi : 0 < x t i) :
    HasDerivWithinAt (fun τ => Real.log (x τ i)) (f i - ∑ j, x t j * f j) s t := by
  have h := ((hasDerivWithinAt_pi.mp hx) i).log hi.ne'
  convert h using 1
  simp only [replicatorField]
  field_simp

/-- eq. (2) along an interior trajectory of eq. (3), Agent A:
`d/dt ln x_i = f_i^A − f̄^A`. -/
theorem IsCoupledSolution.hasDerivWithinAt_log_x {fA : (ι → ℝ) → (κ → ℝ) → ι → ℝ}
    {fB : (ι → ℝ) → (κ → ℝ) → κ → ℝ} {s : Set ℝ} {x : ℝ → ι → ℝ} {y : ℝ → κ → ℝ}
    (h : IsCoupledSolution fA fB s x y) {t : ℝ} (ht : t ∈ s) (i : ι) :
    HasDerivWithinAt (fun τ => Real.log (x τ i))
      (fA (x t) (y t) i - ∑ j, x t j * fA (x t) (y t) j) s t :=
  hasDerivWithinAt_log_replicator (h.derivA t ht) ((h.interior t ht).1.1 i)

/-- eq. (2) along an interior trajectory of eq. (3), Agent B:
`d/dt ln y_k = f_k^B − f̄^B`. -/
theorem IsCoupledSolution.hasDerivWithinAt_log_y {fA : (ι → ℝ) → (κ → ℝ) → ι → ℝ}
    {fB : (ι → ℝ) → (κ → ℝ) → κ → ℝ} {s : Set ℝ} {x : ℝ → ι → ℝ} {y : ℝ → κ → ℝ}
    (h : IsCoupledSolution fA fB s x y) {t : ℝ} (ht : t ∈ s) (k : κ) :
    HasDerivWithinAt (fun τ => Real.log (y τ k))
      (fB (x t) (y t) k - ∑ l, y t l * fB (x t) (y t) l) s t :=
  hasDerivWithinAt_log_replicator (h.derivB t ht) ((h.interior t ht).2.1 k)

/-- The log-ratio form of eq. (2) used in the proof of Proposition 2.3 ("The replicator equation
gives `d/dt ln(x_i/x_j) = f_i^A − f_j^A`"), along an interior trajectory of eq. (3). -/
theorem IsCoupledSolution.hasDerivWithinAt_log_ratio_x {fA : (ι → ℝ) → (κ → ℝ) → ι → ℝ}
    {fB : (ι → ℝ) → (κ → ℝ) → κ → ℝ} {s : Set ℝ} {x : ℝ → ι → ℝ} {y : ℝ → κ → ℝ}
    (h : IsCoupledSolution fA fB s x y) {t : ℝ} (ht : t ∈ s) (i j : ι) :
    HasDerivWithinAt (fun τ => Real.log (x τ i / x τ j))
      (fA (x t) (y t) i - fA (x t) (y t) j) s t := by
  have hd := (h.hasDerivWithinAt_log_x ht i).sub (h.hasDerivWithinAt_log_x ht j)
  have heq : ∀ τ ∈ s, Real.log (x τ i / x τ j) = Real.log (x τ i) - Real.log (x τ j) :=
    fun τ hτ => Real.log_div ((h.interior τ hτ).1.1 i).ne' ((h.interior τ hτ).1.1 j).ne'
  refine (hd.congr heq (heq t ht)).congr_deriv ?_
  ring

/-- The log-ratio form of eq. (2) for Agent B: `d/dt ln(y_k/y_l) = f_k^B − f_l^B`. -/
theorem IsCoupledSolution.hasDerivWithinAt_log_ratio_y {fA : (ι → ℝ) → (κ → ℝ) → ι → ℝ}
    {fB : (ι → ℝ) → (κ → ℝ) → κ → ℝ} {s : Set ℝ} {x : ℝ → ι → ℝ} {y : ℝ → κ → ℝ}
    (h : IsCoupledSolution fA fB s x y) {t : ℝ} (ht : t ∈ s) (k l : κ) :
    HasDerivWithinAt (fun τ => Real.log (y τ k / y τ l))
      (fB (x t) (y t) k - fB (x t) (y t) l) s t := by
  have hd := (h.hasDerivWithinAt_log_y ht k).sub (h.hasDerivWithinAt_log_y ht l)
  have heq : ∀ τ ∈ s, Real.log (y τ k / y τ l) = Real.log (y τ k) - Real.log (y τ l) :=
    fun τ hτ => Real.log_div ((h.interior τ hτ).2.1 k).ne' ((h.interior τ hτ).2.1 l).ne'
  refine (hd.congr heq (heq t ht)).congr_deriv ?_
  ring

end LogGrowth

end DominanceInversion

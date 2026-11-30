import Mathlib

/-!
# One-variable asymptotics on `[t₀, ∞)`

Adapted from the calculus helpers of `RiskDominance/Coop.lean` and the comparison lemmas of
`RiskDominance/Growth.lean` of the formalisation of *Selection against risk dominance* (commit
`a74037b`, MIT licence, same author). There the trajectories live on `[0, ∞)` and derivatives
are one-sided; here the trajectories are defined for all real times, so every lemma takes a
two-sided derivative `HasDerivAt f (f' t) t` for `t ≥ t₀`.

All lemmas are in the namespace `DominanceInversion.Asymp`.

* `monotoneOn_Ici_of_deriv_nonneg`, `antitoneOn_Ici_of_deriv_nonpos`,
  `strictMonoOn_Ici_of_deriv_pos`, `strictAntiOn_Ici_of_deriv_neg`: monotonicity from the sign
  of the derivative.
* `add_mul_le_of_le_deriv`, `le_add_mul_of_deriv_le`: linear bounds from a bound on the
  derivative.
* `tendsto_atTop_of_deriv_ge`, `tendsto_atBot_of_deriv_le`: a derivative bounded away from zero
  forces divergence.
* `deriv_limit_eq_zero`: if `f` has a finite limit and `f'` converges, then `f' → 0`.
* `extLimit_of_monotoneOn`, `extLimit_of_antitoneOn`: a monotone function has a limit in
  `(-∞, +∞]`, an antitone one in `[-∞, +∞)`.
* `tendsto_of_abs_deriv_le_exp`: an exponentially small derivative gives a finite limit within
  `(C/λ) e^{-λ a}` of `f a`.
* `comp_neg`: time reversal, to obtain the statements for `t → -∞`.
-/

open Set Filter Topology

namespace DominanceInversion

namespace Asymp

/-- A function with derivative `f' ≥ 0` on `[t₀, ∞)` is monotone on `[t₀, ∞)`. -/
lemma monotoneOn_Ici_of_deriv_nonneg {f f' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t, t₀ ≤ t → HasDerivAt f (f' t) t) (h : ∀ t, t₀ ≤ t → 0 ≤ f' t) :
    MonotoneOn f (Ici t₀) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici t₀) ?_ ?_ ?_
  · intro t ht
    exact (hf t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hf t ht.le).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact h t ht.le

/-- A function with derivative `f' ≤ 0` on `[t₀, ∞)` is antitone on `[t₀, ∞)`. -/
lemma antitoneOn_Ici_of_deriv_nonpos {f f' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t, t₀ ≤ t → HasDerivAt f (f' t) t) (h : ∀ t, t₀ ≤ t → f' t ≤ 0) :
    AntitoneOn f (Ici t₀) := by
  have hm := monotoneOn_Ici_of_deriv_nonneg (f := fun t => -f t) (f' := fun t => -f' t)
    (fun t ht => (hf t ht).neg) (fun t ht => neg_nonneg.mpr (h t ht))
  intro x hx y hy hxy
  have := hm hx hy hxy
  simpa using this

/-- A function with derivative `f' > 0` on `[t₀, ∞)` is strictly increasing on `[t₀, ∞)`. -/
lemma strictMonoOn_Ici_of_deriv_pos {f f' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t, t₀ ≤ t → HasDerivAt f (f' t) t) (h : ∀ t, t₀ ≤ t → 0 < f' t) :
    StrictMonoOn f (Ici t₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici t₀) ?_ ?_
  · intro t ht
    exact (hf t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hf t ht.le).deriv]
    exact h t ht.le

/-- A function with derivative `f' < 0` on `[t₀, ∞)` is strictly decreasing on `[t₀, ∞)`. -/
lemma strictAntiOn_Ici_of_deriv_neg {f f' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t, t₀ ≤ t → HasDerivAt f (f' t) t) (h : ∀ t, t₀ ≤ t → f' t < 0) :
    StrictAntiOn f (Ici t₀) := by
  have hm := strictMonoOn_Ici_of_deriv_pos (f := fun t => -f t) (f' := fun t => -f' t)
    (fun t ht => (hf t ht).neg) (fun t ht => neg_pos.mpr (h t ht))
  intro x hx y hy hxy
  have := hm hx hy hxy
  simpa using this

/-- A derivative bounded below by `c` on `[a, ∞)` gives `f a + c (x - a) ≤ f x`. -/
lemma add_mul_le_of_le_deriv {f f' : ℝ → ℝ} {a c : ℝ}
    (hf : ∀ t, a ≤ t → HasDerivAt f (f' t) t) (hd : ∀ t, a ≤ t → c ≤ f' t) :
    ∀ x, a ≤ x → f a + c * (x - a) ≤ f x := by
  have hm := monotoneOn_Ici_of_deriv_nonneg (f := fun t => f t - c * t)
    (f' := fun t => f' t - c)
    (fun t ht => by
      have := (hf t ht).sub ((hasDerivAt_id t).const_mul c)
      simp only [mul_one] at this
      exact this)
    (fun t ht => sub_nonneg.mpr (hd t ht))
  intro x hx
  have := hm (self_mem_Ici) hx hx
  simp only at this
  linarith

/-- A derivative bounded above by `c` on `[a, ∞)` gives `f x ≤ f a + c (x - a)`. -/
lemma le_add_mul_of_deriv_le {f f' : ℝ → ℝ} {a c : ℝ}
    (hf : ∀ t, a ≤ t → HasDerivAt f (f' t) t) (hd : ∀ t, a ≤ t → f' t ≤ c) :
    ∀ x, a ≤ x → f x ≤ f a + c * (x - a) := by
  intro x hx
  have := add_mul_le_of_le_deriv (f := fun t => -f t) (f' := fun t => -f' t) (c := -c)
    (fun t ht => (hf t ht).neg) (fun t ht => neg_le_neg (hd t ht)) x hx
  linarith

/-- If the derivative is at least `c > 0` from time `t₁` on, the function tends to `+∞`. -/
lemma tendsto_atTop_of_deriv_ge {f f' : ℝ → ℝ} {t₁ c : ℝ} (hc : 0 < c)
    (hf : ∀ t, t₁ ≤ t → HasDerivAt f (f' t) t) (hf' : ∀ t, t₁ ≤ t → c ≤ f' t) :
    Tendsto f atTop atTop := by
  have hlow := add_mul_le_of_le_deriv hf hf'
  have hlin : Tendsto (fun t : ℝ => f t₁ + c * (t - t₁)) atTop atTop :=
    tendsto_atTop_add_const_left atTop _
      ((tendsto_atTop_add_const_right atTop (-t₁) tendsto_id).const_mul_atTop hc)
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨t₁, fun t ht => hlow t ht⟩) hlin

/-- If the derivative is at most `-c < 0` from time `t₁` on, the function tends to `-∞`. -/
lemma tendsto_atBot_of_deriv_le {f f' : ℝ → ℝ} {t₁ c : ℝ} (hc : 0 < c)
    (hf : ∀ t, t₁ ≤ t → HasDerivAt f (f' t) t) (hf' : ∀ t, t₁ ≤ t → f' t ≤ -c) :
    Tendsto f atTop atBot := by
  have := tendsto_atTop_of_deriv_ge (f := fun t => -f t) (f' := fun t => -f' t) hc
    (fun t ht => (hf t ht).neg) (fun t ht => by linarith [hf' t ht])
  exact tendsto_neg_atTop_iff.mp this

/-- If `f → L` (finite) and its derivative `f' → c` as `t → +∞`, then `c = 0`. -/
lemma deriv_limit_eq_zero {f f' : ℝ → ℝ} {t₀ L c : ℝ}
    (hf : ∀ t, t₀ ≤ t → HasDerivAt f (f' t) t)
    (hL : Tendsto f atTop (𝓝 L)) (hc : Tendsto f' atTop (𝓝 c)) : c = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : ∀ᶠ t in atTop, f' t < c / 2 := hc.eventually (gt_mem_nhds (by linarith))
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hev
    have hT := tendsto_atBot_of_deriv_le (f := f) (f' := f') (t₁ := max t₁ t₀) (c := -(c / 2))
      (by linarith) (fun t ht => hf t (le_trans (le_max_right _ _) ht))
      (fun t ht => by linarith [ht₁ t (le_trans (le_max_left _ _) ht)])
    exact not_tendsto_atBot_of_tendsto_nhds hL hT
  · have hev : ∀ᶠ t in atTop, c / 2 < f' t := hc.eventually (lt_mem_nhds (by linarith))
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hev
    have hT := tendsto_atTop_of_deriv_ge (f := f) (f' := f') (t₁ := max t₁ t₀) (c := c / 2)
      (by linarith) (fun t ht => hf t (le_trans (le_max_right _ _) ht))
      (fun t ht => (ht₁ t (le_trans (le_max_left _ _) ht)).le)
    exact not_tendsto_atTop_of_tendsto_nhds hL hT

/-- A function monotone on `[t₀, ∞)` tends to a real number or to `+∞`. -/
lemma extLimit_of_monotoneOn {f : ℝ → ℝ} {t₀ : ℝ} (hf : MonotoneOn f (Ici t₀)) :
    (∃ L, Tendsto f atTop (𝓝 L)) ∨ Tendsto f atTop atTop := by
  set g : ℝ → ℝ := fun t => f (max t t₀) with hg
  have hgm : Monotone g := fun x y hxy =>
    hf (le_max_right _ _ : t₀ ≤ max x t₀) (le_max_right _ _ : t₀ ≤ max y t₀)
      (max_le_max hxy le_rfl)
  have heq : g =ᶠ[atTop] f :=
    eventually_atTop.mpr ⟨t₀, fun t ht => by simp only [hg, max_eq_left ht]⟩
  by_cases hb : BddAbove (range g)
  · exact Or.inl ⟨_, (tendsto_atTop_ciSup hgm hb).congr' heq⟩
  · exact Or.inr ((tendsto_atTop_atTop_of_monotone' hgm hb).congr' heq)

/-- A function antitone on `[t₀, ∞)` tends to a real number or to `-∞`. -/
lemma extLimit_of_antitoneOn {f : ℝ → ℝ} {t₀ : ℝ} (hf : AntitoneOn f (Ici t₀)) :
    (∃ L, Tendsto f atTop (𝓝 L)) ∨ Tendsto f atTop atBot := by
  have hm : MonotoneOn (fun t => -f t) (Ici t₀) := fun x hx y hy hxy => neg_le_neg (hf hx hy hxy)
  rcases extLimit_of_monotoneOn hm with ⟨L, hL⟩ | h
  · exact Or.inl ⟨-L, by simpa using hL.neg⟩
  · exact Or.inr (tendsto_neg_atTop_iff.mp h)

/-- The limit of a function monotone on `[t₀, ∞)` is at least each of its values there. -/
lemma le_lim_of_monotoneOn {f : ℝ → ℝ} {t₀ L : ℝ} (hf : MonotoneOn f (Ici t₀))
    (hL : Tendsto f atTop (𝓝 L)) : ∀ t, t₀ ≤ t → f t ≤ L := by
  intro t ht
  refine ge_of_tendsto hL (eventually_atTop.mpr ⟨t, fun s hs => ?_⟩)
  exact hf ht (le_trans ht hs) hs

/-- The limit of a function antitone on `[t₀, ∞)` is at most each of its values there. -/
lemma lim_le_of_antitoneOn {f : ℝ → ℝ} {t₀ L : ℝ} (hf : AntitoneOn f (Ici t₀))
    (hL : Tendsto f atTop (𝓝 L)) : ∀ t, t₀ ≤ t → L ≤ f t := by
  intro t ht
  refine le_of_tendsto hL (eventually_atTop.mpr ⟨t, fun s hs => ?_⟩)
  exact hf ht (le_trans ht hs) hs

/-- If `|f'(t)| ≤ C e^{-λ t}` on `[a, ∞)` with `λ > 0`, then `f` converges as `t → +∞`, and its
limit is within `(C/λ) e^{-λ a}` of `f a`. -/
lemma tendsto_of_abs_deriv_le_exp {f f' : ℝ → ℝ} {a C lam : ℝ} (hlam : 0 < lam)
    (hf : ∀ t, a ≤ t → HasDerivAt f (f' t) t)
    (hd : ∀ t, a ≤ t → |f' t| ≤ C * Real.exp (-lam * t)) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧ |L - f a| ≤ C / lam * Real.exp (-lam * a) := by
  set E : ℝ → ℝ := fun t => C / lam * Real.exp (-lam * t) with hE
  have hEd : ∀ t, HasDerivAt E (-(C * Real.exp (-lam * t))) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => -lam * y) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have h2 := (h1.exp.const_mul (C / lam))
    have e : C / lam * (Real.exp (-lam * t) * -lam) = -(C * Real.exp (-lam * t)) := by
      field_simp
    rw [e] at h2
    exact h2
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -lam * t) atTop atBot := by
      have := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam)
      simpa [Function.comp_def] using this
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (C / lam)
    simpa [hE] using h2
  -- `f + E` is antitone and `f - E` is monotone on `[a, ∞)`.
  have hanti : AntitoneOn (fun t => f t + E t) (Ici a) :=
    antitoneOn_Ici_of_deriv_nonpos (f' := fun t => f' t + -(C * Real.exp (-lam * t)))
      (fun t ht => (hf t ht).add (hEd t))
      (fun t ht => by have := (abs_le.mp (hd t ht)).2; linarith)
  have hmono : MonotoneOn (fun t => f t - E t) (Ici a) :=
    monotoneOn_Ici_of_deriv_nonneg (f' := fun t => f' t - -(C * Real.exp (-lam * t)))
      (fun t ht => (hf t ht).sub (hEd t))
      (fun t ht => by have := (abs_le.mp (hd t ht)).1; linarith)
  have hCnn : 0 ≤ C := by
    have := (abs_nonneg (f' a)).trans (hd a le_rfl)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hEnn : ∀ t, 0 ≤ E t := fun t =>
    mul_nonneg (div_nonneg hCnn hlam.le) (Real.exp_pos _).le
  rcases extLimit_of_antitoneOn hanti with ⟨L, hL⟩ | hbot
  · have hfL : Tendsto f atTop (𝓝 L) := by
      have := hL.sub hE0
      simpa using this
    refine ⟨L, hfL, ?_⟩
    have hup := lim_le_of_antitoneOn hanti hL a le_rfl
    have hL' : Tendsto (fun t => f t - E t) atTop (𝓝 L) := by
      have := hfL.sub hE0
      simpa using this
    have hlo := le_lim_of_monotoneOn hmono hL' a le_rfl
    rw [abs_le]
    constructor <;> linarith
  · exfalso
    -- `f + E ≥ f - E ≥ f a - E a` on `[a, ∞)`, so `f + E` cannot tend to `-∞`.
    have hlow : ∀ᶠ t in atTop, f a - E a ≤ f t + E t :=
      eventually_atTop.mpr ⟨a, fun t ht => by
        have := hmono (self_mem_Ici) ht ht
        simp only at this
        linarith [hEnn t]⟩
    have := (tendsto_atBot.mp hbot (f a - E a - 1))
    obtain ⟨t, ht1, ht2⟩ := (hlow.and this).exists
    linarith

/-- Time reversal: if `f` has derivative `f' t` at every `t ≤ -t₀`, then `s ↦ f (-s)` has
derivative `-f' (-s)` at every `s ≥ t₀`. -/
lemma comp_neg {f f' : ℝ → ℝ} {t₀ : ℝ} (hf : ∀ t, t ≤ -t₀ → HasDerivAt f (f' t) t) :
    ∀ s, t₀ ≤ s → HasDerivAt (fun s => f (-s)) (-f' (-s)) s := by
  intro s hs
  have h := (hf (-s) (neg_le_neg hs)).comp s (hasDerivAt_neg s)
  simpa [Function.comp_def] using h

/-- `f (-s) → l` as `s → +∞` iff `f t → l` as `t → -∞`. -/
lemma tendsto_comp_neg_atTop_iff {α : Type*} {f : ℝ → α} {l : Filter α} :
    Tendsto (fun s => f (-s)) atTop l ↔ Tendsto f atBot l := by
  constructor
  · intro h
    have := h.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using this
  · intro h
    exact h.comp tendsto_neg_atTop_atBot

end Asymp

end DominanceInversion

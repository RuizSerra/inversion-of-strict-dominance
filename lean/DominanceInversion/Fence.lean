import Mathlib

/-!
# Comparison lemmas

Adapted from `RiskDominance/Fence.lean` of the formalisation of *Selection against risk dominance*
(commit `a74037b`, MIT licence, same author). Only the namespace and the header comments are
changed.

A trajectory is bounded by a barrier through its right Dini derivative. Here that step is
reduced to Mathlib's fencing theorems.

* `fence_min`: a barrier `B` below two functions `F` and `G` at once.
* `le_of_deriv_nonpos_above`: a function whose right derivative is `≤ 0` wherever it is at
  least `M` stays below `M`.
-/

open Set Filter Topology

namespace DominanceInversion

/-- If `f` has right derivative `f'` at `x`, `f x = c` and `r < f'`, then the quotients
`(f z - c) / (z - x)` eventually exceed `r` as `z ↓ x`. -/
lemma eventually_lt_quot_of_hasDerivWithinAt {f : ℝ → ℝ} {f' x c r : ℝ}
    (hf : HasDerivWithinAt f f' (Ici x) x) (hfx : f x = c) (hr : r < f') :
    ∀ᶠ z in 𝓝[>] x, r < (f z - c) / (z - x) := by
  have h : Tendsto (slope f x) (𝓝[>] x) (𝓝 f') := by
    have := hasDerivWithinAt_iff_tendsto_slope.mp hf
    rwa [Ici_sdiff_left] at this
  filter_upwards [h.eventually (lt_mem_nhds hr)] with z hz
  rwa [slope_def_field, hfx] at hz

/-- If `f` is right-continuous at `x` and `c < f x`, then the quotients
`(f z - c) / (z - x)` eventually exceed any `r` as `z ↓ x`. -/
lemma eventually_lt_quot_of_lt {f : ℝ → ℝ} {x c : ℝ} (r : ℝ)
    (hf : ContinuousWithinAt f (Ici x) x) (hfx : c < f x) :
    ∀ᶠ z in 𝓝[>] x, r < (f z - c) / (z - x) := by
  have hφ : ContinuousWithinAt (fun z => f z - c - r * (z - x)) (Ioi x) x :=
    ((hf.mono Ioi_subset_Ici_self).sub continuousWithinAt_const).sub
      (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
  have hpos : 0 < f x - c - r * (x - x) := by
    rw [sub_self, mul_zero, sub_zero]
    linarith
  filter_upwards [hφ.tendsto.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin]
    with z hz hzx
  have hzx' : 0 < z - x := sub_pos.mpr hzx
  rw [lt_div_iff₀ hzx']
  linarith

/-- **Two-function fence.** Let `B` start below `F` and `G`. If, whenever `F` meets `B` while
`G` is still at or above it, `B` moves strictly slower than `F`, and likewise for `G`, then `B`
stays below both. -/
theorem fence_min {F G F' G' B B' : ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hF' : ∀ x ∈ Ico a b, HasDerivWithinAt F (F' x) (Ici x) x)
    (hG' : ∀ x ∈ Ico a b, HasDerivWithinAt G (G' x) (Ici x) x)
    (hB : ContinuousOn B (Icc a b))
    (hB' : ∀ x ∈ Ico a b, HasDerivWithinAt B (B' x) (Ici x) x)
    (hFa : B a ≤ F a) (hGa : B a ≤ G a)
    (bF : ∀ x ∈ Ico a b, F x = B x → B x ≤ G x → B' x < F' x)
    (bG : ∀ x ∈ Ico a b, G x = B x → B x ≤ F x → B' x < G' x) :
    ∀ x ∈ Icc a b, B x ≤ F x ∧ B x ≤ G x := by
  classical
  -- `D x` is the right derivative of `min F G` at `x`.
  let D : ℝ → ℝ := fun x =>
    if F x < G x then F' x else if G x < F x then G' x else min (F' x) (G' x)
  have hDF : ∀ x, F x ≤ G x → D x ≤ F' x := by
    intro x hx
    simp only [D]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd hx (not_le.mpr h2)
    · exact min_le_left _ _
  have hDG : ∀ x, G x ≤ F x → D x ≤ G' x := by
    intro x hx
    simp only [D]
    split_ifs with h1 h2
    · exact absurd hx (not_le.mpr h1)
    · exact le_rfl
    · exact min_le_right _ _
  -- The right lower Dini derivative of `min F G` is at least `D`.
  have hlim : ∀ x ∈ Ico a b, ∀ r, -D x < r →
      ∃ᶠ z in 𝓝[>] x, slope (fun t => -min (F t) (G t)) x z < r := by
    intro x hx r hr
    have hs : -r < D x := by linarith
    have hFev : ∀ᶠ z in 𝓝[>] x, -r < (F z - min (F x) (G x)) / (z - x) := by
      rcases eq_or_lt_of_le (min_le_left (F x) (G x)) with h | h
      · exact eventually_lt_quot_of_hasDerivWithinAt (hF' x hx) h.symm
          (hs.trans_le (hDF x (min_eq_left_iff.mp h)))
      · exact eventually_lt_quot_of_lt _ (hF' x hx).continuousWithinAt h
    have hGev : ∀ᶠ z in 𝓝[>] x, -r < (G z - min (F x) (G x)) / (z - x) := by
      rcases eq_or_lt_of_le (min_le_right (F x) (G x)) with h | h
      · exact eventually_lt_quot_of_hasDerivWithinAt (hG' x hx) h.symm
          (hs.trans_le (hDG x (min_eq_right_iff.mp h)))
      · exact eventually_lt_quot_of_lt _ (hG' x hx).continuousWithinAt h
    have hev := (hFev.and hGev).and (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] x, z ∈ Ioi x)
    refine hev.frequently.mono ?_
    rintro z ⟨⟨h1, h2⟩, hz⟩
    have hzx : 0 < z - x := sub_pos.mpr hz
    have hmin : (min (F z) (G z) - min (F x) (G x)) / (z - x)
        = min ((F z - min (F x) (G x)) / (z - x)) ((G z - min (F x) (G x)) / (z - x)) := by
      rw [min_div_div_right hzx.le, min_sub_sub_right]
    have hlt : -r < (min (F z) (G z) - min (F x) (G x)) / (z - x) := by
      rw [hmin]
      exact lt_min h1 h2
    have e : slope (fun t => -min (F t) (G t)) x z
        = -((min (F z) (G z) - min (F x) (G x)) / (z - x)) := by
      rw [slope_def_field]
      ring
    rw [e]
    linarith
  have hbound : ∀ x ∈ Ico a b, -min (F x) (G x) = -B x → -D x < -B' x := by
    intro x hx hEq
    rw [neg_inj] at hEq
    rw [neg_lt_neg_iff]
    simp only [D]
    split_ifs with h1 h2
    · exact bF x hx (by rw [← hEq, min_eq_left h1.le])
        (by rw [← hEq]; exact min_le_right _ _)
    · exact bG x hx (by rw [← hEq, min_eq_right h2.le])
        (by rw [← hEq]; exact min_le_left _ _)
    · have hFG : F x = G x := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      exact lt_min
        (bF x hx (by rw [← hEq, hFG, min_self]) (by rw [← hEq]; exact min_le_right _ _))
        (bG x hx (by rw [← hEq, hFG, min_self]) (by rw [← hEq]; exact min_le_left _ _))
  have key := image_le_of_liminf_slope_right_lt_deriv_boundary'
    (f := fun t => -min (F t) (G t)) (f' := fun x => -D x) (a := a) (b := b)
    (B := fun t => -B t) (B' := fun x => -B' x)
    (hF.inf hG).neg hlim (by simp only [neg_le_neg_iff]; exact le_min hFa hGa) hB.neg
    (fun x hx => (hB' x hx).neg) hbound
  intro x hx
  have h := key hx
  simp only [neg_le_neg_iff] at h
  exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩

/-- A function whose right derivative is `≤ 0` wherever it is at least `M`, and which starts at
or below `M`, stays at or below `M`. -/
theorem le_of_deriv_nonpos_above {f f' : ℝ → ℝ} {t₀ M : ℝ}
    (hf : ∀ t ∈ Ici t₀, HasDerivWithinAt f (f' t) (Ici t₀) t)
    (h0 : f t₀ ≤ M) (hd : ∀ t ∈ Ici t₀, M ≤ f t → f' t ≤ 0) :
    ∀ t ∈ Ici t₀, f t ≤ M := by
  intro T hT
  have hT' : t₀ ≤ T := hT
  have hcont : ContinuousOn f (Icc t₀ T) := fun t ht =>
    (hf t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have key : ∀ ε > 0, f T ≤ M + ε * (1 + (T - t₀)) := by
    intro ε hε
    have hBd : ∀ x, HasDerivAt (fun t => M + ε * (1 + (t - t₀))) ε x := by
      intro x
      have := ((((hasDerivAt_id x).sub_const t₀).const_add 1).const_mul ε).const_add M
      simpa using this
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f')
      (B := fun t => M + ε * (1 + (t - t₀))) (B' := fun _ => ε) hcont
      (fun x hx => (hf x hx.1).mono (Ici_subset_Ici.mpr hx.1)) ?_
      (fun x _ => (hBd x).continuousAt.continuousWithinAt)
      (fun x _ => (hBd x).hasDerivWithinAt) ?_ ⟨hT', le_rfl⟩
    · simp only [sub_self, add_zero, mul_one]
      linarith
    · intro x hx hfx
      have hpos : 0 < ε * (1 + (x - t₀)) := mul_pos hε (by linarith [hx.1])
      have hM : M ≤ f x := by rw [hfx]; linarith
      exact (hd x hx.1 hM).trans_lt hε
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hpos : 0 < 1 + (T - t₀) := by linarith
  have := key (η / (1 + (T - t₀))) (div_pos hη hpos)
  rwa [div_mul_cancel₀ η hpos.ne'] at this

end DominanceInversion

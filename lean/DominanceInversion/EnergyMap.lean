import DominanceInversion.Asymptotics

/-!
# The energy-matching map in one coordinate (abstract form)

The analytic core of Appendix A, Part II, Step 5 ("Explicit Vertex-Fixing Equivalence"), for one
coordinate and for an abstract pair of velocities. Everything here is stated for functions
`b : ℝ → ℝ` that are continuous, strictly increasing, vanish at a point `c` and are
differentiable at `c` with derivative `d > 0` (the structure `EnergyMap.Regular`). The file
`Energy.lean` checks these hypotheses for the scalar velocities `v̇_Log`, `v̇_Lin` of
Section 3.2.

Contents.

* `energy b c v = ∫_c^v b`: the energy measured from the rest point, the paper's
  `g_A(w) - g_A(w*)` (Step 4) and `q = |g_A(w) - g_A(w*)|` (Step 5). It vanishes only at `c`,
  is strictly decreasing on `(-∞, c]`, strictly increasing on `[c, ∞)`, and diverges at `±∞`
  (`energy_pos`, `energy_strictAntiOn`, `energy_strictMonoOn`, `tendsto_energy_atTop`,
  `tendsto_energy_atBot`).
* `sroot b c v = sign(v - c) √(energy b c v)`: the signed square root of the energy. It is an
  order isomorphism of `ℝ` (`srootIso`), differentiable at every point with continuous positive
  derivative `srootDeriv` (`hasDerivAt_sroot`, `continuous_srootDeriv`, `srootDeriv_pos`). At
  the rest point the derivative is `√(d/2)` (`hasDerivAt_sroot_self`): this is the one delicate
  estimate, `energy b c v / (v - c)² → d/2` (`tendsto_energy_div_sq`, by l'Hôpital's rule).
* `matchMap h₁ h₂ = sroot₂⁻¹ ∘ sroot₁`: the energy-matching map `w ↦ w̃(w)` of Step 5, the
  unique map with `energy₂ (w̃) = energy₁ (w)` on matching sides of the rest points
  (`energy_matchMap`, `le_matchMap_iff`, `eq_matchMap`).
* `ratio h₁ h₂`: its derivative (`hasDerivAt_matchMap`), continuous (`continuous_ratio`),
  positive, equal to the paper's speed ratio `|b₁(v)| / |b₂(w̃(v))|` off the rest point
  (`ratio_eq_abs_div`), with value `√(d₁/d₂)` at the rest point (`ratio_self`) and the limit
  printed in Step 5 (`tendsto_ratio`), bounded below by a positive constant when `b₂` is bounded
  (`exists_ratio_lower`), and with `b₁ = ratio · (b₂ ∘ matchMap)` (`velocity_match`).
* `exists_match`: the four properties used by the sufficiency direction of
  Theorem 3.1.
* `energy_eq_iff`: a positive energy level is attained at exactly two points, one on each side
  of the rest point (the saddle case of Step 4).
* `tendsto_abs_div_sqrt_energy`: `|b(v)| / √(energy b c v) → √(2d)` as `v → c` ("numerator and
  denominator both vanish like the square root of the common energy", Step 5).
-/

open Set Filter Topology

namespace DominanceInversion

namespace EnergyMap

/-- The hypotheses on one velocity: continuous, strictly increasing, zero at `c`, and
differentiable at `c` with positive derivative `d`. -/
structure Regular (b : ℝ → ℝ) (c d : ℝ) : Prop where
  continuous : Continuous b
  strictMono : StrictMono b
  zero : b c = 0
  hasDerivAt : HasDerivAt b d c
  pos : 0 < d

/-- The energy measured from the rest point: `∫_c^v b`. -/
noncomputable def energy (b : ℝ → ℝ) (c v : ℝ) : ℝ := ∫ x in c..v, b x

/-- The signed square root of the energy: `sign(v - c) √(energy b c v)`. -/
noncomputable def sroot (b : ℝ → ℝ) (c v : ℝ) : ℝ :=
  if c ≤ v then Real.sqrt (energy b c v) else -Real.sqrt (energy b c v)

/-- The derivative of `sroot`: `√(d/2)` at the rest point, `b v / (2 sroot v)` elsewhere. -/
noncomputable def srootDeriv (b : ℝ → ℝ) (c d v : ℝ) : ℝ :=
  if v = c then Real.sqrt (d / 2) else b v / (2 * sroot b c v)

section One

variable {b : ℝ → ℝ} {c d : ℝ}

lemma hasDerivAt_energy (hb : Continuous b) (v : ℝ) : HasDerivAt (energy b c) (b v) v :=
  (hb.integral_hasStrictDerivAt c v).hasDerivAt

lemma continuous_energy (hb : Continuous b) : Continuous (energy b c) :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_energy hb v).continuousAt

lemma energy_self : energy b c c = 0 := intervalIntegral.integral_same

lemma Regular.neg_of_lt (h : Regular b c d) {x : ℝ} (hx : x < c) : b x < 0 :=
  h.zero ▸ h.strictMono hx

lemma Regular.pos_of_gt (h : Regular b c d) {x : ℝ} (hx : c < x) : 0 < b x :=
  h.zero ▸ h.strictMono hx

lemma Regular.ne_zero (h : Regular b c d) {x : ℝ} (hx : x ≠ c) : b x ≠ 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact (h.neg_of_lt hlt).ne
  · exact (h.pos_of_gt hgt).ne'

/-- Every antiderivative of `b` differs from `energy b c` by its value at `c`. -/
lemma energy_eq_sub (h : Regular b c d) {G : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (b x) x) (v : ℝ) :
    energy b c v = G v - G c := by
  have hd : ∀ x, HasDerivAt (fun y => G y - energy b c y) (b x - b x) x :=
    fun x => (hG x).sub (hasDerivAt_energy h.continuous x)
  have hconst := is_const_of_deriv_eq_zero
    (fun x => (hd x).differentiableAt) (fun x => by rw [(hd x).deriv, sub_self]) v c
  simp only [energy_self, sub_zero] at hconst
  linarith

lemma energy_strictMonoOn (h : Regular b c d) : StrictMonoOn (energy b c) (Ici c) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici c)
  · exact fun x _ => (hasDerivAt_energy h.continuous x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_energy h.continuous x).deriv]
    exact h.pos_of_gt hx

lemma energy_strictAntiOn (h : Regular b c d) : StrictAntiOn (energy b c) (Iic c) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic c)
  · exact fun x _ => (hasDerivAt_energy h.continuous x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Iic] at hx
    rw [(hasDerivAt_energy h.continuous x).deriv]
    exact h.neg_of_lt hx

/-- The energy vanishes only at the rest point. -/
lemma energy_pos (h : Regular b c d) {v : ℝ} (hv : v ≠ c) : 0 < energy b c v := by
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · have := energy_strictAntiOn h (mem_Iic.mpr hlt.le) (mem_Iic.mpr le_rfl) hlt
    rwa [energy_self] at this
  · have := energy_strictMonoOn h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt
    rwa [energy_self] at this

lemma energy_nonneg (h : Regular b c d) (v : ℝ) : 0 ≤ energy b c v := by
  by_cases hv : v = c
  · rw [hv, energy_self]
  · exact (energy_pos h hv).le

/-- Every antiderivative of a regular velocity diverges to `+∞` as `v → +∞`. -/
lemma tendsto_atTop_of_hasDerivAt (h : Regular b c d) {G : ℝ → ℝ}
    (hG : ∀ x, HasDerivAt G (b x) x) : Tendsto G atTop atTop :=
  Asymp.tendsto_atTop_of_deriv_ge (f' := b) (t₁ := c + 1) (h.pos_of_gt (by linarith))
    (fun t _ => hG t) (fun t ht => h.strictMono.monotone ht)

/-- Every antiderivative of a regular velocity diverges to `+∞` as `v → -∞`. -/
lemma tendsto_atBot_of_hasDerivAt (h : Regular b c d) {G : ℝ → ℝ}
    (hG : ∀ x, HasDerivAt G (b x) x) : Tendsto G atBot atTop := by
  have hneg : b (c - 1) < 0 := h.neg_of_lt (by linarith)
  have h1 := Asymp.tendsto_atTop_of_deriv_ge (f := fun s => G (-s)) (f' := fun s => -b (-s))
    (t₁ := 1 - c) (c := -b (c - 1)) (by linarith)
    (Asymp.comp_neg (f := G) (f' := b) (t₀ := 1 - c) (fun t _ => hG t))
    (fun s hs => by
      have : -s ≤ c - 1 := by linarith
      have := h.strictMono.monotone this
      linarith)
  exact Asymp.tendsto_comp_neg_atTop_iff.mp h1

lemma tendsto_energy_atTop (h : Regular b c d) : Tendsto (energy b c) atTop atTop :=
  tendsto_atTop_of_hasDerivAt h (hasDerivAt_energy h.continuous)

lemma tendsto_energy_atBot (h : Regular b c d) : Tendsto (energy b c) atBot atTop :=
  tendsto_atBot_of_hasDerivAt h (hasDerivAt_energy h.continuous)

lemma sroot_of_le {v : ℝ} (hv : c ≤ v) : sroot b c v = Real.sqrt (energy b c v) :=
  ite_eq_left hv

lemma sroot_of_lt {v : ℝ} (hv : v < c) : sroot b c v = -Real.sqrt (energy b c v) :=
  ite_eq_right (not_le.mpr hv)

lemma sroot_self : sroot b c c = 0 := by
  rw [sroot_of_le le_rfl, energy_self, Real.sqrt_zero]

lemma sroot_sq (h : Regular b c d) (v : ℝ) : sroot b c v ^ 2 = energy b c v := by
  unfold sroot
  split_ifs
  · exact Real.sq_sqrt (energy_nonneg h v)
  · rw [neg_sq]; exact Real.sq_sqrt (energy_nonneg h v)

lemma sroot_pos (h : Regular b c d) {v : ℝ} (hv : c < v) : 0 < sroot b c v := by
  rw [sroot_of_le hv.le]; exact Real.sqrt_pos.mpr (energy_pos h hv.ne')

lemma sroot_neg (h : Regular b c d) {v : ℝ} (hv : v < c) : sroot b c v < 0 := by
  rw [sroot_of_lt hv, neg_lt_zero]; exact Real.sqrt_pos.mpr (energy_pos h hv.ne)

lemma sroot_ne_zero (h : Regular b c d) {v : ℝ} (hv : v ≠ c) : sroot b c v ≠ 0 := by
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact (sroot_neg h hlt).ne
  · exact (sroot_pos h hgt).ne'

/-- The key estimate at the rest point: `energy b c v / (v - c)² → d / 2`. -/
lemma tendsto_energy_div_sq (h : Regular b c d) :
    Tendsto (fun v => energy b c v / (v - c) ^ 2) (𝓝[≠] c) (𝓝 (d / 2)) := by
  have hcont : ∀ v, HasDerivAt (fun x : ℝ => (x - c) ^ 2) (2 * (v - c)) v := by
    intro v
    have := (hasDerivAt_pow 2 (v - c)).comp v ((hasDerivAt_id v).sub_const c)
    simpa [Function.comp_def] using this
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := b) (g' := fun v => 2 * (v - c))
  · exact Eventually.of_forall fun v => hasDerivAt_energy h.continuous v
  · exact Eventually.of_forall hcont
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have : x - c ≠ 0 := sub_ne_zero.mpr hx
    positivity
  · have := (hasDerivAt_energy (c := c) h.continuous c).continuousAt.tendsto
    rw [energy_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have := (hcont c).continuousAt.tendsto
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have hs := (hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).div_const 2
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x - c ≠ 0 := sub_ne_zero.mpr hx
    rw [slope_def_field, h.zero, sub_zero]
    field_simp

/-- The slope of `sroot` at the rest point tends to `√(d/2)`. -/
lemma tendsto_sroot_slope (h : Regular b c d) :
    Tendsto (slope (sroot b c) c) (𝓝[≠] c) (𝓝 (Real.sqrt (d / 2))) := by
  refine (tendsto_energy_div_sq h).sqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv' : v ≠ c := hv
  rw [slope_def_field, sroot_self, sub_zero, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne hv' with hlt | hgt
  · rw [sroot_of_lt hlt, abs_of_neg (sub_neg.mpr hlt), div_neg, neg_div]
  · rw [sroot_of_le hgt.le, abs_of_pos (sub_pos.mpr hgt)]

/-- **The derivative of the signed root at the rest point**: `√(d/2)`. -/
lemma hasDerivAt_sroot_self (h : Regular b c d) :
    HasDerivAt (sroot b c) (Real.sqrt (d / 2)) c :=
  hasDerivAt_iff_tendsto_slope.mpr (tendsto_sroot_slope h)

lemma hasDerivAt_sroot_of_ne (h : Regular b c d) {v : ℝ} (hv : v ≠ c) :
    HasDerivAt (sroot b c) (b v / (2 * sroot b c v)) v := by
  have hE := (hasDerivAt_energy (c := c) h.continuous v).sqrt (energy_pos h hv).ne'
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · have heq : sroot b c =ᶠ[𝓝 v] fun y => -Real.sqrt (energy b c y) := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact sroot_of_lt hy
    have := hE.neg.congr_of_eventuallyEq heq
    rw [sroot_of_lt hlt, mul_neg, div_neg]
    exact this
  · have heq : sroot b c =ᶠ[𝓝 v] fun y => Real.sqrt (energy b c y) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact sroot_of_le (le_of_lt hy)
    have := hE.congr_of_eventuallyEq heq
    rw [sroot_of_le hgt.le]
    exact this

/-- The signed root is differentiable everywhere, with derivative `srootDeriv`. -/
lemma hasDerivAt_sroot (h : Regular b c d) (v : ℝ) :
    HasDerivAt (sroot b c) (srootDeriv b c d v) v := by
  unfold srootDeriv
  split_ifs with hv
  · subst hv; exact hasDerivAt_sroot_self h
  · exact hasDerivAt_sroot_of_ne h hv

lemma srootDeriv_self : srootDeriv b c d c = Real.sqrt (d / 2) := ite_eq_left rfl

lemma srootDeriv_of_ne {v : ℝ} (hv : v ≠ c) : srootDeriv b c d v = b v / (2 * sroot b c v) :=
  ite_eq_right hv

lemma srootDeriv_pos (h : Regular b c d) (v : ℝ) : 0 < srootDeriv b c d v := by
  by_cases hv : v = c
  · rw [hv, srootDeriv_self]; exact Real.sqrt_pos.mpr (by linarith [h.pos])
  · rw [srootDeriv_of_ne hv]
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact div_pos_of_neg_of_neg (h.neg_of_lt hlt) (by linarith [sroot_neg h hlt])
    · exact div_pos (h.pos_of_gt hgt) (by linarith [sroot_pos h hgt])

lemma continuous_sroot (h : Regular b c d) : Continuous (sroot b c) :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_sroot h v).continuousAt

lemma sroot_strictMono (h : Regular b c d) : StrictMono (sroot b c) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_sroot h) (srootDeriv_pos h)

lemma continuousAt_srootDeriv_of_ne (h : Regular b c d) {v : ℝ} (hv : v ≠ c) :
    ContinuousAt (srootDeriv b c d) v := by
  have heq : (fun y => b y / (2 * sroot b c y)) =ᶠ[𝓝 v] srootDeriv b c d := by
    filter_upwards [eventually_ne_nhds hv] with y hy
    exact (srootDeriv_of_ne hy).symm
  have h2 : 2 * sroot b c v ≠ 0 := mul_ne_zero two_ne_zero (sroot_ne_zero h hv)
  exact (h.continuous.continuousAt.div
    (continuousAt_const.mul (continuous_sroot h).continuousAt) h2).congr heq

lemma continuousAt_srootDeriv_self (h : Regular b c d) : ContinuousAt (srootDeriv b c d) c := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, srootDeriv_self]
  have hd := h.pos
  have hsp : 0 < Real.sqrt (d / 2) := Real.sqrt_pos.mpr (by linarith)
  have h1 : Tendsto (slope b c) (𝓝[≠] c) (𝓝 d) := hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt
  have h3 := h1.div ((tendsto_sroot_slope h).const_mul 2) (by positivity)
  have hval : d / (2 * Real.sqrt (d / 2)) = Real.sqrt (d / 2) := by
    have hs := Real.sq_sqrt (show 0 ≤ d / 2 by linarith)
    rw [div_eq_iff (by positivity)]
    nlinarith
  rw [hval] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv' : v ≠ c := hv
  have hvc : v - c ≠ 0 := sub_ne_zero.mpr hv'
  have hs := sroot_ne_zero h hv'
  simp only [Pi.div_apply]
  rw [srootDeriv_of_ne hv', slope_def_field, slope_def_field, h.zero, sroot_self, sub_zero,
    sub_zero]
  field_simp

lemma continuous_srootDeriv (h : Regular b c d) : Continuous (srootDeriv b c d) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  by_cases hv : v = c
  · subst hv; exact continuousAt_srootDeriv_self h
  · exact continuousAt_srootDeriv_of_ne h hv

/-- `b = 2 · sroot · sroot'` everywhere (both sides vanish at the rest point). -/
lemma velocity_eq (h : Regular b c d) (v : ℝ) :
    b v = 2 * sroot b c v * srootDeriv b c d v := by
  by_cases hv : v = c
  · rw [hv, h.zero, sroot_self]; ring
  · rw [srootDeriv_of_ne hv]
    have := sroot_ne_zero h hv
    field_simp

lemma tendsto_sroot_atTop (h : Regular b c d) : Tendsto (sroot b c) atTop atTop := by
  refine (Real.tendsto_sqrt_atTop.comp (tendsto_energy_atTop h)).congr' ?_
  filter_upwards [eventually_ge_atTop c] with v hv
  simp [sroot_of_le hv]

lemma tendsto_sroot_atBot (h : Regular b c d) : Tendsto (sroot b c) atBot atBot := by
  refine (tendsto_neg_atTop_atBot.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_energy_atBot h))).congr' ?_
  filter_upwards [eventually_lt_atBot c] with v hv
  simp [sroot_of_lt hv]

/-- Step 5: "as `w → w*` numerator and denominator both vanish like the square root of the
common energy `q`": `|b(v)| / √(energy b c v) → √(2 d)` as `v → c`. -/
theorem tendsto_abs_div_sqrt_energy (h : Regular b c d) :
    Tendsto (fun v => |b v| / Real.sqrt (energy b c v)) (𝓝[≠] c)
      (𝓝 (Real.sqrt (2 * d))) := by
  have hd := h.pos
  have hlim : Tendsto (fun v => 2 * srootDeriv b c d v) (𝓝[≠] c)
      (𝓝 (2 * Real.sqrt (d / 2))) := by
    have : Tendsto (srootDeriv b c d) (𝓝[≠] c) (𝓝 (srootDeriv b c d c)) :=
      (continuousAt_srootDeriv_self h).tendsto.mono_left nhdsWithin_le_nhds
    rw [srootDeriv_self] at this
    exact this.const_mul 2
  have hval : 2 * Real.sqrt (d / 2) = Real.sqrt (2 * d) := by
    rw [show 2 * d = 2 ^ 2 * (d / 2) by ring, Real.sqrt_mul' _ (by linarith),
      Real.sqrt_sq (by norm_num)]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv' : v ≠ c := hv
  have hE : Real.sqrt (energy b c v) = |sroot b c v| := by
    rw [← sroot_sq h v, Real.sqrt_sq_eq_abs]
  have hpos : 0 < |sroot b c v| := abs_pos.mpr (sroot_ne_zero h hv')
  rw [hE, velocity_eq h v, abs_mul, abs_mul, abs_of_pos (srootDeriv_pos h v),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  field_simp

/-- The signed root of the energy as an order isomorphism of `ℝ`. -/
noncomputable def srootIso (h : Regular b c d) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (sroot b c) (sroot_strictMono h)
    ((continuous_sroot h).surjective (tendsto_sroot_atTop h) (tendsto_sroot_atBot h))

@[simp] lemma coe_srootIso (h : Regular b c d) : ⇑(srootIso h) = sroot b c := rfl

/-- **Saddle case of Step 4.** A positive energy level is attained at exactly two points, one
on each side of the rest point. -/
theorem energy_eq_iff (h : Regular b c d) {e : ℝ} (he : 0 < e) :
    ∃ w₁ w₂, w₁ < c ∧ c < w₂ ∧ ∀ w, energy b c w = e ↔ (w = w₁ ∨ w = w₂) := by
  set S := srootIso h
  have hS0 : S c = 0 := sroot_self
  have hse : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
  refine ⟨S.symm (-Real.sqrt e), S.symm (Real.sqrt e), ?_, ?_, fun w => ?_⟩
  · rw [← S.lt_iff_lt, S.apply_symm_apply, hS0]; linarith
  · rw [← S.lt_iff_lt, S.apply_symm_apply, hS0]; exact hse
  · rw [← sroot_sq h w]
    constructor
    · intro hw
      have : sroot b c w = Real.sqrt e ∨ sroot b c w = -Real.sqrt e := by
        have hsq : Real.sqrt e ^ 2 = e := Real.sq_sqrt he.le
        have : (sroot b c w - Real.sqrt e) * (sroot b c w + Real.sqrt e) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h1 | h1
        · left; linarith
        · right; linarith
      rcases this with h1 | h1
      · right; rw [← h1]; exact (S.symm_apply_apply w).symm
      · left; rw [← h1]; exact (S.symm_apply_apply w).symm
    · rintro (h1 | h1)
      · have : sroot b c w = -Real.sqrt e := by rw [h1]; exact S.apply_symm_apply _
        rw [this, neg_sq]; exact Real.sq_sqrt he.le
      · have : sroot b c w = Real.sqrt e := by rw [h1]; exact S.apply_symm_apply _
        rw [this]; exact Real.sq_sqrt he.le

end One

section Match

variable {b₁ b₂ : ℝ → ℝ} {c₁ c₂ d₁ d₂ : ℝ}

/-- The energy-matching map `w ↦ w̃(w)` of Step 5: `sroot₂⁻¹ ∘ sroot₁`. -/
noncomputable def matchMap (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂) : ℝ ≃o ℝ :=
  (srootIso h₁).trans (srootIso h₂).symm

/-- The derivative of the energy-matching map (the paper's speed ratio `R_A`). -/
noncomputable def ratio (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂) (v : ℝ) : ℝ :=
  srootDeriv b₁ c₁ d₁ v / srootDeriv b₂ c₂ d₂ (matchMap h₁ h₂ v)

lemma sroot_matchMap (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂)
    (v : ℝ) : sroot b₂ c₂ (matchMap h₁ h₂ v) = sroot b₁ c₁ v :=
  (srootIso h₂).apply_symm_apply (srootIso h₁ v)

/-- The map sends the rest point to the rest point. -/
lemma matchMap_self (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂) : matchMap h₁ h₂ c₁ = c₂ := by
  apply (sroot_strictMono h₂).injective
  rw [sroot_matchMap, sroot_self, sroot_self]

/-- Level sets to level sets: `energy₂ (w̃(v)) = energy₁ (v)`. -/
lemma energy_matchMap (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂)
    (v : ℝ) : energy b₂ c₂ (matchMap h₁ h₂ v) = energy b₁ c₁ v := by
  rw [← sroot_sq h₂, sroot_matchMap, sroot_sq h₁]

/-- The map matches the sides of the rest points. -/
lemma le_matchMap_iff (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂)
    (v : ℝ) : c₂ ≤ matchMap h₁ h₂ v ↔ c₁ ≤ v := by
  rw [← (sroot_strictMono h₂).le_iff_le, sroot_matchMap, sroot_self,
    ← sroot_self (b := b₁) (c := c₁), (sroot_strictMono h₁).le_iff_le]

/-- Uniqueness: `w̃(v)` is the only point on the matching side with the same energy. -/
lemma eq_matchMap (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂)
    {u v : ℝ} (hE : energy b₂ c₂ u = energy b₁ c₁ v) (hs : c₂ ≤ u ↔ c₁ ≤ v) :
    u = matchMap h₁ h₂ v := by
  apply (sroot_strictMono h₂).injective
  rw [sroot_matchMap]
  by_cases hv : c₁ ≤ v
  · rw [sroot_of_le (hs.mpr hv), sroot_of_le hv, hE]
  · rw [sroot_of_lt (not_le.mp (mt hs.mp hv)), sroot_of_lt (not_le.mp hv), hE]

lemma ratio_pos (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂) (v : ℝ) : 0 < ratio h₁ h₂ v :=
  div_pos (srootDeriv_pos h₁ v) (srootDeriv_pos h₂ _)

lemma continuous_ratio (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂) : Continuous (ratio h₁ h₂) :=
  (continuous_srootDeriv h₁).div ((continuous_srootDeriv h₂).comp (matchMap h₁ h₂).continuous)
    fun _ => (srootDeriv_pos h₂ _).ne'

/-- **The energy-matching map is differentiable everywhere, the rest point included**, with
derivative `ratio`. -/
lemma hasDerivAt_matchMap (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂)
    (v : ℝ) : HasDerivAt (matchMap h₁ h₂) (ratio h₁ h₂ v) v := by
  have hinv : HasDerivAt (srootIso h₂).symm
      (srootDeriv b₂ c₂ d₂ ((srootIso h₂).symm (sroot b₁ c₁ v)))⁻¹ (sroot b₁ c₁ v) :=
    HasDerivAt.of_local_left_inverse (srootIso h₂).symm.continuous.continuousAt
      (by rw [coe_srootIso]; exact hasDerivAt_sroot h₂ _) (srootDeriv_pos h₂ _).ne'
      (Eventually.of_forall fun y => (srootIso h₂).apply_symm_apply y)
  have := hinv.comp v (hasDerivAt_sroot h₁ v)
  rw [ratio, div_eq_inv_mul]
  exact this

/-- The velocity identity `b₁(v) = ratio(v) · b₂(w̃(v))`. -/
lemma velocity_match (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂)
    (v : ℝ) : b₁ v = ratio h₁ h₂ v * b₂ (matchMap h₁ h₂ v) := by
  rw [velocity_eq h₁ v, velocity_eq h₂ (matchMap h₁ h₂ v), sroot_matchMap, ratio]
  have := (srootDeriv_pos h₂ (matchMap h₁ h₂ v)).ne'
  field_simp

/-- The value at the rest point: `√(d₁ / d₂)`. -/
lemma ratio_self (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂) :
    ratio h₁ h₂ c₁ = Real.sqrt (d₁ / d₂) := by
  rw [ratio, matchMap_self, srootDeriv_self, srootDeriv_self,
    ← Real.sqrt_div' _ (by linarith [h₂.pos] : (0:ℝ) ≤ d₂ / 2)]
  congr 1
  have := h₂.pos.ne'
  field_simp

lemma matchMap_ne (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂)
    {v : ℝ} (hv : v ≠ c₁) : matchMap h₁ h₂ v ≠ c₂ := by
  intro he
  apply hv
  apply (matchMap h₁ h₂).injective
  rw [he, matchMap_self]

/-- Off the rest point the derivative is the quotient of the two velocities. -/
lemma ratio_eq_div (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂)
    {v : ℝ} (hv : v ≠ c₁) : ratio h₁ h₂ v = b₁ v / b₂ (matchMap h₁ h₂ v) := by
  have hb : b₂ (matchMap h₁ h₂ v) ≠ 0 := h₂.ne_zero (matchMap_ne h₁ h₂ hv)
  rw [eq_div_iff hb, ← velocity_match]

/-- The paper's speed ratio `R(v) = |b₁(v)| / |b₂(w̃(v))|`. -/
lemma ratio_eq_abs_div (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂) {v : ℝ} (hv : v ≠ c₁) :
    ratio h₁ h₂ v = |b₁ v| / |b₂ (matchMap h₁ h₂ v)| := by
  rw [← abs_div, ← ratio_eq_div h₁ h₂ hv, abs_of_pos (ratio_pos h₁ h₂ v)]

/-- The limit of Step 5: `|b₁(v)| / |b₂(w̃(v))| → √(d₁ / d₂)` as `v → c₁`. -/
theorem tendsto_ratio (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂) :
    Tendsto (fun v => |b₁ v| / |b₂ (matchMap h₁ h₂ v)|) (𝓝[≠] c₁)
      (𝓝 (Real.sqrt (d₁ / d₂))) := by
  rw [← ratio_self h₁ h₂]
  refine ((continuous_ratio h₁ h₂).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact ratio_eq_abs_div h₁ h₂ hv

/-- If `b₂` is bounded, the derivative of the energy-matching map is bounded below by a
positive constant. -/
theorem exists_ratio_lower (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂)
    {M : ℝ} (hM : ∀ u, |b₂ u| ≤ M) :
    ∃ m > 0, ∀ v, m ≤ ratio h₁ h₂ v := by
  have hm1 : 0 < b₁ (c₁ + 1) := h₁.pos_of_gt (by linarith)
  have hm2 : b₁ (c₁ - 1) < 0 := h₁.neg_of_lt (by linarith)
  have hMpos : 0 < M :=
    lt_of_lt_of_le (abs_pos.mpr (h₂.pos_of_gt (lt_add_one c₂)).ne') (hM _)
  obtain ⟨v₀, -, hv₀⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : c₁ - 1 ≤ c₁ + 1)) (continuous_ratio h₁ h₂).continuousOn
  set m := min (b₁ (c₁ + 1)) (-b₁ (c₁ - 1))
  have hm : 0 < m := lt_min hm1 (by linarith)
  refine ⟨min (ratio h₁ h₂ v₀) (m / M), lt_min (ratio_pos h₁ h₂ v₀) (div_pos hm hMpos),
    fun v => ?_⟩
  by_cases hv : v ∈ Icc (c₁ - 1) (c₁ + 1)
  · exact (min_le_left _ _).trans (hv₀ hv)
  · refine (min_le_right _ _).trans ?_
    have hb1 : m ≤ |b₁ v| := by
      rcases not_and_or.mp hv with hlt | hgt
      · have hlt : v < c₁ - 1 := not_le.mp hlt
        have := h₁.strictMono hlt
        rw [abs_of_neg (by linarith)]
        exact (min_le_right _ _).trans (by linarith)
      · have hgt : c₁ + 1 < v := not_le.mp hgt
        have := h₁.strictMono hgt
        rw [abs_of_pos (by linarith)]
        exact (min_le_left _ _).trans this.le
    have hvne : v ≠ c₁ := by
      rintro rfl
      exact hv ⟨by linarith, by linarith⟩
    have hb2pos : 0 < |b₂ (matchMap h₁ h₂ v)| :=
      abs_pos.mpr (h₂.ne_zero (matchMap_ne h₁ h₂ hvne))
    rw [ratio_eq_abs_div h₁ h₂ hvne]
    calc m / M ≤ |b₁ v| / M := div_le_div_of_nonneg_right hb1 hMpos.le
      _ ≤ |b₁ v| / |b₂ (matchMap h₁ h₂ v)| :=
        div_le_div_of_nonneg_left (abs_nonneg _) hb2pos (hM _)

/-- The energy-matching map with the four properties used by the sufficiency direction of
Theorem 3.1: `r` continuous, bounded below by a positive constant, `α' = r` everywhere, and
`b₁ = r · (b₂ ∘ α)`. -/
theorem exists_match (h₁ : Regular b₁ c₁ d₁) (h₂ : Regular b₂ c₂ d₂) {M : ℝ}
    (hM : ∀ u, |b₂ u| ≤ M) :
    ∃ (α : ℝ ≃o ℝ) (r : ℝ → ℝ), Continuous r ∧ (∃ c > 0, ∀ v, c ≤ r v) ∧
      (∀ v, HasDerivAt α (r v) v) ∧ ∀ v, b₁ v = r v * b₂ (α v) :=
  ⟨matchMap h₁ h₂, ratio h₁ h₂, continuous_ratio h₁ h₂, exists_ratio_lower h₁ h₂ hM,
    hasDerivAt_matchMap h₁ h₂, velocity_match h₁ h₂⟩

end Match

end EnergyMap

end DominanceInversion

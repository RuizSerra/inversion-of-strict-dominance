import DominanceInversion.Defs

/-!
# Softplus and the two scalar velocities

Adapted from `RiskDominance/Softplus.lean` and `RiskDominance/Drive.lean` of the formalisation of
*Selection against risk dominance* (commit `a74037b`, MIT licence, same author), restated in the
notation of this paper: `y₁ = σ(w)`, `y₂ = 1 - σ(w)`.

* `splus z = ln (1 + e^z)`; `log_sigmoid`, `log_one_sub_sigmoid`: `ln y₁ = -splus (-w)`,
  `ln y₂ = -splus w`.
* `vLog_eq_splus`: `v̇_Log = Δ₀ splus(-w) + Δ₁ splus(w)` (the velocity before Theorem 3.1).
* `hasDerivAt_splus`, `hasDerivAt_vLog`, `hasDerivAt_vLin`: derivatives in the log-odds `w`.
  `hasDerivAt_vLog` is the identity `g_A''(w) = Δ₁ y₁ - Δ₀ y₂` of Section 3.4.
* `two_log_two_le_splus_add`, `vLog_ge_of_nonneg`: on the strict-dominance branch the
  log-linear velocity is bounded below by a positive constant (Appendix A, main branch).
* `abs_vLin_le`, `abs_vLog_le`: the linear velocity is bounded; the log-linear velocity grows at
  most linearly (footnote to Section 3.2).
* `lipschitzWith_vLog`, `lipschitzWith_vLin`: both velocities are globally Lipschitz in `w`.
-/

open Real

namespace DominanceInversion

/-- The softplus function `ln (1 + e^z)`. -/
noncomputable def splus (z : ℝ) : ℝ := Real.log (1 + Real.exp z)

lemma one_add_exp_eq (z : ℝ) : 1 + Real.exp z = Real.exp z * (1 + Real.exp (-z)) := by
  rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring

/-- `splus z = z + splus (-z)`. -/
lemma splus_eq_add_splus_neg (z : ℝ) : splus z = z + splus (-z) := by
  unfold splus
  rw [one_add_exp_eq z, Real.log_mul (Real.exp_pos z).ne' (by positivity), Real.log_exp]

lemma splus_pos (z : ℝ) : 0 < splus z := by
  unfold splus
  exact Real.log_pos (by linarith [Real.exp_pos z])

lemma splus_zero : splus 0 = Real.log 2 := by
  unfold splus
  rw [Real.exp_zero]; norm_num

/-- `z < splus z`. -/
lemma lt_splus (z : ℝ) : z < splus z := by
  have := splus_pos (-z)
  rw [splus_eq_add_splus_neg z]; linarith

lemma splus_strictMono : StrictMono splus := by
  intro a b hab
  unfold splus
  exact Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr hab])

/-- `splus z ≤ ln 2` for `z ≤ 0`. -/
lemma splus_le_log_two {z : ℝ} (hz : z ≤ 0) : splus z ≤ Real.log 2 := by
  rw [← splus_zero]
  exact splus_strictMono.monotone hz

/-- `splus z ≤ e^z`. -/
lemma splus_le_exp (z : ℝ) : splus z ≤ Real.exp z := by
  unfold splus
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + Real.exp z by positivity)
  linarith

/-- `splus z ≤ max z 0 + ln 2`. -/
lemma splus_le_max_add (z : ℝ) : splus z ≤ max z 0 + Real.log 2 := by
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, zero_add]; exact splus_le_log_two hz
  · rw [max_eq_left hz, splus_eq_add_splus_neg z]
    have := splus_le_log_two (neg_nonpos.mpr hz)
    linarith

/-- `splus z ≤ |z| + ln 2`. -/
lemma splus_le_abs_add (z : ℝ) : splus z ≤ |z| + Real.log 2 :=
  (splus_le_max_add z).trans (by
    have : max z 0 ≤ |z| := max_le (le_abs_self z) (abs_nonneg z)
    linarith)

/-- `ln y₁ = -splus (-w)` for `y₁ = σ(w)`. -/
lemma log_sigmoid (w : ℝ) : Real.log (Real.sigmoid w) = -splus (-w) := by
  unfold splus
  rw [Real.sigmoid_def, Real.log_inv]

/-- `ln y₂ = -splus w` for `y₂ = 1 - σ(w)`. -/
lemma log_one_sub_sigmoid (w : ℝ) : Real.log (1 - Real.sigmoid w) = -splus w := by
  rw [← Real.sigmoid_neg, log_sigmoid, neg_neg]

/-- `ln y₁ - ln y₂ = w`: the log-odds of `(σ(w), 1 - σ(w))` is `w`. -/
lemma log_sigmoid_sub_log_one_sub (w : ℝ) :
    Real.log (Real.sigmoid w) - Real.log (1 - Real.sigmoid w) = w := by
  rw [log_sigmoid, log_one_sub_sigmoid]
  have := splus_eq_add_splus_neg w
  linarith

/-- The log-linear velocity before Theorem 3.1 in softplus form:
`v̇_Log = -Δ₀ ln y₁ - Δ₁ ln y₂ = Δ₀ splus(-w) + Δ₁ splus(w)`. -/
theorem vLog_eq_splus (Δ₀ Δ₁ w : ℝ) : vLog Δ₀ Δ₁ w = Δ₀ * splus (-w) + Δ₁ * splus w := by
  unfold vLog
  rw [log_sigmoid, log_one_sub_sigmoid]; ring

/-- `d/dz ln(1 + e^z) = σ(z)`. -/
lemma hasDerivAt_splus (z : ℝ) : HasDerivAt splus (Real.sigmoid z) z := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp z) z :=
    (Real.hasDerivAt_exp z).const_add 1
  have h2 := h1.log (by positivity : (1 : ℝ) + Real.exp z ≠ 0)
  have e : Real.exp z / (1 + Real.exp z) = Real.sigmoid z := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp
    ring
  rw [e] at h2
  exact h2

/-- `d/dz ln(1 + e^{-z}) = -(1 - σ(z))`. -/
lemma hasDerivAt_splus_neg (z : ℝ) :
    HasDerivAt (fun x => splus (-x)) (-(1 - Real.sigmoid z)) z := by
  have h := (hasDerivAt_splus (-z)).scomp z (hasDerivAt_neg z)
  simp only [smul_eq_mul, neg_mul, one_mul, Real.sigmoid_neg] at h
  exact h

/-- Section 3.4: `d v̇_Log / dw = Δ₁ y₁ - Δ₀ y₂`. -/
theorem hasDerivAt_vLog (Δ₀ Δ₁ w : ℝ) :
    HasDerivAt (vLog Δ₀ Δ₁) (Δ₁ * Real.sigmoid w - Δ₀ * (1 - Real.sigmoid w)) w := by
  have h := ((hasDerivAt_splus_neg w).const_mul Δ₀).add ((hasDerivAt_splus w).const_mul Δ₁)
  have e : (fun x => Δ₀ * splus (-x) + Δ₁ * splus x) = vLog Δ₀ Δ₁ := by
    funext x; exact (vLog_eq_splus Δ₀ Δ₁ x).symm
  have e' : Δ₀ * -(1 - Real.sigmoid w) + Δ₁ * Real.sigmoid w
      = Δ₁ * Real.sigmoid w - Δ₀ * (1 - Real.sigmoid w) := by ring
  rw [← e, ← e']
  exact h

/-- Appendix A, Step 4: `d v̇_Lin / dw = (Δ₁ - Δ₀) y₁ y₂`. -/
theorem hasDerivAt_vLin (Δ₀ Δ₁ w : ℝ) :
    HasDerivAt (vLin Δ₀ Δ₁) ((Δ₁ - Δ₀) * (Real.sigmoid w * (1 - Real.sigmoid w))) w := by
  have hs := Real.hasDerivAt_sigmoid w
  have h := (hs.const_mul (-Δ₀)).sub ((hs.const_sub 1).const_mul Δ₁)
  have e' : -Δ₀ * (Real.sigmoid w * (1 - Real.sigmoid w))
      - Δ₁ * -(Real.sigmoid w * (1 - Real.sigmoid w))
      = (Δ₁ - Δ₀) * (Real.sigmoid w * (1 - Real.sigmoid w)) := by ring
  rw [← e']
  exact h

lemma continuous_vLog (Δ₀ Δ₁ : ℝ) : Continuous (vLog Δ₀ Δ₁) :=
  continuous_iff_continuousAt.mpr fun w => (hasDerivAt_vLog Δ₀ Δ₁ w).continuousAt

lemma continuous_vLin (Δ₀ Δ₁ : ℝ) : Continuous (vLin Δ₀ Δ₁) :=
  continuous_iff_continuousAt.mpr fun w => (hasDerivAt_vLin Δ₀ Δ₁ w).continuousAt

/-- `2 ln 2 ≤ splus w + splus (-w)`, that is `ln y₁ + ln y₂ ≤ -2 ln 2`. -/
lemma two_log_two_le_splus_add (w : ℝ) : 2 * Real.log 2 ≤ splus w + splus (-w) := by
  unfold splus
  rw [← Real.log_mul (by positivity) (by positivity)]
  have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4]
  apply Real.log_le_log (by norm_num)
  have hprod : (1 + Real.exp w) * (1 + Real.exp (-w)) = 2 + Real.exp w + Real.exp (-w) := by
    have : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  rw [hprod]
  have h1 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [sq_nonneg (Real.exp w - Real.exp (-w)), Real.exp_pos w, Real.exp_pos (-w),
    sq_nonneg (Real.exp w - 1), sq_nonneg (Real.exp (-w) - 1)]

/-- Appendix A, main branch: for `Δ₀, Δ₁ ≥ 0` the log-linear velocity is at least
`2 ln 2 · min(Δ₀, Δ₁)`. -/
theorem vLog_ge_of_nonneg {Δ₀ Δ₁ : ℝ} (h0 : 0 ≤ Δ₀) (h1 : 0 ≤ Δ₁) (w : ℝ) :
    2 * Real.log 2 * min Δ₀ Δ₁ ≤ vLog Δ₀ Δ₁ w := by
  rw [vLog_eq_splus]
  have hm0 : min Δ₀ Δ₁ ≤ Δ₀ := min_le_left _ _
  have hm1 : min Δ₀ Δ₁ ≤ Δ₁ := min_le_right _ _
  have hm : 0 ≤ min Δ₀ Δ₁ := le_min h0 h1
  have hp := splus_pos w
  have hn := splus_pos (-w)
  have hs := two_log_two_le_splus_add w
  nlinarith [mul_le_mul_of_nonneg_right hm0 hn.le, mul_le_mul_of_nonneg_right hm1 hp.le,
    mul_le_mul_of_nonneg_left hs hm]

/-- The linear velocity is a convex combination of `-Δ₀` and `-Δ₁`, hence bounded. -/
theorem abs_vLin_le (Δ₀ Δ₁ w : ℝ) : |vLin Δ₀ Δ₁ w| ≤ max |Δ₀| |Δ₁| := by
  unfold vLin
  have hs0 := Real.sigmoid_nonneg w
  have hs1 := Real.sigmoid_le_one w
  have h1 : |(-Δ₀) * Real.sigmoid w| ≤ max |Δ₀| |Δ₁| * Real.sigmoid w := by
    rw [abs_mul, abs_neg, abs_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
  have h2 : |Δ₁ * (1 - Real.sigmoid w)| ≤ max |Δ₀| |Δ₁| * (1 - Real.sigmoid w) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - Real.sigmoid w)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  calc |(-Δ₀) * Real.sigmoid w - Δ₁ * (1 - Real.sigmoid w)|
      ≤ |(-Δ₀) * Real.sigmoid w| + |Δ₁ * (1 - Real.sigmoid w)| := abs_sub _ _
    _ ≤ max |Δ₀| |Δ₁| * Real.sigmoid w + max |Δ₀| |Δ₁| * (1 - Real.sigmoid w) := add_le_add h1 h2
    _ = max |Δ₀| |Δ₁| := by ring

/-- Footnote to Section 3.2: the log-linear velocity grows at most linearly in the opponent's
log-odds. -/
theorem abs_vLog_le (Δ₀ Δ₁ w : ℝ) : |vLog Δ₀ Δ₁ w| ≤ (|Δ₀| + |Δ₁|) * (|w| + Real.log 2) := by
  rw [vLog_eq_splus]
  have hp := splus_pos w
  have hn := splus_pos (-w)
  have h1 := splus_le_abs_add w
  have h2 := splus_le_abs_add (-w)
  rw [abs_neg] at h2
  calc |Δ₀ * splus (-w) + Δ₁ * splus w|
      ≤ |Δ₀ * splus (-w)| + |Δ₁ * splus w| := abs_add_le _ _
    _ = |Δ₀| * splus (-w) + |Δ₁| * splus w := by
        rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hn]
    _ ≤ |Δ₀| * (|w| + Real.log 2) + |Δ₁| * (|w| + Real.log 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    _ = (|Δ₀| + |Δ₁|) * (|w| + Real.log 2) := by ring

/-- `|d v̇_Log / dw| ≤ max(|Δ₀|, |Δ₁|)`. -/
lemma abs_deriv_vLog_le (Δ₀ Δ₁ w : ℝ) :
    |Δ₁ * Real.sigmoid w - Δ₀ * (1 - Real.sigmoid w)| ≤ max |Δ₀| |Δ₁| := by
  have h := abs_vLin_le (-Δ₁) Δ₀ w
  unfold vLin at h
  rw [neg_neg, abs_neg, max_comm] at h
  exact h

/-- The log-linear velocity is globally Lipschitz in the opponent's log-odds. -/
theorem lipschitzWith_vLog (Δ₀ Δ₁ : ℝ) :
    LipschitzWith (max |Δ₀| |Δ₁|).toNNReal (vLog Δ₀ Δ₁) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun w => (hasDerivAt_vLog Δ₀ Δ₁ w).differentiableAt)
  intro w
  rw [(hasDerivAt_vLog Δ₀ Δ₁ w).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (le_max_of_le_left (abs_nonneg _))]
  exact abs_deriv_vLog_le Δ₀ Δ₁ w

/-- The linear velocity is globally Lipschitz in the opponent's log-odds. -/
theorem lipschitzWith_vLin (Δ₀ Δ₁ : ℝ) : LipschitzWith |Δ₁ - Δ₀|.toNNReal (vLin Δ₀ Δ₁) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun w => (hasDerivAt_vLin Δ₀ Δ₁ w).differentiableAt)
  intro w
  rw [(hasDerivAt_vLin Δ₀ Δ₁ w).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (abs_nonneg _), abs_mul]
  have hs0 := Real.sigmoid_nonneg w
  have hs1 := Real.sigmoid_le_one w
  have h : |Real.sigmoid w * (1 - Real.sigmoid w)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hs0 (by linarith))]
    nlinarith
  calc |Δ₁ - Δ₀| * |Real.sigmoid w * (1 - Real.sigmoid w)| ≤ |Δ₁ - Δ₀| * 1 :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |Δ₁ - Δ₀| := mul_one _

end DominanceInversion

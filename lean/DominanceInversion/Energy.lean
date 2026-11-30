import DominanceInversion.Softplus
import DominanceInversion.EnergyMap
import DominanceInversion.Hamiltonian

/-!
# Appendix A, Part II, Steps 1 to 5: one agent with `Δ₀ Δ₁ < 0`

The scalar velocities of Section 3.2 as functions of the opponent's log-odds `w`, `y₁ = σ(w)`,
`y₂ = 1 - y₁`: `v̇_Log = vLog Δ₀ Δ₁ w = -Δ₀ ln y₁ - Δ₁ ln y₂` and
`v̇_Lin = vLin Δ₀ Δ₁ w = -Δ₀ y₁ - Δ₁ y₂`. The coordination type is `Δ₀ < 0 < Δ₁`, the
anti-coordination type `Δ₁ < 0 < Δ₀`; `typeSign Δ₁` is `+1`, resp. `-1`.

Contents (Appendix A, Part II, numbers as printed).

* Step 1 ("Unique Interior Equilibrium"): `hasDerivAt_vLogY`, `vLogY_deriv_sign` (the derivative
  `∂v̇_Log/∂y₁ = -Δ₀/y₁ + Δ₁/y₂` has constant sign); `vLog_strictMono`, `vLog_strictAnti`;
  the limits `tendsto_vLog_atTop`, `tendsto_vLog_atBot` (coordination type: `-∞` as `w → -∞`,
  `+∞` as `w → +∞`) and `tendsto_vLog_atTop_of_anti`, `tendsto_vLog_atBot_of_anti` (reversed);
  `existsUnique_vLog_zero`, `existsUnique_vLin_zero`; `vLin_eq_zero_iff`, `linZero_mem_Ioo_iff`
  (the linear zero `y₁ = Δ₁/(Δ₁ - Δ₀)`); `vLog_ne_zero`, `vLin_ne_zero` (no zero for
  `Δ₀ Δ₁ > 0`); `existsUnique_vLog_zero_iff`, `existsUnique_vLin_zero_iff`.
* Steps 2 and 3 ("Zero Trace Structure", "Matching Off-Diagonal Jacobian Signs"): `jac`,
  `trace_jac`, `det_jac`, `jacLog_isJacobian`, `jacLin_isJacobian`, `fderiv_fieldLog_eq_jacLog`,
  `fderiv_fieldLin_eq_jacLin` (Step 2 for the Fréchet derivative of the field), `hasDerivAt_y₁`,
  `dLog_eq_chain`, `dLin_eq_chain`, `deriv_y_same_sign`, `dLog_mul_dLin_pos`,
  `det_jacLog_mul_det_jacLin_pos`.
* Step 4 ("Global Orbit Structure via Energy Decomposition"): `conserved_decoupled`,
  `conserved_fieldLog`, `conserved_fieldLin`; `hasDerivAt_deriv_gLog`, `hasDerivAt_deriv_hLin`
  (`g_A''`, `h_A''`); `strictConvexOn_gLog`, `strictConcaveOn_gLog`, `strictConvexOn_hLin`,
  `strictConcaveOn_hLin`; the asymptotics `abs_vLog_sub_le`, `abs_vLog_add_le`,
  `tendsto_vLog_div_atTop`, `tendsto_vLog_div_atBot`, `tendsto_gLog_div_sq_atTop`,
  `tendsto_gLog_div_sq_atBot`, `isEquivalent_vLog_atTop`, `isEquivalent_vLog_atBot`,
  `isEquivalent_gLog_atTop`, `isEquivalent_gLog_atBot`, `tendsto_vLin_atTop`,
  `tendsto_vLin_atBot`; coercivity `tendsto_gLog_of_coord`, `tendsto_hLin_of_coord`,
  `tendsto_gLog_of_anti`, `tendsto_hLin_of_anti`, `tendsto_typeSign_mul_gLog_atTop`, ...;
  `hasDerivAt_ham`, `centre_case`, `saddle_case` (log-linear model), `centre_case_lin`,
  `saddle_case_lin` (linear model).
* Step 5 ("Explicit Vertex-Fixing Equivalence"): `absEnergy_props_log`, `absEnergy_props_lin`
  (the energy coordinates `p`, `q`); `tendsto_abs_vLog_div_sqrt`, `tendsto_abs_vLin_div_sqrt`
  (the velocities vanish like `√q`); `IsEnergyMatch`, `exists_isEnergyMatch` (the
  energy-matching map `w ↦ w̃(w)` of one agent and the speed ratio `R_A`, with the value
  `√(|g_A''(w*_Log)| / |h_A''(w*_Lin)|)` at the nullcline); `exists_energyHomeomorph` (the
  homeomorphism `h` of `ℝ²`, rest point to rest point, level sets to level sets).
* The interface used by the sufficiency direction of Theorem 3.1: `exists_energyMatch`,
  `Payoffs.exists_energyMatch` (no hypothesis beyond `Δ₀ Δ₁ < 0`).

Not formalised (in this file or elsewhere): the Step 4 statements "Orbits coincide with these
level curves", "the flow is a global centre with no limit cycles", "every level set above the
minimum is a simple closed convex curve encircling it", the four separatrix branches and their
corners, and "the same computation for `h_A`, `h_B` assigns the linear separatrices to the same
four corners". The proof of Theorem 3.1 in this project does not use them. The time change `τ`
and the extension `h̄` of `h` to the closed square (Step 5) are formalised in
`OrbitEquivalence.lean` (`timeChange`, `hbarHomeo`, `matchEquiv`) and used in `Sufficiency.lean`
(`thm_3_1_equiv`, `Sufficiency.IsStep5Equiv`).

Auxiliary results are in the namespace `DominanceInversion.Energy`; the abstract construction
of the energy-matching map is in `EnergyMap.lean`.
-/

open Set Filter Topology

namespace DominanceInversion

namespace Energy

/-! ## Derivatives of the two velocities -/

/-- `d v̇_Log / dw = Δ₁ y₁ - Δ₀ y₂` with `y₁ = σ(w)`: the paper's `g_A''(w)` (Step 4). -/
noncomputable def dLog (Δ₀ Δ₁ w : ℝ) : ℝ := Δ₁ * Real.sigmoid w - Δ₀ * (1 - Real.sigmoid w)

/-- `d v̇_Lin / dw = (Δ₁ - Δ₀) y₁ y₂`: the paper's `h_A''(w)` (Step 4). -/
noncomputable def dLin (Δ₀ Δ₁ w : ℝ) : ℝ :=
  (Δ₁ - Δ₀) * (Real.sigmoid w * (1 - Real.sigmoid w))

lemma hasDerivAt_vLog' (Δ₀ Δ₁ w : ℝ) : HasDerivAt (vLog Δ₀ Δ₁) (dLog Δ₀ Δ₁ w) w :=
  hasDerivAt_vLog Δ₀ Δ₁ w

lemma hasDerivAt_vLin' (Δ₀ Δ₁ w : ℝ) : HasDerivAt (vLin Δ₀ Δ₁) (dLin Δ₀ Δ₁ w) w :=
  hasDerivAt_vLin Δ₀ Δ₁ w

/-- Reversing both incentives reverses the log-linear velocity. -/
lemma vLog_neg (Δ₀ Δ₁ w : ℝ) : vLog (-Δ₀) (-Δ₁) w = -vLog Δ₀ Δ₁ w := by
  unfold vLog; ring

/-- Reversing both incentives reverses the linear velocity. -/
lemma vLin_neg (Δ₀ Δ₁ w : ℝ) : vLin (-Δ₀) (-Δ₁) w = -vLin Δ₀ Δ₁ w := by
  unfold vLin; ring

lemma dLog_neg (Δ₀ Δ₁ w : ℝ) : dLog (-Δ₀) (-Δ₁) w = -dLog Δ₀ Δ₁ w := by
  unfold dLog; ring

lemma dLin_neg (Δ₀ Δ₁ w : ℝ) : dLin (-Δ₀) (-Δ₁) w = -dLin Δ₀ Δ₁ w := by
  unfold dLin; ring

/-- For the coordination type the derivative of `v̇_Log` is at least `min(Δ₁, -Δ₀) > 0`. -/
lemma min_le_dLog (Δ₀ Δ₁ w : ℝ) :
    min Δ₁ (-Δ₀) ≤ dLog Δ₀ Δ₁ w := by
  unfold dLog
  have hs := Real.sigmoid_pos w
  have hs1 := Real.sigmoid_lt_one w
  have hm1 : min Δ₁ (-Δ₀) ≤ Δ₁ := min_le_left _ _
  have hm2 : min Δ₁ (-Δ₀) ≤ -Δ₀ := min_le_right _ _
  nlinarith [mul_le_mul_of_nonneg_right hm1 hs.le,
    mul_le_mul_of_nonneg_right hm2 (by linarith : (0:ℝ) ≤ 1 - Real.sigmoid w)]

lemma dLog_pos {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) (w : ℝ) : 0 < dLog Δ₀ Δ₁ w :=
  lt_of_lt_of_le (lt_min h1 (by linarith)) (min_le_dLog Δ₀ Δ₁ w)

lemma dLin_pos {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) (w : ℝ) : 0 < dLin Δ₀ Δ₁ w := by
  unfold dLin
  have hs := Real.sigmoid_pos w
  have hs1 := Real.sigmoid_lt_one w
  have : 0 < Real.sigmoid w * (1 - Real.sigmoid w) := mul_pos hs (by linarith)
  exact mul_pos (by linarith) this

lemma vLog_strictMono {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) : StrictMono (vLog Δ₀ Δ₁) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_vLog' Δ₀ Δ₁) (dLog_pos h0 h1)

lemma vLin_strictMono {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) : StrictMono (vLin Δ₀ Δ₁) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_vLin' Δ₀ Δ₁) (dLin_pos h0 h1)

lemma vLog_strictAnti {Δ₀ Δ₁ : ℝ} (h0 : 0 < Δ₀) (h1 : Δ₁ < 0) : StrictAnti (vLog Δ₀ Δ₁) := by
  intro x y hxy
  have := vLog_strictMono (Δ₀ := -Δ₀) (Δ₁ := -Δ₁) (by linarith) (by linarith) hxy
  rw [vLog_neg, vLog_neg] at this
  linarith

lemma vLin_strictAnti {Δ₀ Δ₁ : ℝ} (h0 : 0 < Δ₀) (h1 : Δ₁ < 0) : StrictAnti (vLin Δ₀ Δ₁) := by
  intro x y hxy
  have := vLin_strictMono (Δ₀ := -Δ₀) (Δ₁ := -Δ₁) (by linarith) (by linarith) hxy
  rw [vLin_neg, vLin_neg] at this
  linarith

/-! ## The limits of the velocities (Step 1 and Step 4) -/

/-- `v̇_Log = Δ₁ w + (Δ₀ + Δ₁) ln(1 + e^{-w})`. -/
lemma vLog_eq_mul_add_splus_neg (Δ₀ Δ₁ w : ℝ) :
    vLog Δ₀ Δ₁ w = Δ₁ * w + (Δ₀ + Δ₁) * splus (-w) := by
  rw [vLog_eq_splus, splus_eq_add_splus_neg w]; ring

/-- `v̇_Log = -Δ₀ w + (Δ₀ + Δ₁) ln(1 + e^{w})`. -/
lemma vLog_eq_mul_add_splus (Δ₀ Δ₁ w : ℝ) :
    vLog Δ₀ Δ₁ w = -Δ₀ * w + (Δ₀ + Δ₁) * splus w := by
  rw [vLog_eq_splus, splus_eq_add_splus_neg (-w), neg_neg]; ring

/-- Step 4, "`v̇_Log ∼ Δ₁ w` as `w → +∞`", in the sharp form: for `w ≥ 0`,
`|v̇_Log - Δ₁ w| ≤ |Δ₀ + Δ₁| ln 2`. -/
theorem abs_vLog_sub_le {Δ₀ Δ₁ w : ℝ} (hw : 0 ≤ w) :
    |vLog Δ₀ Δ₁ w - Δ₁ * w| ≤ |Δ₀ + Δ₁| * Real.log 2 := by
  rw [vLog_eq_mul_add_splus_neg, add_sub_cancel_left, abs_mul,
    abs_of_pos (splus_pos _)]
  exact mul_le_mul_of_nonneg_left (splus_le_log_two (by linarith)) (abs_nonneg _)

/-- Step 4, "`v̇_Log ∼ -Δ₀ w` as `w → -∞`", in the sharp form: for `w ≤ 0`,
`|v̇_Log - (-Δ₀) w| ≤ |Δ₀ + Δ₁| ln 2`. -/
theorem abs_vLog_add_le {Δ₀ Δ₁ w : ℝ} (hw : w ≤ 0) :
    |vLog Δ₀ Δ₁ w - -Δ₀ * w| ≤ |Δ₀ + Δ₁| * Real.log 2 := by
  rw [vLog_eq_mul_add_splus, add_sub_cancel_left, abs_mul, abs_of_pos (splus_pos _)]
  exact mul_le_mul_of_nonneg_left (splus_le_log_two hw) (abs_nonneg _)

/-- A function eventually within a bounded distance `K` of `a w` satisfies `f w / w → a`. -/
lemma tendsto_div_atTop_of_abs_sub_le {f : ℝ → ℝ} {a K : ℝ}
    (hf : ∀ᶠ w in atTop, |f w - a * w| ≤ K) : Tendsto (fun w => f w / w) atTop (𝓝 a) := by
  have h0 : Tendsto (fun w : ℝ => K / w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlow : Tendsto (fun w : ℝ => a - K / w) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub h0
  have hup : Tendsto (fun w : ℝ => a + K / w) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, hf] with w hw hfw
    have h1 := div_le_div_of_nonneg_right (abs_le.mp hfw).1 hw.le
    have e : f w / w = a + (f w - a * w) / w := by field_simp; ring
    rw [e, neg_div] at *
    linarith
  · filter_upwards [eventually_gt_atTop 0, hf] with w hw hfw
    have h1 := div_le_div_of_nonneg_right (abs_le.mp hfw).2 hw.le
    have e : f w / w = a + (f w - a * w) / w := by field_simp; ring
    rw [e]
    linarith

/-- Step 4: `v̇_Log / w → Δ₁` as `w → +∞` (the asymptotic equivalence `v̇_Log ∼ Δ₁ w`). -/
theorem tendsto_vLog_div_atTop (Δ₀ Δ₁ : ℝ) :
    Tendsto (fun w => vLog Δ₀ Δ₁ w / w) atTop (𝓝 Δ₁) :=
  tendsto_div_atTop_of_abs_sub_le ((eventually_ge_atTop 0).mono fun _ hw => abs_vLog_sub_le hw)

/-- Step 4: `v̇_Log / w → -Δ₀` as `w → -∞` (the asymptotic equivalence `v̇_Log ∼ -Δ₀ w`). -/
theorem tendsto_vLog_div_atBot (Δ₀ Δ₁ : ℝ) :
    Tendsto (fun w => vLog Δ₀ Δ₁ w / w) atBot (𝓝 (-Δ₀)) := by
  have h := tendsto_div_atTop_of_abs_sub_le (f := fun s => -vLog Δ₀ Δ₁ (-s)) (a := -Δ₀)
    (K := |Δ₀ + Δ₁| * Real.log 2) ((eventually_ge_atTop 0).mono fun s hs => by
      have := abs_vLog_add_le (Δ₀ := Δ₀) (Δ₁ := Δ₁) (w := -s) (by linarith)
      rw [← abs_neg] at this
      convert this using 2; ring)
  refine (Asymp.tendsto_comp_neg_atTop_iff (f := fun w => vLog Δ₀ Δ₁ w / w)).mp ?_
  refine h.congr fun s => ?_
  show -vLog Δ₀ Δ₁ (-s) / s = vLog Δ₀ Δ₁ (-s) / -s
  rw [div_neg, neg_div]

/-- Appendix A, Part II, Step 1, "infinite limits of opposite signs at the two ends": for the
coordination type `Δ₀ < 0 < Δ₁`, `v̇_Log → +∞` as `w → +∞` (`y₁ → 1`). -/
theorem tendsto_vLog_atTop {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) :
    Tendsto (vLog Δ₀ Δ₁) atTop atTop :=
  Asymp.tendsto_atTop_of_deriv_ge (t₁ := 0) (lt_min h1 (by linarith))
    (fun t _ => hasDerivAt_vLog' Δ₀ Δ₁ t) (fun t _ => min_le_dLog Δ₀ Δ₁ t)

/-- Appendix A, Part II, Step 1, "infinite limits of opposite signs at the two ends": for the
coordination type `Δ₀ < 0 < Δ₁`, `v̇_Log → -∞` as `w → -∞` (`y₁ → 0`). -/
theorem tendsto_vLog_atBot {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) :
    Tendsto (vLog Δ₀ Δ₁) atBot atBot := by
  have h := Asymp.tendsto_atTop_of_deriv_ge (f := fun s => -vLog Δ₀ Δ₁ (-s))
    (f' := fun s => dLog Δ₀ Δ₁ (-s)) (t₁ := 0) (lt_min h1 (by linarith))
    (fun t ht => by
      have := (Asymp.comp_neg (f := vLog Δ₀ Δ₁) (f' := dLog Δ₀ Δ₁) (t₀ := 0)
        (fun t _ => hasDerivAt_vLog' Δ₀ Δ₁ t) t ht).fun_neg
      simpa using this)
    (fun t _ => min_le_dLog Δ₀ Δ₁ (-t))
  have h2 : Tendsto (fun s => vLog Δ₀ Δ₁ (-s)) atTop atBot := by
    have := tendsto_neg_atTop_atBot.comp h
    simpa [Function.comp_def] using this
  exact Asymp.tendsto_comp_neg_atTop_iff.mp h2

/-- Step 4: `v̇_Lin → -Δ₀` as `w → +∞`. -/
theorem tendsto_vLin_atTop (Δ₀ Δ₁ : ℝ) : Tendsto (vLin Δ₀ Δ₁) atTop (𝓝 (-Δ₀)) := by
  have h := ((Real.tendsto_sigmoid_atTop.const_mul (-Δ₀)).sub
    ((tendsto_const_nhds (x := (1:ℝ))).sub Real.tendsto_sigmoid_atTop |>.const_mul Δ₁))
  rw [show -Δ₀ = -Δ₀ * 1 - Δ₁ * (1 - 1) by ring]
  exact h

/-- Step 4: `v̇_Lin → -Δ₁` as `w → -∞`. -/
theorem tendsto_vLin_atBot (Δ₀ Δ₁ : ℝ) : Tendsto (vLin Δ₀ Δ₁) atBot (𝓝 (-Δ₁)) := by
  have h := ((Real.tendsto_sigmoid_atBot.const_mul (-Δ₀)).sub
    ((tendsto_const_nhds (x := (1:ℝ))).sub Real.tendsto_sigmoid_atBot |>.const_mul Δ₁))
  rw [show -Δ₁ = -Δ₀ * 0 - Δ₁ * (1 - 0) by ring]
  exact h


/-- Appendix A, Part II, Step 1: for the anti-coordination type `Δ₁ < 0 < Δ₀` the limits are
reversed: `v̇_Log → -∞` as `w → +∞`. -/
theorem tendsto_vLog_atTop_of_anti {Δ₀ Δ₁ : ℝ} (h0 : 0 < Δ₀) (h1 : Δ₁ < 0) :
    Tendsto (vLog Δ₀ Δ₁) atTop atBot := by
  have h := tendsto_neg_atTop_atBot.comp
    (tendsto_vLog_atTop (Δ₀ := -Δ₀) (Δ₁ := -Δ₁) (by linarith) (by linarith))
  refine h.congr fun w => ?_
  simp [vLog_neg]

/-- Appendix A, Part II, Step 1, anti-coordination type `Δ₁ < 0 < Δ₀`: `v̇_Log → +∞` as
`w → -∞`. -/
theorem tendsto_vLog_atBot_of_anti {Δ₀ Δ₁ : ℝ} (h0 : 0 < Δ₀) (h1 : Δ₁ < 0) :
    Tendsto (vLog Δ₀ Δ₁) atBot atTop := by
  have h := tendsto_neg_atBot_atTop.comp
    (tendsto_vLog_atBot (Δ₀ := -Δ₀) (Δ₁ := -Δ₁) (by linarith) (by linarith))
  refine h.congr fun w => ?_
  simp [vLog_neg]

/-! ## Step 1: the derivative in the probability coordinate `y₁` -/

/-- `v̇_Log = -Δ₀ ln y₁ - Δ₁ ln y₂` as a function of `y₁ ∈ (0, 1)`. -/
noncomputable def vLogY (Δ₀ Δ₁ y : ℝ) : ℝ := -Δ₀ * Real.log y - Δ₁ * Real.log (1 - y)

lemma vLog_eq_vLogY (Δ₀ Δ₁ w : ℝ) : vLog Δ₀ Δ₁ w = vLogY Δ₀ Δ₁ (Real.sigmoid w) := rfl

/-- Step 1: `∂v̇_Log/∂y₁ = -Δ₀/y₁ + Δ₁/y₂` on `(0, 1)`. -/
theorem hasDerivAt_vLogY (Δ₀ Δ₁ : ℝ) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt (vLogY Δ₀ Δ₁) (-Δ₀ / y + Δ₁ / (1 - y)) y := by
  have h1 := (Real.hasDerivAt_log hy0.ne').const_mul (-Δ₀)
  have h2 := ((Real.hasDerivAt_log (by linarith : (1 : ℝ) - y ≠ 0)).comp y
    ((hasDerivAt_id y).const_sub 1)).const_mul Δ₁
  have h : HasDerivAt (fun y => -Δ₀ * Real.log y - Δ₁ * Real.log (1 - y))
      (-Δ₀ * y⁻¹ - Δ₁ * ((1 - y)⁻¹ * -1)) y := h1.sub h2
  rw [show -Δ₀ / y + Δ₁ / (1 - y) = -Δ₀ * y⁻¹ - Δ₁ * ((1 - y)⁻¹ * -1) by ring]
  exact h

/-- Step 1: for `Δ₀ Δ₁ < 0` the derivative `-Δ₀/y₁ + Δ₁/y₂` has the constant sign of `Δ₁` on
`(0, 1)`. -/
theorem vLogY_deriv_sign {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < Δ₁ * (-Δ₀ / y + Δ₁ / (1 - y)) := by
  rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have : -Δ₀ / y + Δ₁ / (1 - y) < 0 := by
      have a1 : -Δ₀ / y < 0 := div_neg_of_neg_of_pos (by linarith) hy0
      have a2 : Δ₁ / (1 - y) < 0 := div_neg_of_neg_of_pos h1 (by linarith)
      linarith
    exact mul_pos_of_neg_of_neg h1 this
  · have : 0 < -Δ₀ / y + Δ₁ / (1 - y) := by
      have a1 : 0 < -Δ₀ / y := div_pos (by linarith) hy0
      have a2 : 0 < Δ₁ / (1 - y) := div_pos h1 (by linarith)
      linarith
    exact mul_pos h1 this

/-! ## Zeros of the velocities (Step 1) -/

lemma exists_vLog_zero_of_coord {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) :
    ∃ c, vLog Δ₀ Δ₁ c = 0 :=
  (continuous_vLog Δ₀ Δ₁).surjective (tendsto_vLog_atTop h0 h1) (tendsto_vLog_atBot h0 h1) 0

lemma exists_vLin_zero_of_coord {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) :
    ∃ c, vLin Δ₀ Δ₁ c = 0 := by
  obtain ⟨a, ha⟩ := ((tendsto_vLin_atBot Δ₀ Δ₁).eventually
    (gt_mem_nhds (by linarith : -Δ₁ < 0))).exists
  obtain ⟨b, hb⟩ := ((tendsto_vLin_atTop Δ₀ Δ₁).eventually
    (lt_mem_nhds (by linarith : (0:ℝ) < -Δ₀))).exists
  obtain ⟨c, hc⟩ := intermediate_value_univ a b (continuous_vLin Δ₀ Δ₁)
    ⟨ha.le, hb.le⟩
  exact ⟨c, hc⟩

lemma exists_vLog_zero {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) : ∃ c, vLog Δ₀ Δ₁ c = 0 := by
  rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨c, hc⟩ := exists_vLog_zero_of_coord (Δ₀ := -Δ₀) (Δ₁ := -Δ₁) (by linarith)
      (by linarith)
    exact ⟨c, by rw [vLog_neg] at hc; linarith⟩
  · exact exists_vLog_zero_of_coord h0 h1

lemma exists_vLin_zero {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) : ∃ c, vLin Δ₀ Δ₁ c = 0 := by
  rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨c, hc⟩ := exists_vLin_zero_of_coord (Δ₀ := -Δ₀) (Δ₁ := -Δ₁) (by linarith)
      (by linarith)
    exact ⟨c, by rw [vLin_neg] at hc; linarith⟩
  · exact exists_vLin_zero_of_coord h0 h1

/-- `+1` for the coordination type (`Δ₁ > 0`), `-1` otherwise. -/
noncomputable def typeSign (Δ₁ : ℝ) : ℝ := if 0 < Δ₁ then 1 else -1

lemma typeSign_cases (Δ₁ : ℝ) : typeSign Δ₁ = 1 ∨ typeSign Δ₁ = -1 := by
  unfold typeSign; split_ifs <;> simp

lemma abs_typeSign (Δ₁ : ℝ) : |typeSign Δ₁| = 1 := by
  rcases typeSign_cases Δ₁ with h | h <;> simp [h]

lemma typeSign_ne_zero (Δ₁ : ℝ) : typeSign Δ₁ ≠ 0 := by
  rcases typeSign_cases Δ₁ with h | h <;> simp [h]

/-- The signed second derivative `typeSign · g''` is positive. -/
lemma typeSign_mul_dLog_pos {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) (w : ℝ) :
    0 < typeSign Δ₁ * dLog Δ₀ Δ₁ w := by
  rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [typeSign, ite_eq_right (not_lt.mpr h1.le), neg_one_mul, ← dLog_neg]
    exact dLog_pos (by linarith) (by linarith) w
  · rw [typeSign, ite_eq_left h1, one_mul]; exact dLog_pos h0 h1 w

/-- The signed second derivative `typeSign · h''` is positive. -/
lemma typeSign_mul_dLin_pos {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) (w : ℝ) :
    0 < typeSign Δ₁ * dLin Δ₀ Δ₁ w := by
  rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [typeSign, ite_eq_right (not_lt.mpr h1.le), neg_one_mul, ← dLin_neg]
    exact dLin_pos (by linarith) (by linarith) w
  · rw [typeSign, ite_eq_left h1, one_mul]; exact dLin_pos h0 h1 w

/-- The signed log-linear velocity `typeSign · v̇_Log` satisfies the hypotheses of
`EnergyMap.Regular` at any zero of `v̇_Log`. -/
lemma regular_sLog {Δ₀ Δ₁ c : ℝ} (h : Δ₀ * Δ₁ < 0) (hc : vLog Δ₀ Δ₁ c = 0) :
    EnergyMap.Regular (fun w => typeSign Δ₁ * vLog Δ₀ Δ₁ w) c (typeSign Δ₁ * dLog Δ₀ Δ₁ c) where
  continuous := continuous_const.mul (continuous_vLog Δ₀ Δ₁)
  strictMono := strictMono_of_hasDerivAt_pos (fun w => (hasDerivAt_vLog' Δ₀ Δ₁ w).const_mul _)
    (typeSign_mul_dLog_pos h)
  zero := by simp [hc]
  hasDerivAt := (hasDerivAt_vLog' Δ₀ Δ₁ c).const_mul _
  pos := typeSign_mul_dLog_pos h c

/-- The signed linear velocity `typeSign · v̇_Lin` satisfies the hypotheses of
`EnergyMap.Regular` at any zero of `v̇_Lin`. -/
lemma regular_sLin {Δ₀ Δ₁ c : ℝ} (h : Δ₀ * Δ₁ < 0) (hc : vLin Δ₀ Δ₁ c = 0) :
    EnergyMap.Regular (fun w => typeSign Δ₁ * vLin Δ₀ Δ₁ w) c (typeSign Δ₁ * dLin Δ₀ Δ₁ c) where
  continuous := continuous_const.mul (continuous_vLin Δ₀ Δ₁)
  strictMono := strictMono_of_hasDerivAt_pos (fun w => (hasDerivAt_vLin' Δ₀ Δ₁ w).const_mul _)
    (typeSign_mul_dLin_pos h)
  zero := by simp [hc]
  hasDerivAt := (hasDerivAt_vLin' Δ₀ Δ₁ c).const_mul _
  pos := typeSign_mul_dLin_pos h c

/-- Appendix A, Part II, Step 1: "if `Δ₀ⁱ Δ₁ⁱ < 0`, the partial derivative
`∂v̇_Log/∂y₁ = -Δ₀ⁱ/y₁ + Δ₁ⁱ/y₂` maintains a constant sign on `(0, 1)`, rendering `v̇_Log`
strictly monotone with infinite limits of opposite signs at the two ends, which yields exactly
one interior zero." The constant sign is `vLogY_deriv_sign`, the monotonicity
`vLog_strictMono`, `vLog_strictAnti`, the limits
`tendsto_vLog_atTop` and its variants. -/
theorem existsUnique_vLog_zero {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) : ∃! w, vLog Δ₀ Δ₁ w = 0 := by
  obtain ⟨c, hc⟩ := exists_vLog_zero h
  refine ⟨c, hc, fun w hw => ?_⟩
  apply (regular_sLog h hc).strictMono.injective
  simp [hw, hc]

/-- Appendix A, Part II, Step 1: for `Δ₀ Δ₁ < 0` the linear velocity has exactly one zero
("Similarly, the linear model has an interior zero"). -/
theorem existsUnique_vLin_zero {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) : ∃! w, vLin Δ₀ Δ₁ w = 0 := by
  obtain ⟨c, hc⟩ := exists_vLin_zero h
  refine ⟨c, hc, fun w hw => ?_⟩
  apply (regular_sLin h hc).strictMono.injective
  simp [hw, hc]

/-! DEVIATION: `vLin_eq_zero_iff` and `linZero_mem_Ioo_iff` assume `Δ₀ ≠ Δ₁`, where the printed
formula `Δ₁/(Δ₁ - Δ₀)` is defined (otherwise the statement would hold only through the
convention `x / 0 = 0`). For `Δ₀ Δ₁ < 0` the hypothesis holds automatically. -/

/-- Step 1: "the linear model has an interior zero at `y₁ = Δ₁/(Δ₁ - Δ₀)`". -/
theorem vLin_eq_zero_iff {Δ₀ Δ₁ : ℝ} (hne : Δ₀ ≠ Δ₁) (w : ℝ) :
    vLin Δ₀ Δ₁ w = 0 ↔ Real.sigmoid w = Δ₁ / (Δ₁ - Δ₀) := by
  have hd : Δ₁ - Δ₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [eq_div_iff hd]
  unfold vLin
  constructor <;> intro h <;> linarith

/-- Step 1: "`Δ₁/(Δ₁ - Δ₀)` lies in the open interval `(0, 1)` if and only if `Δ₀ Δ₁ < 0`". -/
theorem linZero_mem_Ioo_iff {Δ₀ Δ₁ : ℝ} (hne : Δ₀ ≠ Δ₁) :
    Δ₁ / (Δ₁ - Δ₀) ∈ Ioo (0 : ℝ) 1 ↔ Δ₀ * Δ₁ < 0 := by
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne.symm) with hd | hd
  · rw [mem_Ioo, div_pos_iff, div_lt_one_of_neg hd]
    constructor
    · rintro ⟨(⟨_, h2⟩ | ⟨h1, _⟩), h3⟩
      · linarith
      · exact mul_neg_of_pos_of_neg (by linarith) h1
    · intro h
      rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨Or.inr ⟨h1, hd⟩, by linarith⟩
      · linarith
  · rw [mem_Ioo, div_pos_iff, div_lt_one hd]
    constructor
    · rintro ⟨(⟨h1, _⟩ | ⟨_, h2⟩), h3⟩
      · exact mul_neg_of_neg_of_pos (by linarith) h1
      · linarith
    · intro h
      rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · linarith
      · exact ⟨Or.inl ⟨h1, hd⟩, by linarith⟩

/-- Step 1: for `Δ₀ Δ₁ ≥ 0`, not both zero, `v̇_Log` has no zero (for `Δ₀ Δ₁ > 0`: "their
weighted sum has a strict, non-zero sign everywhere"). -/
theorem vLog_ne_zero {Δ₀ Δ₁ : ℝ} (h : 0 ≤ Δ₀ * Δ₁) (hne : Δ₀ ≠ 0 ∨ Δ₁ ≠ 0) (w : ℝ) :
    vLog Δ₀ Δ₁ w ≠ 0 := by
  rw [vLog_eq_splus]
  intro hz
  have p := splus_pos (-w)
  have q := splus_pos w
  have e0 : Δ₀ ^ 2 * splus (-w) = -(Δ₀ * Δ₁) * splus w := by linear_combination Δ₀ * hz
  have e1 : Δ₁ ^ 2 * splus w = -(Δ₀ * Δ₁) * splus (-w) := by linear_combination Δ₁ * hz
  have z0 : Δ₀ ^ 2 = 0 := by
    have : Δ₀ ^ 2 * splus (-w) ≤ 0 := by rw [e0]; nlinarith
    nlinarith [sq_nonneg Δ₀]
  have z1 : Δ₁ ^ 2 = 0 := by
    have : Δ₁ ^ 2 * splus w ≤ 0 := by rw [e1]; nlinarith
    nlinarith [sq_nonneg Δ₁]
  rcases hne with h0 | h1
  · exact h0 (pow_eq_zero_iff two_ne_zero |>.mp z0)
  · exact h1 (pow_eq_zero_iff two_ne_zero |>.mp z1)

/-- Step 1: for `Δ₀ Δ₁ ≥ 0`, not both zero, `v̇_Lin` has no zero. -/
theorem vLin_ne_zero {Δ₀ Δ₁ : ℝ} (h : 0 ≤ Δ₀ * Δ₁) (hne : Δ₀ ≠ 0 ∨ Δ₁ ≠ 0) (w : ℝ) :
    vLin Δ₀ Δ₁ w ≠ 0 := by
  unfold vLin
  intro hz
  have p := Real.sigmoid_pos w
  have q : 0 < 1 - Real.sigmoid w := by linarith [Real.sigmoid_lt_one w]
  have e0 : Δ₀ ^ 2 * Real.sigmoid w = -(Δ₀ * Δ₁) * (1 - Real.sigmoid w) := by
    linear_combination -Δ₀ * hz
  have e1 : Δ₁ ^ 2 * (1 - Real.sigmoid w) = -(Δ₀ * Δ₁) * Real.sigmoid w := by
    linear_combination -Δ₁ * hz
  have z0 : Δ₀ ^ 2 = 0 := by
    have : Δ₀ ^ 2 * Real.sigmoid w ≤ 0 := by rw [e0]; nlinarith
    nlinarith [sq_nonneg Δ₀]
  have z1 : Δ₁ ^ 2 = 0 := by
    have : Δ₁ ^ 2 * (1 - Real.sigmoid w) ≤ 0 := by rw [e1]; nlinarith
    nlinarith [sq_nonneg Δ₁]
  rcases hne with h0 | h1
  · exact h0 (pow_eq_zero_iff two_ne_zero |>.mp z0)
  · exact h1 (pow_eq_zero_iff two_ne_zero |>.mp z1)

/-- Step 1: "both models contain exactly one interior nullcline for agent `i` if and only if
`Δ₀ Δ₁ < 0`" (log-linear model). -/
theorem existsUnique_vLog_zero_iff (Δ₀ Δ₁ : ℝ) : (∃! w, vLog Δ₀ Δ₁ w = 0) ↔ Δ₀ * Δ₁ < 0 := by
  refine ⟨fun hu => ?_, existsUnique_vLog_zero⟩
  by_contra hn
  replace hn : 0 ≤ Δ₀ * Δ₁ := not_lt.mp hn
  by_cases hz : Δ₀ = 0 ∧ Δ₁ = 0
  · obtain ⟨h0, h1⟩ := hz
    have hall : ∀ w, vLog Δ₀ Δ₁ w = 0 := fun w => by simp [vLog, h0, h1]
    have := hu.unique (hall 0) (hall 1)
    norm_num at this
  · obtain ⟨w, hw, -⟩ := hu
    exact vLog_ne_zero hn (by tauto) w hw

/-- Step 1: the same characterisation for the linear model. -/
theorem existsUnique_vLin_zero_iff (Δ₀ Δ₁ : ℝ) : (∃! w, vLin Δ₀ Δ₁ w = 0) ↔ Δ₀ * Δ₁ < 0 := by
  refine ⟨fun hu => ?_, existsUnique_vLin_zero⟩
  by_contra hn
  replace hn : 0 ≤ Δ₀ * Δ₁ := not_lt.mp hn
  by_cases hz : Δ₀ = 0 ∧ Δ₁ = 0
  · obtain ⟨h0, h1⟩ := hz
    have hall : ∀ w, vLin Δ₀ Δ₁ w = 0 := fun w => by simp [vLin, h0, h1]
    have := hu.unique (hall 0) (hall 1)
    norm_num at this
  · obtain ⟨w, hw, -⟩ := hu
    exact vLin_ne_zero hn (by tauto) w hw

/-! ## Steps 2 and 3: the Jacobian -/

/-- Step 3: `∂y₁/∂w = y₁ y₂ > 0`. -/
theorem hasDerivAt_y₁ (w : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid w * (1 - Real.sigmoid w)) w ∧
      0 < Real.sigmoid w * (1 - Real.sigmoid w) :=
  ⟨Real.hasDerivAt_sigmoid w,
    mul_pos (Real.sigmoid_pos w) (by linarith [Real.sigmoid_lt_one w])⟩

/-- Step 3, chain rule, log-linear model: `∂v̇/∂w = (∂v̇/∂y₁)(∂y₁/∂w)` with
`∂v̇/∂y₁ = -Δ₀/y₁ + Δ₁/y₂`. -/
theorem dLog_eq_chain (Δ₀ Δ₁ w : ℝ) :
    dLog Δ₀ Δ₁ w = (-Δ₀ / Real.sigmoid w + Δ₁ / (1 - Real.sigmoid w)) *
      (Real.sigmoid w * (1 - Real.sigmoid w)) := by
  have h0 := (Real.sigmoid_pos w).ne'
  have h1 : 1 - Real.sigmoid w ≠ 0 := by linarith [Real.sigmoid_lt_one w]
  unfold dLog
  field_simp
  ring

/-- Step 3, chain rule, linear model: `∂v̇/∂y₁ = -Δ₀ + Δ₁`. -/
theorem dLin_eq_chain (Δ₀ Δ₁ w : ℝ) :
    dLin Δ₀ Δ₁ w = (-Δ₀ + Δ₁) * (Real.sigmoid w * (1 - Real.sigmoid w)) := by
  unfold dLin; ring

/-- Step 3: "Because `Δ₀` and `Δ₁` have opposite signs, the two derivatives share the same
sign": `∂v̇_Log/∂y₁` at any `y₁ ∈ (0, 1)` and `∂v̇_Lin/∂y₁ = -Δ₀ + Δ₁`. -/
theorem deriv_y_same_sign {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 < (-Δ₀ / y + Δ₁ / (1 - y)) * (-Δ₀ + Δ₁) := by
  rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have a1 : -Δ₀ / y < 0 := div_neg_of_neg_of_pos (by linarith) hy0
    have a2 : Δ₁ / (1 - y) < 0 := div_neg_of_neg_of_pos h1 (by linarith)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have a1 : 0 < -Δ₀ / y := div_pos (by linarith) hy0
    have a2 : 0 < Δ₁ / (1 - y) := div_pos h1 (by linarith)
    exact mul_pos (by linarith) (by linarith)

/-- Step 3 in log-odds: the derivatives of `v̇_Log` and `v̇_Lin` have the same strict sign at
every pair of points `w`, `w'`. -/
theorem dLog_mul_dLin_pos {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) (w w' : ℝ) :
    0 < dLog Δ₀ Δ₁ w * dLin Δ₀ Δ₁ w' := by
  have h1 := typeSign_mul_dLog_pos h w
  have h2 := typeSign_mul_dLin_pos h w'
  rcases typeSign_cases Δ₁ with hs | hs <;> rw [hs] at h1 h2 <;> nlinarith

/-- The Jacobian `[[∂v̇/∂v, ∂v̇/∂w], [∂ẇ/∂v, ∂ẇ/∂w]] = [[0, p], [q, 0]]` of an orthogonally
decoupled field (Step 2). -/
def jac (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, p; q, 0]

/-- Appendix A, Part II, Step 2: "the diagonal entries of the Jacobian matrix are identically
zero (`∂v̇/∂v = ∂ẇ/∂w = 0`), so the trace vanishes (`∇ · 𝒳 = 0`)". As stated here this holds by
the definition of `jac p q` (a matrix with zero diagonal). That `jacLog G z`, `jacLin G z` are
the Jacobians of the two fields is `jacLog_isJacobian`, `jacLin_isJacobian` (partial
derivatives), and for the Fréchet derivative of the field itself `fderiv_fieldLog_eq_jacLog`,
`fderiv_fieldLin_eq_jacLin`, from `Game.jacobian_fieldLog`, `Game.jacobian_fieldLin`
(`Hamiltonian.lean`). -/
theorem trace_jac (p q : ℝ) : (jac p q).trace = 0 := by
  simp [jac, Matrix.trace_fin_two]

/-- Step 3: `det J = -(∂v̇/∂w)(∂ẇ/∂v)`. -/
theorem det_jac (p q : ℝ) : (jac p q).det = -(p * q) := by
  simp [jac, Matrix.det_fin_two]

/-- Step 2: the first column of the Jacobian of a decoupled field, `(∂v̇/∂v, ∂ẇ/∂v) = (0, b')`. -/
theorem hasDerivAt_decoupled_v {a b : ℝ → ℝ} {q v : ℝ} (hb : HasDerivAt b q v) (w : ℝ) :
    HasDerivAt (fun v' => decoupled a b (v', w)) (0, q) v :=
  (hasDerivAt_const v (a w)).prodMk hb

/-- Step 2: the second column of the Jacobian of a decoupled field, `(∂v̇/∂w, ∂ẇ/∂w) = (a', 0)`. -/
theorem hasDerivAt_decoupled_w {a b : ℝ → ℝ} {p w : ℝ} (ha : HasDerivAt a p w) (v : ℝ) :
    HasDerivAt (fun w' => decoupled a b (v, w')) (p, 0) w :=
  ha.prodMk (hasDerivAt_const w (b v))

/-- The Jacobian of the log-linear field at `z = (v, w)`. -/
noncomputable def jacLog (G : Game) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jac (dLog G.A.Δ₀ G.A.Δ₁ z.2) (dLog G.B.Δ₀ G.B.Δ₁ z.1)

/-- The Jacobian of the linear field at `z = (v, w)`. -/
noncomputable def jacLin (G : Game) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jac (dLin G.A.Δ₀ G.A.Δ₁ z.2) (dLin G.B.Δ₀ G.B.Δ₁ z.1)

/-- `jacLog G z` is the Jacobian of `G.fieldLog` at `z`: its columns are the partial
derivatives in `v` and in `w`. -/
theorem jacLog_isJacobian (G : Game) (z : ℝ × ℝ) :
    HasDerivAt (fun v => G.fieldLog (v, z.2)) (jacLog G z 0 0, jacLog G z 1 0) z.1 ∧
      HasDerivAt (fun w => G.fieldLog (z.1, w)) (jacLog G z 0 1, jacLog G z 1 1) z.2 :=
  ⟨hasDerivAt_decoupled_v (hasDerivAt_vLog' _ _ _) _,
    hasDerivAt_decoupled_w (hasDerivAt_vLog' _ _ _) _⟩

/-- `jacLin G z` is the Jacobian of `G.fieldLin` at `z`. -/
theorem jacLin_isJacobian (G : Game) (z : ℝ × ℝ) :
    HasDerivAt (fun v => G.fieldLin (v, z.2)) (jacLin G z 0 0, jacLin G z 1 0) z.1 ∧
      HasDerivAt (fun w => G.fieldLin (z.1, w)) (jacLin G z 0 1, jacLin G z 1 1) z.2 :=
  ⟨hasDerivAt_decoupled_v (hasDerivAt_vLin' _ _ _) _,
    hasDerivAt_decoupled_w (hasDerivAt_vLin' _ _ _) _⟩

/-- **Appendix A, Part II, Step 2** ("Zero Trace Structure"), for the Fréchet derivative of the
log-linear field: "Agent A's velocity `v̇` depends only on the opponent's state `w`, and Agent
B's velocity `ẇ` depends only on `v`. Therefore, the diagonal entries of the Jacobian matrix are
identically zero (`∂v̇/∂v = ∂ẇ/∂w = 0`), so the trace vanishes (`∇ · 𝒳 = 0`)." At every `z`
the field `𝒳_Log` is differentiable, the matrix of its derivative in the standard basis is
`jacLog G z` (zero diagonal), and its trace is `0` (`Game.jacobian_fieldLog` of
`Hamiltonian.lean`). -/
theorem fderiv_fieldLog_eq_jacLog (G : Game) (z : ℝ × ℝ) :
    HasFDerivAt G.fieldLog (fderiv ℝ G.fieldLog z) z ∧
      LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (fderiv ℝ G.fieldLog z).toLinearMap = jacLog G z ∧
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ G.fieldLog z).toLinearMap = 0 := by
  obtain ⟨v, w⟩ := z
  obtain ⟨h1, h2, h3⟩ := G.jacobian_fieldLog v w
  exact ⟨h1, by rw [h2]; rfl, h3⟩

/-- **Appendix A, Part II, Step 2**, the same for the linear field `𝒳_Lin`: the matrix of its
Fréchet derivative is `jacLin G z` and its trace is `0` (`Game.jacobian_fieldLin`). -/
theorem fderiv_fieldLin_eq_jacLin (G : Game) (z : ℝ × ℝ) :
    HasFDerivAt G.fieldLin (fderiv ℝ G.fieldLin z) z ∧
      LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (fderiv ℝ G.fieldLin z).toLinearMap = jacLin G z ∧
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ G.fieldLin z).toLinearMap = 0 := by
  obtain ⟨v, w⟩ := z
  obtain ⟨h1, h2, h3⟩ := G.jacobian_fieldLin v w
  exact ⟨h1, by rw [h2]; rfl, h3⟩

/-- Appendix A, Part II, Step 3: "Because `Δ₀` and `Δ₁` have opposite signs, the two
derivatives share the same sign. Therefore, the sign of `det(J)` matches between the two
models". For a game whose two agents both have `Δ₀ Δ₁ < 0`, the Jacobian determinants of the
two fields have the same strict sign at every pair of points `z`, `z'`, in particular at the two
interior rest points. -/
theorem det_jacLog_mul_det_jacLin_pos (G : Game) (hA : G.A.Δ₀ * G.A.Δ₁ < 0)
    (hB : G.B.Δ₀ * G.B.Δ₁ < 0) (z z' : ℝ × ℝ) :
    0 < (jacLog G z).det * (jacLin G z').det := by
  rw [jacLog, jacLin, det_jac, det_jac]
  have h1 := dLog_mul_dLin_pos hA z.2 z'.2
  have h2 := dLog_mul_dLin_pos hB z.1 z'.1
  have := mul_pos h1 h2
  linarith [show -(dLog G.A.Δ₀ G.A.Δ₁ z.2 * dLog G.B.Δ₀ G.B.Δ₁ z.1) *
      -(dLin G.A.Δ₀ G.A.Δ₁ z'.2 * dLin G.B.Δ₀ G.B.Δ₁ z'.1) =
      dLog G.A.Δ₀ G.A.Δ₁ z.2 * dLin G.A.Δ₀ G.A.Δ₁ z'.2 *
        (dLog G.B.Δ₀ G.B.Δ₁ z.1 * dLin G.B.Δ₀ G.B.Δ₁ z'.1) by ring]

/-! ## Step 4: the conserved quantities -/

/-- Step 4: along any solution of an orthogonally decoupled system `v̇ = a(w)`, `ẇ = b(v)`, the
function `H = G_a(w) - G_b(v)` is constant, for any antiderivatives `G_a` of `a` and `G_b` of `b`
("`Ḣ = g_A'(w) ẇ - g_B'(v) v̇ = v̇ ẇ - ẇ v̇ = 0`"). -/
theorem conserved_decoupled {a b Ga Gb : ℝ → ℝ} (hGa : ∀ w, HasDerivAt Ga (a w) w)
    (hGb : ∀ v, HasDerivAt Gb (b v) v) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (decoupled a b (γ t)) t) (t s : ℝ) :
    Ga (γ t).2 - Gb (γ t).1 = Ga (γ s).2 - Gb (γ s).1 := by
  have hd : ∀ t, HasDerivAt (fun t => Ga (γ t).2 - Gb (γ t).1) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t => (γ t).1) (a (γ t).2) t := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
      simpa [Function.comp_def, decoupled] using this
    have h2 : HasDerivAt (fun t => (γ t).2) (b (γ t).1) t := by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
      simpa [Function.comp_def, decoupled] using this
    have := ((hGa _).comp t h2).sub ((hGb _).comp t h1)
    rw [show a (γ t).2 * b (γ t).1 - b (γ t).1 * a (γ t).2 = 0 by ring] at this
    exact this
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t s

/-- Appendix A, Part II, Step 4: "Along any trajectory, `Ḣ = g_A'(w) ẇ - g_B'(v) v̇ =
v̇ ẇ - ẇ v̇ = 0`, so `H` is conserved": `H = g_A(w) - g_B(v)` is constant along the log-linear
flow of the field (`IsPhaseFlow`), for any antiderivatives `g_A`, `g_B` of the log-linear
velocities. -/
theorem conserved_fieldLog (G : Game) {gA gB : ℝ → ℝ}
    (hgA : ∀ w, HasDerivAt gA (vLog G.A.Δ₀ G.A.Δ₁ w) w)
    (hgB : ∀ v, HasDerivAt gB (vLog G.B.Δ₀ G.B.Δ₁ v) v) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) (t : ℝ) :
    gA (φ z t).2 - gB (φ z t).1 = gA z.2 - gB z.1 := by
  have := conserved_decoupled hgA hgB (γ := φ z) (fun t => (hφ z).2 t) t 0
  rwa [(hφ z).1] at this

/-- Appendix A, Part II, Step 4: "`H_Lin = h_A(w) - h_B(v)` conserved by the same
computation", for any antiderivatives `h_A`, `h_B` of the linear velocities. -/
theorem conserved_fieldLin (G : Game) {hA hB : ℝ → ℝ}
    (hhA : ∀ w, HasDerivAt hA (vLin G.A.Δ₀ G.A.Δ₁ w) w)
    (hhB : ∀ v, HasDerivAt hB (vLin G.B.Δ₀ G.B.Δ₁ v) v) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) (t : ℝ) :
    hA (φ z t).2 - hB (φ z t).1 = hA z.2 - hB z.1 := by
  have := conserved_decoupled hhA hhB (γ := φ z) (fun t => (hφ z).2 t) t 0
  rwa [(hφ z).1] at this

/-- The antiderivative `g(w) = ∫₀^w v̇_Log` (so the hypotheses on antiderivatives below are not
vacuous). -/
noncomputable def gLog (Δ₀ Δ₁ w : ℝ) : ℝ := ∫ x in (0 : ℝ)..w, vLog Δ₀ Δ₁ x

/-- The antiderivative `h(w) = ∫₀^w v̇_Lin`. -/
noncomputable def hLin (Δ₀ Δ₁ w : ℝ) : ℝ := ∫ x in (0 : ℝ)..w, vLin Δ₀ Δ₁ x

lemma hasDerivAt_gLog (Δ₀ Δ₁ w : ℝ) : HasDerivAt (gLog Δ₀ Δ₁) (vLog Δ₀ Δ₁ w) w :=
  ((continuous_vLog Δ₀ Δ₁).integral_hasStrictDerivAt 0 w).hasDerivAt

lemma hasDerivAt_hLin (Δ₀ Δ₁ w : ℝ) : HasDerivAt (hLin Δ₀ Δ₁) (vLin Δ₀ Δ₁ w) w :=
  ((continuous_vLin Δ₀ Δ₁).integral_hasStrictDerivAt 0 w).hasDerivAt

/-- Step 4: `g_A''(w) = Δ₁ y₁ - Δ₀ y₂` for any antiderivative `g_A` of `v̇_Log`. -/
theorem hasDerivAt_deriv_gLog {Δ₀ Δ₁ : ℝ} {g : ℝ → ℝ} (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w)
    (w : ℝ) : HasDerivAt (deriv g) (Δ₁ * Real.sigmoid w - Δ₀ * (1 - Real.sigmoid w)) w := by
  rw [show deriv g = vLog Δ₀ Δ₁ from funext fun x => (hg x).deriv]
  exact hasDerivAt_vLog Δ₀ Δ₁ w

/-- Step 4: `h_A''(w) = (Δ₁ - Δ₀) y₁ y₂` for any antiderivative `h_A` of `v̇_Lin`. -/
theorem hasDerivAt_deriv_hLin {Δ₀ Δ₁ : ℝ} {g : ℝ → ℝ} (hg : ∀ w, HasDerivAt g (vLin Δ₀ Δ₁ w) w)
    (w : ℝ) :
    HasDerivAt (deriv g) ((Δ₁ - Δ₀) * (Real.sigmoid w * (1 - Real.sigmoid w))) w := by
  rw [show deriv g = vLin Δ₀ Δ₁ from funext fun x => (hg x).deriv]
  exact hasDerivAt_vLin Δ₀ Δ₁ w

lemma continuous_of_hasDerivAt {g g' : ℝ → ℝ} (hg : ∀ w, HasDerivAt g (g' w) w) :
    Continuous g :=
  continuous_iff_continuousAt.mpr fun w => (hg w).continuousAt

/-- Appendix A, Part II, Step 4: "Because `Δ₀ᴬ Δ₁ᴬ < 0`, this expression has a constant
sign: `g_A` is strictly convex for a coordination-type agent (`Δ₀ᴬ < 0 < Δ₁ᴬ`) and strictly
concave for an anti-coordination type", for every antiderivative `g_A` of `v̇_Log`. -/
theorem strictConvexOn_gLog {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) : StrictConvexOn ℝ univ g := by
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_of_hasDerivAt hg) ?_
  rw [show deriv g = vLog Δ₀ Δ₁ from funext fun x => (hg x).deriv]
  exact vLog_strictMono h0 h1

/-- Appendix A, Part II, Step 4: for the anti-coordination type `Δ₁ < 0 < Δ₀` every
antiderivative `g_A` of `v̇_Log` is strictly concave. -/
theorem strictConcaveOn_gLog {Δ₀ Δ₁ : ℝ} (h0 : 0 < Δ₀) (h1 : Δ₁ < 0) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) : StrictConcaveOn ℝ univ g := by
  refine StrictAnti.strictConcaveOn_univ_of_deriv (continuous_of_hasDerivAt hg) ?_
  rw [show deriv g = vLog Δ₀ Δ₁ from funext fun x => (hg x).deriv]
  exact vLog_strictAnti h0 h1

/-- Appendix A, Part II, Step 4: "`h_A''(w) = (Δ₁ᴬ - Δ₀ᴬ) y₁ y₂` carries the same constant
sign as `g_A''` on `ℰ` ... so `h_A` is likewise strictly convex (or concave)": the coordination
type. -/
theorem strictConvexOn_hLin {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLin Δ₀ Δ₁ w) w) : StrictConvexOn ℝ univ g := by
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_of_hasDerivAt hg) ?_
  rw [show deriv g = vLin Δ₀ Δ₁ from funext fun x => (hg x).deriv]
  exact vLin_strictMono h0 h1

/-- Appendix A, Part II, Step 4: `h_A` is strictly concave for the anti-coordination type. -/
theorem strictConcaveOn_hLin {Δ₀ Δ₁ : ℝ} (h0 : 0 < Δ₀) (h1 : Δ₁ < 0) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLin Δ₀ Δ₁ w) w) : StrictConcaveOn ℝ univ g := by
  refine StrictAnti.strictConcaveOn_univ_of_deriv (continuous_of_hasDerivAt hg) ?_
  rw [show deriv g = vLin Δ₀ Δ₁ from funext fun x => (hg x).deriv]
  exact vLin_strictAnti h0 h1

/-- A function whose derivative is within `K` of `a w` on `[0, ∞)` satisfies
`F w / w² → a / 2`. -/
lemma tendsto_div_sq_atTop {F F' : ℝ → ℝ} {a K : ℝ} (hF : ∀ w, HasDerivAt F (F' w) w)
    (hK : ∀ w, 0 ≤ w → |F' w - a * w| ≤ K) :
    Tendsto (fun w => F w / w ^ 2) atTop (𝓝 (a / 2)) := by
  set E : ℝ → ℝ := fun w => F w - a / 2 * w ^ 2 with hE
  have hEd : ∀ w, HasDerivAt E (F' w - a * w) w := by
    intro w
    have := (hF w).sub ((hasDerivAt_pow 2 w).const_mul (a / 2))
    convert this using 1; push_cast; ring
  have hup := Asymp.le_add_mul_of_deriv_le (a := 0) (c := K) (fun t _ => hEd t)
    (fun t ht => (abs_le.mp (hK t ht)).2)
  have hlo := Asymp.add_mul_le_of_le_deriv (a := 0) (c := -K) (fun t _ => hEd t)
    (fun t ht => by linarith [(abs_le.mp (hK t ht)).1])
  have hEb : ∀ᶠ w in atTop, |F w / w - a / 2 * w| ≤ K + |F 0| := by
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hw0 : 0 < w := by linarith
    have e : F w / w - a / 2 * w = E w / w := by rw [hE]; field_simp
    rw [e, abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
    have h1 := hup w hw0.le
    have h2 := hlo w hw0.le
    have hE0 : E 0 = F 0 := by simp [hE]
    rw [hE0] at h1 h2
    have hF0 := abs_le.mp (le_refl |F 0|)
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg (F 0), le_abs_self (F 0), neg_abs_le (F 0)]
  have := tendsto_div_atTop_of_abs_sub_le hEb
  refine this.congr fun w => ?_
  rw [div_div, sq]

/-- Step 4: "`g_A(w) ∼ ½ Δ₁ w²` as `w → +∞`", as the limit `g_A(w)/w² → Δ₁/2`, for every
antiderivative `g_A` of `v̇_Log`. -/
theorem tendsto_gLog_div_sq_atTop {Δ₀ Δ₁ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) :
    Tendsto (fun w => g w / w ^ 2) atTop (𝓝 (Δ₁ / 2)) :=
  tendsto_div_sq_atTop hg fun _ hw => abs_vLog_sub_le hw

/-- Step 4: "`g_A(w) ∼ -½ Δ₀ w²` as `w → -∞`", as the limit `g_A(w)/w² → -Δ₀/2`. -/
theorem tendsto_gLog_div_sq_atBot {Δ₀ Δ₁ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) :
    Tendsto (fun w => g w / w ^ 2) atBot (𝓝 (-Δ₀ / 2)) := by
  have h := tendsto_div_sq_atTop (F := fun s => g (-s)) (F' := fun s => -vLog Δ₀ Δ₁ (-s))
    (a := -Δ₀) (K := |Δ₀ + Δ₁| * Real.log 2)
    (fun s => by
      have := (hg (-s)).comp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using this)
    (fun s hs => by
      have := abs_vLog_add_le (Δ₀ := Δ₀) (Δ₁ := Δ₁) (w := -s) (by linarith)
      rw [← abs_neg] at this
      convert this using 2; ring)
  refine (Asymp.tendsto_comp_neg_atTop_iff (f := fun w => g w / w ^ 2)).mp ?_
  refine h.congr fun s => ?_
  simp

/-- Step 4: `v̇_Log ∼ Δ₁ w` as `w → +∞` (asymptotic equivalence, for `Δ₁ ≠ 0`). -/
theorem isEquivalent_vLog_atTop {Δ₀ Δ₁ : ℝ} (hΔ : Δ₁ ≠ 0) :
    Asymptotics.IsEquivalent atTop (vLog Δ₀ Δ₁) (fun w => Δ₁ * w) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have := (tendsto_vLog_div_atTop Δ₀ Δ₁).div_const Δ₁
  rw [div_self hΔ] at this
  refine this.congr fun w => ?_
  simp only [Pi.div_apply]
  rw [mul_comm Δ₁ w, div_mul_eq_div_div]

/-- Step 4: `v̇_Log ∼ -Δ₀ w` as `w → -∞` (asymptotic equivalence, for `Δ₀ ≠ 0`). -/
theorem isEquivalent_vLog_atBot {Δ₀ Δ₁ : ℝ} (hΔ : Δ₀ ≠ 0) :
    Asymptotics.IsEquivalent atBot (vLog Δ₀ Δ₁) (fun w => -Δ₀ * w) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have := (tendsto_vLog_div_atBot Δ₀ Δ₁).div_const (-Δ₀)
  rw [div_self (neg_ne_zero.mpr hΔ)] at this
  refine this.congr fun w => ?_
  simp only [Pi.div_apply]
  rw [mul_comm (-Δ₀) w, div_mul_eq_div_div]

/-- Step 4: `g_A(w) ∼ ½ Δ₁ w²` as `w → +∞` (asymptotic equivalence, for `Δ₁ ≠ 0`). -/
theorem isEquivalent_gLog_atTop {Δ₀ Δ₁ : ℝ} (hΔ : Δ₁ ≠ 0) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) :
    Asymptotics.IsEquivalent atTop g (fun w => Δ₁ / 2 * w ^ 2) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have := (tendsto_gLog_div_sq_atTop hg).div_const (Δ₁ / 2)
  rw [div_self (div_ne_zero hΔ two_ne_zero)] at this
  refine this.congr fun w => ?_
  simp only [Pi.div_apply]
  rw [mul_comm (Δ₁ / 2) (w ^ 2), div_mul_eq_div_div]

/-- Step 4: `g_A(w) ∼ -½ Δ₀ w²` as `w → -∞` (asymptotic equivalence, for `Δ₀ ≠ 0`). -/
theorem isEquivalent_gLog_atBot {Δ₀ Δ₁ : ℝ} (hΔ : Δ₀ ≠ 0) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) :
    Asymptotics.IsEquivalent atBot g (fun w => -Δ₀ / 2 * w ^ 2) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have := (tendsto_gLog_div_sq_atBot hg).div_const (-Δ₀ / 2)
  rw [div_self (div_ne_zero (neg_ne_zero.mpr hΔ) two_ne_zero)] at this
  refine this.congr fun w => ?_
  simp only [Pi.div_apply]
  rw [mul_comm (-Δ₀ / 2) (w ^ 2), div_mul_eq_div_div]

/-! ## Step 4: coercivity, energies measured from the rest point -/

/-- Step 4, coercivity: `typeSign(Δ₁) · g_A → +∞` as `w → +∞` (for the coordination type
`g_A → +∞`, for the anti-coordination type `g_A → -∞`). -/
theorem tendsto_typeSign_mul_gLog_atTop {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) :
    Tendsto (fun w => typeSign Δ₁ * g w) atTop atTop := by
  obtain ⟨c, hc⟩ := exists_vLog_zero h
  exact EnergyMap.tendsto_atTop_of_hasDerivAt (regular_sLog h hc) fun w => (hg w).const_mul _

/-- Step 4, coercivity: `typeSign(Δ₁) · g_A → +∞` as `w → -∞`. -/
theorem tendsto_typeSign_mul_gLog_atBot {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) :
    Tendsto (fun w => typeSign Δ₁ * g w) atBot atTop := by
  obtain ⟨c, hc⟩ := exists_vLog_zero h
  exact EnergyMap.tendsto_atBot_of_hasDerivAt (regular_sLog h hc) fun w => (hg w).const_mul _

/-- Step 4, coercivity of `h_A`: `typeSign(Δ₁) · h_A → +∞` as `w → +∞`. -/
theorem tendsto_typeSign_mul_hLin_atTop {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLin Δ₀ Δ₁ w) w) :
    Tendsto (fun w => typeSign Δ₁ * g w) atTop atTop := by
  obtain ⟨c, hc⟩ := exists_vLin_zero h
  exact EnergyMap.tendsto_atTop_of_hasDerivAt (regular_sLin h hc) fun w => (hg w).const_mul _

/-- Step 4, coercivity of `h_A`: `typeSign(Δ₁) · h_A → +∞` as `w → -∞`. -/
theorem tendsto_typeSign_mul_hLin_atBot {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLin Δ₀ Δ₁ w) w) :
    Tendsto (fun w => typeSign Δ₁ * g w) atBot atTop := by
  obtain ⟨c, hc⟩ := exists_vLin_zero h
  exact EnergyMap.tendsto_atBot_of_hasDerivAt (regular_sLin h hc) fun w => (hg w).const_mul _

lemma typeSign_of_pos {Δ₁ : ℝ} (h : 0 < Δ₁) : typeSign Δ₁ = 1 := ite_eq_left h

lemma typeSign_of_neg {Δ₁ : ℝ} (h : Δ₁ < 0) : typeSign Δ₁ = -1 := ite_eq_right (not_lt.mpr h.le)

/-- Appendix A, Part II, Step 4: "Moreover `g_A` is coercive": for the coordination type every
antiderivative `g_A` of `v̇_Log` tends to `+∞` at both ends. -/
theorem tendsto_gLog_of_coord {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) :
    Tendsto g atTop atTop ∧ Tendsto g atBot atTop := by
  have h : Δ₀ * Δ₁ < 0 := mul_neg_of_neg_of_pos h0 h1
  have t1 := tendsto_typeSign_mul_gLog_atTop h hg
  have t2 := tendsto_typeSign_mul_gLog_atBot h hg
  simp only [typeSign_of_pos h1, one_mul] at t1 t2
  exact ⟨t1, t2⟩

/-- Appendix A, Part II, Step 4: "`h_A` is likewise ... coercive": for the coordination type
every antiderivative `h_A` of `v̇_Lin` tends to `+∞` at both ends. -/
theorem tendsto_hLin_of_coord {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : 0 < Δ₁) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLin Δ₀ Δ₁ w) w) :
    Tendsto g atTop atTop ∧ Tendsto g atBot atTop := by
  have h : Δ₀ * Δ₁ < 0 := mul_neg_of_neg_of_pos h0 h1
  have t1 := tendsto_typeSign_mul_hLin_atTop h hg
  have t2 := tendsto_typeSign_mul_hLin_atBot h hg
  simp only [typeSign_of_pos h1, one_mul] at t1 t2
  exact ⟨t1, t2⟩

/-- Step 4, anti-coordination type: every antiderivative `g_A` of `v̇_Log` tends to `-∞` at both
ends. -/
theorem tendsto_gLog_of_anti {Δ₀ Δ₁ : ℝ} (h0 : 0 < Δ₀) (h1 : Δ₁ < 0) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) :
    Tendsto g atTop atBot ∧ Tendsto g atBot atBot := by
  have h : Δ₀ * Δ₁ < 0 := mul_neg_of_pos_of_neg h0 h1
  have t1 := tendsto_typeSign_mul_gLog_atTop h hg
  have t2 := tendsto_typeSign_mul_gLog_atBot h hg
  simp only [typeSign_of_neg h1, neg_one_mul] at t1 t2
  exact ⟨tendsto_neg_atTop_iff.mp t1, tendsto_neg_atTop_iff.mp t2⟩

/-- Step 4, anti-coordination type: every antiderivative `h_A` of `v̇_Lin` tends to `-∞` at both
ends. -/
theorem tendsto_hLin_of_anti {Δ₀ Δ₁ : ℝ} (h0 : 0 < Δ₀) (h1 : Δ₁ < 0) {g : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLin Δ₀ Δ₁ w) w) :
    Tendsto g atTop atBot ∧ Tendsto g atBot atBot := by
  have h : Δ₀ * Δ₁ < 0 := mul_neg_of_pos_of_neg h0 h1
  have t1 := tendsto_typeSign_mul_hLin_atTop h hg
  have t2 := tendsto_typeSign_mul_hLin_atBot h hg
  simp only [typeSign_of_neg h1, neg_one_mul] at t1 t2
  exact ⟨tendsto_neg_atTop_iff.mp t1, tendsto_neg_atTop_iff.mp t2⟩

/-- The signed energy measured from the rest point is the energy of `EnergyMap`. -/
lemma typeSign_mul_sub_eq_energy {f g : ℝ → ℝ} {s c d : ℝ}
    (hreg : EnergyMap.Regular (fun w => s * f w) c d) (hg : ∀ w, HasDerivAt g (f w) w)
    (w : ℝ) : s * (g w - g c) = EnergyMap.energy (fun w => s * f w) c w := by
  rw [EnergyMap.energy_eq_sub hreg (G := fun x => s * g x) (fun x => (hg x).const_mul s) w]
  ring

lemma abs_sub_eq_energy {f g : ℝ → ℝ} {s c d : ℝ} (hs : |s| = 1)
    (hreg : EnergyMap.Regular (fun w => s * f w) c d) (hg : ∀ w, HasDerivAt g (f w) w)
    (w : ℝ) : |g w - g c| = EnergyMap.energy (fun w => s * f w) c w := by
  rw [← abs_of_nonneg (EnergyMap.energy_nonneg hreg w), ← typeSign_mul_sub_eq_energy hreg hg w,
    abs_mul, hs, one_mul]

lemma strictConvexOn_energy {b : ℝ → ℝ} {c d : ℝ} (h : EnergyMap.Regular b c d) :
    StrictConvexOn ℝ univ (EnergyMap.energy b c) := by
  refine StrictMono.strictConvexOn_univ_of_deriv (EnergyMap.continuous_energy h.continuous) ?_
  rw [show deriv (EnergyMap.energy b c) = b from
    funext fun x => (EnergyMap.hasDerivAt_energy h.continuous x).deriv]
  exact h.strictMono

/-- Step 5: the energy coordinate `q(w) = |g(w) - g(w*)|` "is continuous, vanishes only at the
corresponding equilibrium coordinate, is strictly monotone on each side of it, and diverges at
`±∞`" (abstract form). -/
theorem absEnergy_props {f g : ℝ → ℝ} {s c d : ℝ} (hs : |s| = 1)
    (hreg : EnergyMap.Regular (fun w => s * f w) c d) (hg : ∀ w, HasDerivAt g (f w) w) :
    Continuous (fun w => |g w - g c|) ∧ (∀ w, |g w - g c| = 0 ↔ w = c) ∧
      StrictAntiOn (fun w => |g w - g c|) (Iic c) ∧
      StrictMonoOn (fun w => |g w - g c|) (Ici c) ∧
      Tendsto (fun w => |g w - g c|) atTop atTop ∧
      Tendsto (fun w => |g w - g c|) atBot atTop := by
  have e : (fun w => |g w - g c|) = EnergyMap.energy (fun w => s * f w) c :=
    funext (abs_sub_eq_energy hs hreg hg)
  have hz : ∀ w, |g w - g c| = 0 ↔ w = c := by
    intro w
    rw [abs_sub_eq_energy hs hreg hg w]
    refine ⟨fun hw => ?_, ?_⟩
    · by_contra hne
      exact (EnergyMap.energy_pos hreg hne).ne' hw
    · rintro rfl; exact EnergyMap.energy_self
  rw [e]
  exact ⟨EnergyMap.continuous_energy hreg.continuous, hz,
    EnergyMap.energy_strictAntiOn hreg, EnergyMap.energy_strictMonoOn hreg,
    EnergyMap.tendsto_energy_atTop hreg, EnergyMap.tendsto_energy_atBot hreg⟩

/-- Step 5 for the log-linear model: the properties of `q_Log(w) = |g_A(w) - g_A(w*_Log)|`. -/
theorem absEnergy_props_log {Δ₀ Δ₁ c : ℝ} (h : Δ₀ * Δ₁ < 0) (hc : vLog Δ₀ Δ₁ c = 0)
    {g : ℝ → ℝ} (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) :
    Continuous (fun w => |g w - g c|) ∧ (∀ w, |g w - g c| = 0 ↔ w = c) ∧
      StrictAntiOn (fun w => |g w - g c|) (Iic c) ∧
      StrictMonoOn (fun w => |g w - g c|) (Ici c) ∧
      Tendsto (fun w => |g w - g c|) atTop atTop ∧
      Tendsto (fun w => |g w - g c|) atBot atTop :=
  absEnergy_props (abs_typeSign Δ₁) (regular_sLog h hc) hg

/-- Step 5 for the linear model: the properties of `q_Lin(w) = |h_A(w) - h_A(w*_Lin)|`. -/
theorem absEnergy_props_lin {Δ₀ Δ₁ c : ℝ} (h : Δ₀ * Δ₁ < 0) (hc : vLin Δ₀ Δ₁ c = 0)
    {g : ℝ → ℝ} (hg : ∀ w, HasDerivAt g (vLin Δ₀ Δ₁ w) w) :
    Continuous (fun w => |g w - g c|) ∧ (∀ w, |g w - g c| = 0 ↔ w = c) ∧
      StrictAntiOn (fun w => |g w - g c|) (Iic c) ∧
      StrictMonoOn (fun w => |g w - g c|) (Ici c) ∧
      Tendsto (fun w => |g w - g c|) atTop atTop ∧
      Tendsto (fun w => |g w - g c|) atBot atTop :=
  absEnergy_props (abs_typeSign Δ₁) (regular_sLin h hc) hg

/-- Step 5: "as `w → w*_Log` numerator and denominator both vanish like the square root of the
common energy `q`": `|g_A'(w)| / √(q_Log(w)) → √(2 |g_A''(w*_Log)|)`. -/
theorem tendsto_abs_vLog_div_sqrt {Δ₀ Δ₁ c : ℝ} (h : Δ₀ * Δ₁ < 0) (hc : vLog Δ₀ Δ₁ c = 0)
    {g : ℝ → ℝ} (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) :
    Tendsto (fun w => |vLog Δ₀ Δ₁ w| / Real.sqrt |g w - g c|) (𝓝[≠] c)
      (𝓝 (Real.sqrt (2 * |dLog Δ₀ Δ₁ c|))) := by
  have hreg := regular_sLog h hc
  have t := EnergyMap.tendsto_abs_div_sqrt_energy hreg
  have habs : ∀ x, |typeSign Δ₁ * x| = |x| := fun x => by
    rw [abs_mul, abs_typeSign, one_mul]
  rw [← habs (dLog Δ₀ Δ₁ c), abs_of_pos (typeSign_mul_dLog_pos h c)]
  refine t.congr fun w => ?_
  rw [abs_sub_eq_energy (abs_typeSign Δ₁) hreg hg w, habs]

/-- Step 5, the same for the linear model: `|h_A'(w̃)| / √(q_Lin(w̃)) → √(2 |h_A''(w*_Lin)|)`. -/
theorem tendsto_abs_vLin_div_sqrt {Δ₀ Δ₁ c : ℝ} (h : Δ₀ * Δ₁ < 0) (hc : vLin Δ₀ Δ₁ c = 0)
    {g : ℝ → ℝ} (hg : ∀ w, HasDerivAt g (vLin Δ₀ Δ₁ w) w) :
    Tendsto (fun w => |vLin Δ₀ Δ₁ w| / Real.sqrt |g w - g c|) (𝓝[≠] c)
      (𝓝 (Real.sqrt (2 * |dLin Δ₀ Δ₁ c|))) := by
  have hreg := regular_sLin h hc
  have t := EnergyMap.tendsto_abs_div_sqrt_energy hreg
  have habs : ∀ x, |typeSign Δ₁ * x| = |x| := fun x => by
    rw [abs_mul, abs_typeSign, one_mul]
  rw [← habs (dLin Δ₀ Δ₁ c), abs_of_pos (typeSign_mul_dLin_pos h c)]
  refine t.congr fun w => ?_
  rw [abs_sub_eq_energy (abs_typeSign Δ₁) hreg hg w, habs]

/-! ## Step 4: the centre and saddle cases -/

lemma fieldLog_eq_zero_iff (G : Game) (z : ℝ × ℝ) :
    G.fieldLog z = 0 ↔ vLog G.B.Δ₀ G.B.Δ₁ z.1 = 0 ∧ vLog G.A.Δ₀ G.A.Δ₁ z.2 = 0 := by
  simp only [Game.fieldLog, decoupled, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  tauto

lemma fieldLin_eq_zero_iff (G : Game) (z : ℝ × ℝ) :
    G.fieldLin z = 0 ↔ vLin G.B.Δ₀ G.B.Δ₁ z.1 = 0 ∧ vLin G.A.Δ₀ G.A.Δ₁ z.2 = 0 := by
  simp only [Game.fieldLin, decoupled, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  tauto

/-- A sum of strictly convex functions of separate variables is strictly convex on `ℝ²`. -/
lemma strictConvexOn_sum {f₁ f₂ : ℝ → ℝ} (h₁ : StrictConvexOn ℝ univ f₁)
    (h₂ : StrictConvexOn ℝ univ f₂) : StrictConvexOn ℝ univ (fun z : ℝ × ℝ => f₁ z.2 + f₂ z.1) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  by_cases h1 : x.1 = y.1
  · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
    have s1 := h₁.2 (mem_univ x.2) (mem_univ y.2) h2 ha hb hab
    have s2 := h₂.convexOn.2 (mem_univ x.1) (mem_univ y.1) ha.le hb.le hab
    simp only [smul_eq_mul] at s1 s2
    linarith
  · have s1 := h₁.convexOn.2 (mem_univ x.2) (mem_univ y.2) ha.le hb.le hab
    have s2 := h₂.2 (mem_univ x.1) (mem_univ y.1) h1 ha hb hab
    simp only [smul_eq_mul] at s1 s2
    linarith

/-- A sum of non-negative coercive functions of separate variables is coercive on `ℝ²`. -/
lemma tendsto_cocompact_sum {f₁ f₂ : ℝ → ℝ} (n₁ : ∀ x, 0 ≤ f₁ x) (n₂ : ∀ x, 0 ≤ f₂ x)
    (t₁ : Tendsto f₁ atTop atTop) (b₁ : Tendsto f₁ atBot atTop)
    (t₂ : Tendsto f₂ atTop atTop) (b₂ : Tendsto f₂ atBot atTop) :
    Tendsto (fun z : ℝ × ℝ => f₁ z.2 + f₂ z.1) (cocompact (ℝ × ℝ)) atTop := by
  have c₁ : Tendsto f₁ (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]; exact b₁.sup t₁
  have c₂ : Tendsto f₂ (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]; exact b₂.sup t₂
  rw [← Filter.coprod_cocompact]
  refine Tendsto.sup ?_ ?_
  · exact tendsto_atTop_add_left_of_le _ 0 (fun z => n₁ z.2) (c₂.comp tendsto_comap)
  · exact tendsto_atTop_add_right_of_le _ 0 (c₁.comp tendsto_comap) (fun z => n₂ z.1)

/-- A continuous coercive function on `ℝ²` has compact sublevel sets. -/
lemma isCompact_sublevel {F : ℝ × ℝ → ℝ} (hc : Continuous F)
    (ht : Tendsto F (cocompact (ℝ × ℝ)) atTop) (c : ℝ) : IsCompact {z | F z ≤ c} := by
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp (ht.eventually (eventually_gt_atTop c))
  refine hK.of_isClosed_subset (isClosed_le hc continuous_const) fun z hz => ?_
  by_contra hzK
  have hz' : F z ≤ c := hz
  have hlt : c < F z := hKs hzK
  linarith

lemma typeSign_eq_neg_of_mul_neg {x y : ℝ} (h : x * y < 0) : typeSign y = -typeSign x := by
  rcases mul_neg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [typeSign_of_pos hx, typeSign_of_neg hy]
  · rw [typeSign_of_neg hx, typeSign_of_pos hy, neg_neg]

lemma typeSign_eq_of_mul_pos {x y : ℝ} (h : 0 < x * y) : typeSign y = typeSign x := by
  rcases mul_pos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [typeSign_of_pos hx, typeSign_of_pos hy]
  · rw [typeSign_of_neg hx, typeSign_of_neg hy]

/-- Step 4, partial derivatives of `H(v, w) = g_A(w) - g_B(v)`: `∂H/∂v = -ẇ_Log(v)` and
`∂H/∂w = v̇_Log(w)`, so the critical points of `H` are the rest points of the log-linear field. -/
theorem hasDerivAt_ham (G : Game) {gA gB : ℝ → ℝ}
    (hgA : ∀ w, HasDerivAt gA (vLog G.A.Δ₀ G.A.Δ₁ w) w)
    (hgB : ∀ v, HasDerivAt gB (vLog G.B.Δ₀ G.B.Δ₁ v) v) (v w : ℝ) :
    HasDerivAt (fun v' => gA w - gB v') (-vLog G.B.Δ₀ G.B.Δ₁ v) v ∧
      HasDerivAt (fun w' => gA w' - gB v) (vLog G.A.Δ₀ G.A.Δ₁ w) w := by
  refine ⟨?_, ?_⟩
  · simpa using (hgB v).const_sub (gA w)
  · simpa using (hgA w).sub_const (gB v)

/-! DEVIATION: in `centre_case` "up to overall sign" is made explicit as the factor
`typeSign(Δ₁ᴬ)`, and "unique critical point" is stated as: the rest point is the only zero of the
log-linear field (equivalently of the gradient of `H`, by `hasDerivAt_ham`) and the strict global
minimum. Not formalised: "every level set above the minimum is a simple closed convex curve
encircling it", "Orbits coincide with these level curves, so the flow is a global centre with no
limit cycles" (compactness and convexity of the sublevel sets are proved instead); in
`saddle_case`, the four separatrix branches as curves and as orbits, and their corners (only
"exactly two points, one on each side of `w*`" is proved). Step 4 says "Two global orbit
structures follow, identically in both models": `centre_case` and `saddle_case` are for the
log-linear model, `centre_case_lin` and `saddle_case_lin` the same statements for the linear
model (`H_Lin = h_A(w) - h_B(v)`), with the same omissions. -/

/-- Appendix A, Part II, Step 4, *Mixed coordination types (centre)*, log-linear model: "If `g_A`
is strictly convex and `g_B` strictly concave (or vice versa), then `H = g_A(w) + (-g_B)(v)` is,
up to overall sign, a sum of strictly convex coercive functions of separate variables: it is
strictly convex and coercive with the interior equilibrium of Step 1 as its unique critical
point". The linear model is `centre_case_lin`.

Formalised for `s · H` with `s = typeSign(Δ₁ᴬ)`: strictly convex on `ℝ²`, coercive (`→ +∞`
along the cocompact filter), the rest point `z*` is the strict global minimum and the only zero
of the gradient (`hasDerivAt_ham`: the gradient vanishes exactly at the rest points of the
field), and the sublevel sets are compact and convex. -/
theorem centre_case (G : Game) (hA : G.A.Δ₀ * G.A.Δ₁ < 0) (hB : G.B.Δ₀ * G.B.Δ₁ < 0)
    (hmix : G.A.Δ₁ * G.B.Δ₁ < 0) {gA gB : ℝ → ℝ}
    (hgA : ∀ w, HasDerivAt gA (vLog G.A.Δ₀ G.A.Δ₁ w) w)
    (hgB : ∀ v, HasDerivAt gB (vLog G.B.Δ₀ G.B.Δ₁ v) v) {zs : ℝ × ℝ}
    (hzs : G.fieldLog zs = 0) :
    StrictConvexOn ℝ univ (fun z : ℝ × ℝ => typeSign G.A.Δ₁ * (gA z.2 - gB z.1)) ∧
      Tendsto (fun z : ℝ × ℝ => typeSign G.A.Δ₁ * (gA z.2 - gB z.1)) (cocompact (ℝ × ℝ))
        atTop ∧
      (∀ z, z ≠ zs →
        typeSign G.A.Δ₁ * (gA zs.2 - gB zs.1) < typeSign G.A.Δ₁ * (gA z.2 - gB z.1)) ∧
      (∀ z, G.fieldLog z = 0 ↔ z = zs) ∧
      ∀ c, IsCompact {z : ℝ × ℝ | typeSign G.A.Δ₁ * (gA z.2 - gB z.1) ≤ c} ∧
        Convex ℝ {z : ℝ × ℝ | typeSign G.A.Δ₁ * (gA z.2 - gB z.1) ≤ c} := by
  obtain ⟨hzB, hzA⟩ := (fieldLog_eq_zero_iff G zs).mp hzs
  have rA := regular_sLog hA hzA
  have rB := regular_sLog hB hzB
  have hsB : typeSign G.B.Δ₁ = -typeSign G.A.Δ₁ := typeSign_eq_neg_of_mul_neg hmix
  have eA := typeSign_mul_sub_eq_energy rA hgA
  have eB := typeSign_mul_sub_eq_energy rB hgB
  set EA := EnergyMap.energy (fun w => typeSign G.A.Δ₁ * vLog G.A.Δ₀ G.A.Δ₁ w) zs.2 with hEA
  set EB := EnergyMap.energy (fun w => typeSign G.B.Δ₁ * vLog G.B.Δ₀ G.B.Δ₁ w) zs.1 with hEB
  set s := typeSign G.A.Δ₁ with hs
  have key : (fun z : ℝ × ℝ => s * (gA z.2 - gB z.1)) =
      fun z => (EA z.2 + EB z.1) + s * (gA zs.2 - gB zs.1) := by
    funext z
    linear_combination eA z.2 + eB z.1 - (gB z.1 - gB zs.1) * hsB
  have hF : StrictConvexOn ℝ univ (fun z : ℝ × ℝ => EA z.2 + EB z.1) :=
    strictConvexOn_sum (strictConvexOn_energy rA) (strictConvexOn_energy rB)
  have hT : Tendsto (fun z : ℝ × ℝ => EA z.2 + EB z.1) (cocompact (ℝ × ℝ)) atTop :=
    tendsto_cocompact_sum (EnergyMap.energy_nonneg rA) (EnergyMap.energy_nonneg rB)
      (EnergyMap.tendsto_energy_atTop rA) (EnergyMap.tendsto_energy_atBot rA)
      (EnergyMap.tendsto_energy_atTop rB) (EnergyMap.tendsto_energy_atBot rB)
  have hconv : StrictConvexOn ℝ univ (fun z : ℝ × ℝ => s * (gA z.2 - gB z.1)) := by
    rw [key]; exact hF.add_const _
  have htend : Tendsto (fun z : ℝ × ℝ => s * (gA z.2 - gB z.1)) (cocompact (ℝ × ℝ)) atTop := by
    rw [key]; exact tendsto_atTop_add_const_right _ _ hT
  have hcont : Continuous (fun z : ℝ × ℝ => s * (gA z.2 - gB z.1)) :=
    continuous_const.mul (((continuous_of_hasDerivAt hgA).comp continuous_snd).sub
      ((continuous_of_hasDerivAt hgB).comp continuous_fst))
  refine ⟨hconv, htend, fun z hz => ?_, fun z => ?_, fun c => ⟨isCompact_sublevel hcont htend c,
    ?_⟩⟩
  · have : 0 < EA z.2 + EB z.1 := by
      by_cases h2 : z.2 = zs.2
      · have h1 : z.1 ≠ zs.1 := fun h1 => hz (Prod.ext h1 h2)
        linarith [EnergyMap.energy_pos rB h1, EnergyMap.energy_nonneg rA z.2]
      · linarith [EnergyMap.energy_pos rA h2, EnergyMap.energy_nonneg rB z.1]
    have k1 := congrFun key z
    linarith
  · rw [fieldLog_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext ((existsUnique_vLog_zero hB).unique h1 hzB)
        ((existsUnique_vLog_zero hA).unique h2 hzA)
    · rintro rfl; exact ⟨hzB, hzA⟩
  · have := hconv.convexOn.convex_le c
    simpa using this

/-- Appendix A, Part II, Step 4, *Matching coordination types (saddle)*, log-linear model: "for
each `v ≠ v*` the strictly convex, coercive function `w ↦ g_A(w) - g_A(w*)` attains the positive
value `g_B(v) - g_B(v*)` at exactly two points" ("both concave is analogous"). The linear model is
`saddle_case_lin`.

Formalised for both agents of the same type: `g_B(v) - g_B(v*)` has the sign `typeSign(Δ₁ᴬ)`
(positive for two coordination agents) and is attained by `w ↦ g_A(w) - g_A(w*)` at exactly two
points, one on each side of `w*`. -/
theorem saddle_case (G : Game) (hA : G.A.Δ₀ * G.A.Δ₁ < 0) (hB : G.B.Δ₀ * G.B.Δ₁ < 0)
    (hmatch : 0 < G.A.Δ₁ * G.B.Δ₁) {gA gB : ℝ → ℝ}
    (hgA : ∀ w, HasDerivAt gA (vLog G.A.Δ₀ G.A.Δ₁ w) w)
    (hgB : ∀ v, HasDerivAt gB (vLog G.B.Δ₀ G.B.Δ₁ v) v) {zs : ℝ × ℝ}
    (hzs : G.fieldLog zs = 0) (v : ℝ) (hv : v ≠ zs.1) :
    0 < typeSign G.A.Δ₁ * (gB v - gB zs.1) ∧
      ∃ w₁ w₂, w₁ < zs.2 ∧ zs.2 < w₂ ∧
        ∀ w, gA w - gA zs.2 = gB v - gB zs.1 ↔ (w = w₁ ∨ w = w₂) := by
  obtain ⟨hzB, hzA⟩ := (fieldLog_eq_zero_iff G zs).mp hzs
  have rA := regular_sLog hA hzA
  have rB := regular_sLog hB hzB
  have hsB : typeSign G.B.Δ₁ = typeSign G.A.Δ₁ := typeSign_eq_of_mul_pos hmatch
  have eA := typeSign_mul_sub_eq_energy rA hgA
  have eB := typeSign_mul_sub_eq_energy rB hgB
  have hpos : 0 < typeSign G.A.Δ₁ * (gB v - gB zs.1) := by
    rw [← hsB, eB v]; exact EnergyMap.energy_pos rB hv
  refine ⟨hpos, ?_⟩
  obtain ⟨w₁, w₂, h1, h2, hiff⟩ := EnergyMap.energy_eq_iff rA hpos
  refine ⟨w₁, w₂, h1, h2, fun w => ?_⟩
  rw [← hiff w, ← eA w]
  have hs := typeSign_ne_zero G.A.Δ₁
  constructor
  · intro h; rw [h]
  · intro h; exact mul_left_cancel₀ hs h

/-- Appendix A, Part II, Step 4, *Mixed coordination types (centre)*, linear model: "Two global
orbit structures follow, identically in both models". The statement of `centre_case` for the
linear field and the linear energy `H_Lin = h_A(w) - h_B(v)` (`h_A' = v̇_Lin`, `h_B' = ẇ_Lin`):
`s · H_Lin` with `s = typeSign(Δ₁ᴬ)` is strictly convex and coercive on `ℝ²`, the linear rest
point is its strict global minimum and the only zero of the linear field, and the sublevel sets
are compact and convex. -/
theorem centre_case_lin (G : Game) (hA : G.A.Δ₀ * G.A.Δ₁ < 0) (hB : G.B.Δ₀ * G.B.Δ₁ < 0)
    (hmix : G.A.Δ₁ * G.B.Δ₁ < 0) {hA' hB' : ℝ → ℝ}
    (hgA : ∀ w, HasDerivAt hA' (vLin G.A.Δ₀ G.A.Δ₁ w) w)
    (hgB : ∀ v, HasDerivAt hB' (vLin G.B.Δ₀ G.B.Δ₁ v) v) {zs : ℝ × ℝ}
    (hzs : G.fieldLin zs = 0) :
    StrictConvexOn ℝ univ (fun z : ℝ × ℝ => typeSign G.A.Δ₁ * (hA' z.2 - hB' z.1)) ∧
      Tendsto (fun z : ℝ × ℝ => typeSign G.A.Δ₁ * (hA' z.2 - hB' z.1)) (cocompact (ℝ × ℝ))
        atTop ∧
      (∀ z, z ≠ zs →
        typeSign G.A.Δ₁ * (hA' zs.2 - hB' zs.1) < typeSign G.A.Δ₁ * (hA' z.2 - hB' z.1)) ∧
      (∀ z, G.fieldLin z = 0 ↔ z = zs) ∧
      ∀ c, IsCompact {z : ℝ × ℝ | typeSign G.A.Δ₁ * (hA' z.2 - hB' z.1) ≤ c} ∧
        Convex ℝ {z : ℝ × ℝ | typeSign G.A.Δ₁ * (hA' z.2 - hB' z.1) ≤ c} := by
  obtain ⟨hzB, hzA⟩ := (fieldLin_eq_zero_iff G zs).mp hzs
  have rA := regular_sLin hA hzA
  have rB := regular_sLin hB hzB
  have hsB : typeSign G.B.Δ₁ = -typeSign G.A.Δ₁ := typeSign_eq_neg_of_mul_neg hmix
  have eA := typeSign_mul_sub_eq_energy rA hgA
  have eB := typeSign_mul_sub_eq_energy rB hgB
  set EA := EnergyMap.energy (fun w => typeSign G.A.Δ₁ * vLin G.A.Δ₀ G.A.Δ₁ w) zs.2 with hEA
  set EB := EnergyMap.energy (fun w => typeSign G.B.Δ₁ * vLin G.B.Δ₀ G.B.Δ₁ w) zs.1 with hEB
  set s := typeSign G.A.Δ₁ with hs
  have key : (fun z : ℝ × ℝ => s * (hA' z.2 - hB' z.1)) =
      fun z => (EA z.2 + EB z.1) + s * (hA' zs.2 - hB' zs.1) := by
    funext z
    linear_combination eA z.2 + eB z.1 - (hB' z.1 - hB' zs.1) * hsB
  have hF : StrictConvexOn ℝ univ (fun z : ℝ × ℝ => EA z.2 + EB z.1) :=
    strictConvexOn_sum (strictConvexOn_energy rA) (strictConvexOn_energy rB)
  have hT : Tendsto (fun z : ℝ × ℝ => EA z.2 + EB z.1) (cocompact (ℝ × ℝ)) atTop :=
    tendsto_cocompact_sum (EnergyMap.energy_nonneg rA) (EnergyMap.energy_nonneg rB)
      (EnergyMap.tendsto_energy_atTop rA) (EnergyMap.tendsto_energy_atBot rA)
      (EnergyMap.tendsto_energy_atTop rB) (EnergyMap.tendsto_energy_atBot rB)
  have hconv : StrictConvexOn ℝ univ (fun z : ℝ × ℝ => s * (hA' z.2 - hB' z.1)) := by
    rw [key]; exact hF.add_const _
  have htend : Tendsto (fun z : ℝ × ℝ => s * (hA' z.2 - hB' z.1)) (cocompact (ℝ × ℝ))
      atTop := by
    rw [key]; exact tendsto_atTop_add_const_right _ _ hT
  have hcont : Continuous (fun z : ℝ × ℝ => s * (hA' z.2 - hB' z.1)) :=
    continuous_const.mul (((continuous_of_hasDerivAt hgA).comp continuous_snd).sub
      ((continuous_of_hasDerivAt hgB).comp continuous_fst))
  refine ⟨hconv, htend, fun z hz => ?_, fun z => ?_, fun c => ⟨isCompact_sublevel hcont htend c,
    ?_⟩⟩
  · have : 0 < EA z.2 + EB z.1 := by
      by_cases h2 : z.2 = zs.2
      · have h1 : z.1 ≠ zs.1 := fun h1 => hz (Prod.ext h1 h2)
        linarith [EnergyMap.energy_pos rB h1, EnergyMap.energy_nonneg rA z.2]
      · linarith [EnergyMap.energy_pos rA h2, EnergyMap.energy_nonneg rB z.1]
    have k1 := congrFun key z
    linarith
  · rw [fieldLin_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext ((existsUnique_vLin_zero hB).unique h1 hzB)
        ((existsUnique_vLin_zero hA).unique h2 hzA)
    · rintro rfl; exact ⟨hzB, hzA⟩
  · have := hconv.convexOn.convex_le c
    simpa using this

/-- Appendix A, Part II, Step 4, *Matching coordination types (saddle)*, linear model ("Two global
orbit structures follow, identically in both models"): the statement of `saddle_case` for the
linear energies `h_A`, `h_B` (`h_A' = v̇_Lin`, `h_B' = ẇ_Lin`) and the linear rest point: for
each `v ≠ v*`, `h_B(v) - h_B(v*)` has the sign `typeSign(Δ₁ᴬ)` and is attained by
`w ↦ h_A(w) - h_A(w*)` at exactly two points, one on each side of `w*`. -/
theorem saddle_case_lin (G : Game) (hA : G.A.Δ₀ * G.A.Δ₁ < 0) (hB : G.B.Δ₀ * G.B.Δ₁ < 0)
    (hmatch : 0 < G.A.Δ₁ * G.B.Δ₁) {hA' hB' : ℝ → ℝ}
    (hgA : ∀ w, HasDerivAt hA' (vLin G.A.Δ₀ G.A.Δ₁ w) w)
    (hgB : ∀ v, HasDerivAt hB' (vLin G.B.Δ₀ G.B.Δ₁ v) v) {zs : ℝ × ℝ}
    (hzs : G.fieldLin zs = 0) (v : ℝ) (hv : v ≠ zs.1) :
    0 < typeSign G.A.Δ₁ * (hB' v - hB' zs.1) ∧
      ∃ w₁ w₂, w₁ < zs.2 ∧ zs.2 < w₂ ∧
        ∀ w, hA' w - hA' zs.2 = hB' v - hB' zs.1 ↔ (w = w₁ ∨ w = w₂) := by
  obtain ⟨hzB, hzA⟩ := (fieldLin_eq_zero_iff G zs).mp hzs
  have rA := regular_sLin hA hzA
  have rB := regular_sLin hB hzB
  have hsB : typeSign G.B.Δ₁ = typeSign G.A.Δ₁ := typeSign_eq_of_mul_pos hmatch
  have eA := typeSign_mul_sub_eq_energy rA hgA
  have eB := typeSign_mul_sub_eq_energy rB hgB
  have hpos : 0 < typeSign G.A.Δ₁ * (hB' v - hB' zs.1) := by
    rw [← hsB, eB v]; exact EnergyMap.energy_pos rB hv
  refine ⟨hpos, ?_⟩
  obtain ⟨w₁, w₂, h1, h2, hiff⟩ := EnergyMap.energy_eq_iff rA hpos
  refine ⟨w₁, w₂, h1, h2, fun w => ?_⟩
  rw [← hiff w, ← eA w]
  have hs := typeSign_ne_zero G.A.Δ₁
  constructor
  · intro h; rw [h]
  · intro h; exact mul_left_cancel₀ hs h

/-! ## Step 5: the energy-matching map of one agent -/

/-- The properties of the energy-matching map `α : w ↦ w̃(w)` of one agent (Appendix A,
Part II, Step 5) and of its derivative `r`, the paper's speed ratio
`R_A(w) = |g_A'(w)| / |h_A'(w̃(w))|` extended through the nullcline. `cLog`, `cLin` are the
zeros of the two velocities (the rest-point coordinates `w*_Log`, `w*_Lin`). -/
structure IsEnergyMatch (Δ₀ Δ₁ : ℝ) (α : ℝ ≃o ℝ) (r : ℝ → ℝ) (cLog cLin : ℝ) : Prop where
  /-- `w*_Log` is the zero of the log-linear velocity. -/
  zero_log : vLog Δ₀ Δ₁ cLog = 0
  /-- `w*_Lin` is the zero of the linear velocity. -/
  zero_lin : vLin Δ₀ Δ₁ cLin = 0
  /-- "sending equilibrium to equilibrium". -/
  map_zero : α cLog = cLin
  /-- Level sets to level sets: `h(w̃(w)) - h(w*_Lin) = g(w) - g(w*_Log)` for all antiderivatives
  `g` of `v̇_Log` and `h` of `v̇_Lin` (so `q_Lin(w̃(w)) = q_Log(w)`). -/
  level : ∀ g h : ℝ → ℝ, (∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) →
    (∀ w, HasDerivAt h (vLin Δ₀ Δ₁ w) w) → ∀ w, h (α w) - h cLin = g w - g cLog
  /-- `w̃(w)` is the only point on the matching side of `w*_Lin` with that energy. -/
  unique : ∀ g h : ℝ → ℝ, (∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) →
    (∀ w, HasDerivAt h (vLin Δ₀ Δ₁ w) w) → ∀ w u, (cLin ≤ u ↔ cLog ≤ w) →
      h u - h cLin = g w - g cLog → u = α w
  /-- `r` is continuous. -/
  continuous : Continuous r
  /-- `r` is bounded below by a positive constant. -/
  lower : ∃ c > 0, ∀ w, c ≤ r w
  /-- `α' = r` at every point, the nullcline included. -/
  hasDerivAt : ∀ w, HasDerivAt α (r w) w
  /-- `v̇_Log(w) = r(w) · v̇_Lin(w̃(w))`. -/
  velocity : ∀ w, vLog Δ₀ Δ₁ w = r w * vLin Δ₀ Δ₁ (α w)
  /-- Off the nullcline, `r = R_A = |g_A'(w)| / |h_A'(w̃(w))|`. -/
  ratio_ne : ∀ w, w ≠ cLog → r w = |vLog Δ₀ Δ₁ w| / |vLin Δ₀ Δ₁ (α w)|
  /-- At the nullcline, `r(w*_Log) = √(|g_A''(w*_Log)| / |h_A''(w*_Lin)|)`. -/
  ratio_zero : r cLog = Real.sqrt (|dLog Δ₀ Δ₁ cLog| / |dLin Δ₀ Δ₁ cLin|)
  /-- The limit printed in Step 5. -/
  tendsto : Tendsto (fun w => |vLog Δ₀ Δ₁ w| / |vLin Δ₀ Δ₁ (α w)|) (𝓝[≠] cLog)
    (𝓝 (Real.sqrt (|dLog Δ₀ Δ₁ cLog| / |dLin Δ₀ Δ₁ cLin|)))

/-- **Appendix A, Part II, Step 5, one agent.** For `Δ₀ Δ₁ < 0` the energy-matching map exists,
with all the properties of `IsEnergyMatch`. In particular the speed ratio `R_A` extends
continuously through the nullcline with the value printed in the paper,
`√(|g_A''(w*_Log)| / |h_A''(w*_Lin)|)`, and `α` is differentiable there with that derivative. -/
theorem exists_isEnergyMatch {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) :
    ∃ (α : ℝ ≃o ℝ) (r : ℝ → ℝ) (cLog cLin : ℝ), IsEnergyMatch Δ₀ Δ₁ α r cLog cLin := by
  obtain ⟨c₁, hc₁⟩ := exists_vLog_zero h
  obtain ⟨c₂, hc₂⟩ := exists_vLin_zero h
  have h₁ := regular_sLog h hc₁
  have h₂ := regular_sLin h hc₂
  have hs := abs_typeSign Δ₁
  have hs0 := typeSign_ne_zero Δ₁
  have hM : ∀ u, |typeSign Δ₁ * vLin Δ₀ Δ₁ u| ≤ max |Δ₀| |Δ₁| := fun u => by
    rw [abs_mul, hs, one_mul]; exact abs_vLin_le Δ₀ Δ₁ u
  have habs : ∀ x, |typeSign Δ₁ * x| = |x| := fun x => by rw [abs_mul, hs, one_mul]
  have hval : Real.sqrt (typeSign Δ₁ * dLog Δ₀ Δ₁ c₁ / (typeSign Δ₁ * dLin Δ₀ Δ₁ c₂)) =
      Real.sqrt (|dLog Δ₀ Δ₁ c₁| / |dLin Δ₀ Δ₁ c₂|) := by
    rw [← habs (dLog Δ₀ Δ₁ c₁), ← habs (dLin Δ₀ Δ₁ c₂),
      abs_of_pos (typeSign_mul_dLog_pos h c₁), abs_of_pos (typeSign_mul_dLin_pos h c₂)]
  refine ⟨EnergyMap.matchMap h₁ h₂, EnergyMap.ratio h₁ h₂, c₁, c₂, ?_⟩
  refine
    { zero_log := hc₁
      zero_lin := hc₂
      map_zero := EnergyMap.matchMap_self h₁ h₂
      level := ?_
      unique := ?_
      continuous := EnergyMap.continuous_ratio h₁ h₂
      lower := EnergyMap.exists_ratio_lower h₁ h₂ hM
      hasDerivAt := EnergyMap.hasDerivAt_matchMap h₁ h₂
      velocity := ?_
      ratio_ne := ?_
      ratio_zero := ?_
      tendsto := ?_ }
  · intro g k hg hk w
    have e := EnergyMap.energy_matchMap h₁ h₂ w
    rw [← typeSign_mul_sub_eq_energy h₂ hk, ← typeSign_mul_sub_eq_energy h₁ hg] at e
    exact mul_left_cancel₀ hs0 e
  · intro g k hg hk w u hside he
    refine EnergyMap.eq_matchMap h₁ h₂ ?_ hside
    rw [← typeSign_mul_sub_eq_energy h₂ hk, ← typeSign_mul_sub_eq_energy h₁ hg, he]
  · intro w
    have e := EnergyMap.velocity_match h₁ h₂ w
    apply mul_left_cancel₀ hs0
    rw [e]; ring
  · intro w hw
    rw [EnergyMap.ratio_eq_abs_div h₁ h₂ hw, habs, habs]
  · rw [EnergyMap.ratio_self h₁ h₂, hval]
  · have := EnergyMap.tendsto_ratio h₁ h₂
    simp only [habs] at this
    rwa [hval] at this

/-- The value of `R_A` at the nullcline without absolute values: `√(g_A''/h_A'')`, the two second
derivatives having the same sign. -/
theorem IsEnergyMatch.ratio_zero' {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) {α : ℝ ≃o ℝ} {r : ℝ → ℝ}
    {cLog cLin : ℝ} (hm : IsEnergyMatch Δ₀ Δ₁ α r cLog cLin) :
    r cLog = Real.sqrt (dLog Δ₀ Δ₁ cLog / dLin Δ₀ Δ₁ cLin) := by
  rw [hm.ratio_zero, ← abs_div, abs_of_pos]
  have := dLog_mul_dLin_pos h cLog cLin
  rcases lt_or_gt_of_ne (show dLin Δ₀ Δ₁ cLin ≠ 0 by
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this) with hn | hp
  · exact div_pos_of_neg_of_neg (by nlinarith) hn
  · exact div_pos (by nlinarith) hp

/-- The map matches the sides of the two nullclines (an order isomorphism fixing the rest
point). -/
theorem IsEnergyMatch.le_iff {Δ₀ Δ₁ : ℝ} {α : ℝ ≃o ℝ} {r : ℝ → ℝ} {cLog cLin : ℝ}
    (hm : IsEnergyMatch Δ₀ Δ₁ α r cLog cLin) (w : ℝ) : cLin ≤ α w ↔ cLog ≤ w := by
  rw [← hm.map_zero, α.le_iff_le]

/-- Step 5, "Time orientation is preserved": `v̇_Log(w)` and `v̇_Lin(w̃(w))` have the same sign
(positive case). -/
theorem IsEnergyMatch.pos_iff {Δ₀ Δ₁ : ℝ} {α : ℝ ≃o ℝ} {r : ℝ → ℝ} {cLog cLin : ℝ}
    (hm : IsEnergyMatch Δ₀ Δ₁ α r cLog cLin) (w : ℝ) :
    0 < vLog Δ₀ Δ₁ w ↔ 0 < vLin Δ₀ Δ₁ (α w) := by
  obtain ⟨c, hc, hcr⟩ := hm.lower
  have hr : 0 < r w := lt_of_lt_of_le hc (hcr w)
  rw [hm.velocity w]
  exact ⟨fun h => pos_of_mul_pos_right h hr.le, fun h => mul_pos hr h⟩

/-- Step 5, "Time orientation is preserved" (negative case). -/
theorem IsEnergyMatch.neg_iff {Δ₀ Δ₁ : ℝ} {α : ℝ ≃o ℝ} {r : ℝ → ℝ} {cLog cLin : ℝ}
    (hm : IsEnergyMatch Δ₀ Δ₁ α r cLog cLin) (w : ℝ) :
    vLog Δ₀ Δ₁ w < 0 ↔ vLin Δ₀ Δ₁ (α w) < 0 := by
  obtain ⟨c, hc, hcr⟩ := hm.lower
  have hr : 0 < r w := lt_of_lt_of_le hc (hcr w)
  rw [hm.velocity w]
  exact ⟨fun h => neg_of_mul_neg_right h hr.le, fun h => mul_neg_of_pos_of_neg hr h⟩

/-- Step 5 in the paper's form: `q_Lin(w̃(w)) = q_Log(w)`, with `q = |energy - energy*|`. -/
theorem IsEnergyMatch.abs_level {Δ₀ Δ₁ : ℝ} {α : ℝ ≃o ℝ} {r : ℝ → ℝ} {cLog cLin : ℝ}
    (hm : IsEnergyMatch Δ₀ Δ₁ α r cLog cLin) {g h : ℝ → ℝ}
    (hg : ∀ w, HasDerivAt g (vLog Δ₀ Δ₁ w) w) (hh : ∀ w, HasDerivAt h (vLin Δ₀ Δ₁ w) w)
    (w : ℝ) : |h (α w) - h cLin| = |g w - g cLog| := by
  rw [hm.level g h hg hh w]

/-- Appendix A, Part II, Step 5: "The four quadrant maps agree along the shared nullcline
half-lines (where `p = 0` or `q = 0`) and at the equilibrium, so `h` is a homeomorphism of the
plane sending equilibrium to equilibrium"; "each log-linear level curve is carried onto the
linear level curve of the same energy offset".

For a game whose two agents both have `Δ₀ Δ₁ < 0`, the product of the two energy-matching maps,
`h(v, w) = (α_B(v), α_A(w))` (on each quadrant this is the paper's
`(p_Lin, q_Lin)⁻¹ ∘ (p_Log, q_Log)`, by `IsEnergyMatch.unique` and `IsEnergyMatch.abs_level`),
is a homeomorphism of `ℝ²` that sends the log-linear rest point to the linear rest point,
with `H_Lin(h(z)) - H_Lin(z*_Lin) = H(z) - H(z*_Log)` for all antiderivatives. -/
theorem exists_energyHomeomorph (G : Game) (hA : G.A.Δ₀ * G.A.Δ₁ < 0)
    (hB : G.B.Δ₀ * G.B.Δ₁ < 0) :
    ∃ (αA αB : ℝ ≃o ℝ) (hom : ℝ × ℝ ≃ₜ ℝ × ℝ) (zLog zLin : ℝ × ℝ),
      (∀ z, hom z = (αB z.1, αA z.2)) ∧ G.fieldLog zLog = 0 ∧ G.fieldLin zLin = 0 ∧
      hom zLog = zLin ∧
      ∀ gA gB kA kB : ℝ → ℝ, (∀ w, HasDerivAt gA (vLog G.A.Δ₀ G.A.Δ₁ w) w) →
        (∀ v, HasDerivAt gB (vLog G.B.Δ₀ G.B.Δ₁ v) v) →
        (∀ w, HasDerivAt kA (vLin G.A.Δ₀ G.A.Δ₁ w) w) →
        (∀ v, HasDerivAt kB (vLin G.B.Δ₀ G.B.Δ₁ v) v) → ∀ z,
          (kA (hom z).2 - kB (hom z).1) - (kA zLin.2 - kB zLin.1) =
            (gA z.2 - gB z.1) - (gA zLog.2 - gB zLog.1) := by
  obtain ⟨αA, rA, cA, dA, mA⟩ := exists_isEnergyMatch hA
  obtain ⟨αB, rB, cB, dB, mB⟩ := exists_isEnergyMatch hB
  refine ⟨αA, αB, αB.toHomeomorph.prodCongr αA.toHomeomorph, (cB, cA), (dB, dA),
    fun z => rfl, ?_, ?_, ?_, ?_⟩
  · rw [fieldLog_eq_zero_iff]; exact ⟨mB.zero_log, mA.zero_log⟩
  · rw [fieldLin_eq_zero_iff]; exact ⟨mB.zero_lin, mA.zero_lin⟩
  · show (αB cB, αA cA) = (dB, dA)
    rw [mB.map_zero, mA.map_zero]
  · intro gA gB kA kB hgA hgB hkA hkB z
    show (kA (αA z.2) - kB (αB z.1)) - (kA dA - kB dB) = _
    have e1 := mA.level gA kA hgA hkA z.2
    have e2 := mB.level gB kB hgB hkB z.1
    linarith

end Energy

/-- **The energy-matching map of one agent** (Appendix A, Part II, Step 5: "Define `h` on each
closed quadrant as the energy-coordinate transport `h ≜ (p_Lin, q_Lin)⁻¹ ∘ (p_Log, q_Log)`";
"the ratio of the two speeds at corresponding points ... factorises as `R(v, w) = R_B(v) R_A(w)`
with `R_A(w) = |g_A'(w)| / |h_A'(w̃(w))|`. Each factor extends to a continuous strictly positive
function on all of `ℝ`").

For one agent with `Δ₀ Δ₁ < 0` there are an increasing homeomorphism `α` of `ℝ` (the map
`w ↦ w̃(w)` in one coordinate) and a continuous function `r`, bounded below by a positive
constant, with `α' = r` at every point (the nullcline included) and
`v̇_Log(w) = r(w) · v̇_Lin(α(w))`. No further hypothesis is needed. The full list of properties
(the value of `r` at the nullcline, the level sets, uniqueness) is `Energy.exists_isEnergyMatch`.
-/
theorem exists_energyMatch {Δ₀ Δ₁ : ℝ} (h : Δ₀ * Δ₁ < 0) :
    ∃ (α : ℝ ≃o ℝ) (r : ℝ → ℝ), Continuous r ∧ (∃ c > 0, ∀ v, c ≤ r v) ∧
      (∀ v, HasDerivAt α (r v) v) ∧ ∀ v, vLog Δ₀ Δ₁ v = r v * vLin Δ₀ Δ₁ (α v) := by
  obtain ⟨α, r, _, _, hm⟩ := Energy.exists_isEnergyMatch h
  exact ⟨α, r, hm.continuous, hm.lower, hm.hasDerivAt, hm.velocity⟩

/-- `exists_energyMatch` for the incentives `Δ₀ = T - R`, `Δ₁ = P - S` of eq. (7). -/
theorem Payoffs.exists_energyMatch (a : Payoffs) (h : a.Δ₀ * a.Δ₁ < 0) :
    ∃ (α : ℝ ≃o ℝ) (r : ℝ → ℝ), Continuous r ∧ (∃ c > 0, ∀ v, c ≤ r v) ∧
      (∀ v, HasDerivAt α (r v) v) ∧ ∀ v, vLog a.Δ₀ a.Δ₁ v = r v * vLin a.Δ₀ a.Δ₁ (α v) :=
  DominanceInversion.exists_energyMatch h

end DominanceInversion

import DominanceInversion.Softplus

/-!
# Interaction curvature, bias, and the Hamiltonian (Sections 3.3, 3.4, Remark 3.3)

In log-odds coordinates `(v, w)` with `y₁ = σ(w)`, `y₂ = 1 - σ(w)`. Auxiliary lemmas are in the
namespace `Hamiltonian`.

Section 3.3:
* `log_sigmoid_eq_half`, `log_one_sub_sigmoid_eq_half`, `sTilde_eq_log_add_log`,
  `sTilde_eq_log_mul`, `vLog_eq_half_sum`: `ln y₁ = (s + w)/2`, `ln y₂ = (s - w)/2`,
  `s̃(w) = ln(y₁ y₂) = w - 2 ln(1 + e^w)`, `v̇ = ½(Δ₁ - Δ₀) w - ½(Δ₀ + Δ₁) s`.
* `vLog_eq_eq9`, `Game.fieldLog_eq_eq9`: eq. (9) with the parameters of eq. (10).
* `Hamiltonian.sTilde_le`, `Hamiltonian.sTilde_neg`, `Payoffs.η_neg_of_PD`,
  `bias_term_pos_of_η_neg`, `bias_term_neg_of_η_pos`, `bias_term_pos_of_PD`: the sign of the
  intrinsic bias term.
* `Game.fieldLog_of_unbiased`, `Game.fieldLog_isLinear_iff`, `Game.fieldLog_isAffine_iff`,
  `sTilde_not_affine`: with both biases zero eq. (9) is linear, and only then.

Section 3.4:
* `Game.hasFDerivAt_fieldLog`, `Game.jacobian_fieldLog`, `Game.partial_fieldLog_diag`, and the
  same for `fieldLin`: the Jacobian `[[0, ∂v̇/∂w], [∂ẇ/∂v, 0]]` and its zero trace.
* `dilog_zero`, `hasDerivAt_dilog`, `hasDerivAt_dilog_zero`, `hasDerivAt_dilog_neg_exp`,
  `hasDerivAt_STilde`, `STilde_unique`: the dilogarithm and `S̃` (Proposition 3.3).
* `Game.hasDerivAt_hamLog_w`, `Game.hasDerivAt_hamLog_v`, `Game.hamLog_conserved`,
  `Game.hamLog_conserved_curve`, `Game.hamLog_conserved_flow`, `prop_3_3`: Proposition 3.3.
* `Game.hamLog_eq_gPot`, `Hamiltonian.hasDerivAt_sTilde`, `Hamiltonian.hasDerivAt_gPot`,
  `hasDerivAt_vLog_eq_mu_eta`: `H = g_A(w) - g_B(v)`, `s̃'(w) = y₂ - y₁`,
  `g_A''(w) = 2μ_A + 2η_A s̃'(w) = Δ₁ y₁ - Δ₀ y₂`.
* `Game.no_attractor_log`, `Game.not_attractsNhd_log`, `Game.not_isAsymptoticallyStable_log`
  (and `_lin`): no point of the log-odds plane, rest point or not, attracts a neighbourhood of
  itself (Sections 3.4 and 4), proved from the conservation of `H`.

Remark 3.3:
* `vLin_eq_rem33`, `Game.hasDerivAt_hamLin_w`, `Game.hasDerivAt_hamLin_v`,
  `Game.hamLin_conserved`, `Game.hamLin_conserved_flow`, `Hamiltonian.tendsto_vLin_atTop`,
  `Hamiltonian.tendsto_vLin_atBot`, `rem_3_3`; `vLog_unbounded_iff` (the log-linear velocity
  is unbounded exactly when the agent is not fully indifferent).
-/

open Set Filter Topology
open scoped NNReal

namespace DominanceInversion

/-! ## Section 3.3: the coordinates `s`, `s̃` and eq. (9) -/

/-- Section 3.3: `s̃(w) = ln y₁ + ln y₂` for `y₁ = σ(w)`, `y₂ = 1 - σ(w)`. -/
theorem sTilde_eq_log_add_log (w : ℝ) :
    sTilde w = Real.log (Real.sigmoid w) + Real.log (1 - Real.sigmoid w) := by
  rw [log_sigmoid, log_one_sub_sigmoid, sTilde]
  have := splus_eq_add_splus_neg w
  unfold splus at this ⊢
  linarith

/-- Section 3.3: "`s̃(w) = ln(y₁ y₂) = w - 2 ln(1 + e^w)`". -/
theorem sTilde_eq_log_mul (w : ℝ) :
    sTilde w = Real.log (Real.sigmoid w * (1 - Real.sigmoid w)) := by
  rw [Real.log_mul (Real.sigmoid_pos w).ne' (sub_pos.mpr (Real.sigmoid_lt_one w)).ne',
    sTilde_eq_log_add_log]

/-- Section 3.3: "`ln y₁ = (s + w)/2`". -/
theorem log_sigmoid_eq_half (w : ℝ) : Real.log (Real.sigmoid w) = (sTilde w + w) / 2 := by
  have h1 := sTilde_eq_log_add_log w
  have h2 := log_sigmoid_sub_log_one_sub w
  linarith

/-- Section 3.3: "`ln y₂ = (s - w)/2`". -/
theorem log_one_sub_sigmoid_eq_half (w : ℝ) :
    Real.log (1 - Real.sigmoid w) = (sTilde w - w) / 2 := by
  have h1 := sTilde_eq_log_add_log w
  have h2 := log_sigmoid_sub_log_one_sub w
  linarith

/-- Section 3.3: "`v̇ = -Δ₀ ln y₁ - Δ₁ ln y₂ = ½(Δ₁ - Δ₀) w - ½(Δ₀ + Δ₁) s`". -/
theorem vLog_eq_half_sum (Δ₀ Δ₁ w : ℝ) :
    vLog Δ₀ Δ₁ w = (Δ₁ - Δ₀) / 2 * w - (Δ₀ + Δ₁) / 2 * sTilde w := by
  unfold vLog
  rw [log_sigmoid_eq_half, log_one_sub_sigmoid_eq_half]
  ring

/-- eq. (9), first line, with the parameters of eq. (10):
"`v̇ = 2μ_A w + 2η_A s̃(w)`" with "`μ = ¼(Δ₁ - Δ₀)`, `η = -¼(Δ₁ + Δ₀)`". -/
theorem vLog_eq_eq9 (a : Payoffs) (w : ℝ) :
    vLog a.Δ₀ a.Δ₁ w = 2 * a.μ * w + 2 * a.η * sTilde w := by
  rw [vLog_eq_half_sum, Payoffs.μ, Payoffs.η]
  ring

/-- eq. (9): the log-linear field in log-odds coordinates is
"`v̇ = 2μ_A w + 2η_A s̃(w)`, `ẇ = 2μ_B v + 2η_B s̃(v)`". -/
theorem Game.fieldLog_eq_eq9 (G : Game) (z : ℝ × ℝ) :
    G.fieldLog z = (2 * G.A.μ * z.2 + 2 * G.A.η * sTilde z.2,
      2 * G.B.μ * z.1 + 2 * G.B.η * sTilde z.1) := by
  simp only [Game.fieldLog, decoupled, vLog_eq_eq9]

/-! ### The sign of the bias term -/

/-- `s̃(w) = ln(y₁ y₂) ≤ ln(1/4) = -2 ln 2`. -/
theorem Hamiltonian.sTilde_le (w : ℝ) : sTilde w ≤ -2 * Real.log 2 := by
  have h := two_log_two_le_splus_add w
  have h1 := sTilde_eq_log_add_log w
  rw [log_sigmoid, log_one_sub_sigmoid] at h1
  linarith

/-- `s̃(w) < 0` for every `w`. -/
theorem Hamiltonian.sTilde_neg (w : ℝ) : sTilde w < 0 := by
  have := Hamiltonian.sTilde_le w
  have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  linarith

/-- Section 3.3, "The bias pulls towards cooperation in the Prisoner's Dilemma, where
`T > R > P > S`": for `T > R` and `P > S` the intrinsic bias is negative, which the previous
sentence reads as "a pull of constant sign towards the first strategy (`η < 0`)". Only `T > R`
and `P > S` are used. -/
theorem Payoffs.η_neg_of_PD (a : Payoffs) (hTR : a.R < a.T) (hPS : a.S < a.P) : a.η < 0 := by
  unfold Payoffs.η Payoffs.Δ₀ Payoffs.Δ₁
  linarith

/-- Section 3.3, "a pull of constant sign towards the first strategy (`η < 0`)": for `η < 0` the
bias term of eq. (9) is positive at every `w`, so it raises `v̇`, the growth rate of the log-odds
`v = ln(x₁/x₂)` of the first strategy. -/
theorem bias_term_pos_of_η_neg {η : ℝ} (h : η < 0) (w : ℝ) : 0 < 2 * η * sTilde w := by
  have := Hamiltonian.sTilde_neg w
  nlinarith

/-- Section 3.3, "or the second (`η > 0`)": for `η > 0` the bias term is negative at every
`w`. -/
theorem bias_term_neg_of_η_pos {η : ℝ} (h : 0 < η) (w : ℝ) : 2 * η * sTilde w < 0 := by
  have := Hamiltonian.sTilde_neg w
  nlinarith

/-- Section 3.3: in the Prisoner's Dilemma (`T > R`, `P > S`) the bias term of eq. (9) is
positive at every `w`: it pulls towards the first strategy, cooperation. -/
theorem bias_term_pos_of_PD (a : Payoffs) (hTR : a.R < a.T) (hPS : a.S < a.P) (w : ℝ) :
    0 < 2 * a.η * sTilde w :=
  bias_term_pos_of_η_neg (a.η_neg_of_PD hTR hPS) w

/-! ### Linearity when both biases vanish -/

/-- `s̃` is even: `s̃(-w) = s̃(w)`. -/
theorem Hamiltonian.sTilde_neg_arg (w : ℝ) : sTilde (-w) = sTilde w := by
  have := splus_eq_add_splus_neg w
  unfold splus at this
  unfold sTilde
  linarith

/-- `s̃` is not an affine function of `w` (it is even and not constant). -/
theorem sTilde_not_affine : ¬ ∃ c d : ℝ, ∀ w, sTilde w = c * w + d := by
  rintro ⟨c, d, h⟩
  have h1 := h 1
  have h2 := h (-1)
  rw [Hamiltonian.sTilde_neg_arg] at h2
  have hc : c = 0 := by linarith
  have h0 := h 0
  have hz := h 2
  rw [hc] at h0 hz
  have e0 : sTilde 0 = -2 * Real.log 2 := by
    rw [sTilde, Real.exp_zero]; norm_num
  -- `s̃(2) < -2 < -2 ln 2 = s̃(0)`
  have h3 : sTilde 2 < -2 := by
    have := lt_splus 2
    have hs := sTilde_eq_log_add_log 2
    rw [log_sigmoid, log_one_sub_sigmoid] at hs
    have := splus_pos (-2)
    linarith
  have hl : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  linarith

/-- Section 3.3, "When both agents' biases vanish (`η_A = η_B = 0`), the system (9) is
linear": the field is `(v, w) ↦ (2μ_A w, 2μ_B v)`. -/
theorem Game.fieldLog_of_unbiased (G : Game) (hA : G.A.η = 0) (hB : G.B.η = 0) (z : ℝ × ℝ) :
    G.fieldLog z = (2 * G.A.μ * z.2, 2 * G.B.μ * z.1) := by
  rw [Game.fieldLog_eq_eq9, hA, hB]
  simp

namespace Hamiltonian

/-- The linear map `(v, w) ↦ (2μ_A w, 2μ_B v)` of the unbiased system. -/
noncomputable def linPart (G : Game) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((2 * G.A.μ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((2 * G.B.μ) • ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma linPart_apply (G : Game) (z : ℝ × ℝ) :
    linPart G z = (2 * G.A.μ * z.2, 2 * G.B.μ * z.1) := by
  simp [linPart]

/-- If the field of eq. (9) is affine then both biases vanish. -/
lemma η_eq_zero_of_affine (G : Game) {L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ} {c : ℝ × ℝ}
    (h : ∀ z, G.fieldLog z = L z + c) : G.A.η = 0 ∧ G.B.η = 0 := by
  constructor
  · by_contra hη
    apply sTilde_not_affine
    refine ⟨((L (0, 1)).1 - 2 * G.A.μ) / (2 * G.A.η), c.1 / (2 * G.A.η), fun w => ?_⟩
    have hw := congrArg Prod.fst (h (0, w))
    rw [Game.fieldLog_eq_eq9] at hw
    have hL : L (0, w) = w • L (0, 1) := by
      rw [← map_smul]; simp
    rw [hL] at hw
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hw
    field_simp
    linarith
  · by_contra hη
    apply sTilde_not_affine
    refine ⟨((L (1, 0)).2 - 2 * G.B.μ) / (2 * G.B.η), c.2 / (2 * G.B.η), fun v => ?_⟩
    have hv := congrArg Prod.snd (h (v, 0))
    rw [Game.fieldLog_eq_eq9] at hv
    have hL : L (v, 0) = v • L (1, 0) := by
      rw [← map_smul]; simp
    rw [hL] at hv
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hv
    field_simp
    linarith

end Hamiltonian

/-- Section 3.3: "When both agents' biases vanish (`η_A = η_B = 0`), the system (9) is linear
... If either bias is non-zero, its term `s̃` makes the system non-linear": the field of eq. (9)
is a linear map of `(v, w)` if and only if `η_A = η_B = 0`. -/
theorem Game.fieldLog_isLinear_iff (G : Game) :
    (∃ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, ∀ z, G.fieldLog z = L z) ↔ G.A.η = 0 ∧ G.B.η = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    exact Hamiltonian.η_eq_zero_of_affine G (c := 0) (fun z => by rw [hL, add_zero])
  · rintro ⟨hA, hB⟩
    refine ⟨(Hamiltonian.linPart G).toLinearMap, fun z => ?_⟩
    rw [Game.fieldLog_of_unbiased G hA hB, ContinuousLinearMap.coe_coe,
      Hamiltonian.linPart_apply]

/-- Section 3.3, the same with "affine" in place of "linear": the field of eq. (9) is an affine
map of `(v, w)` if and only if `η_A = η_B = 0`. -/
theorem Game.fieldLog_isAffine_iff (G : Game) :
    (∃ (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (c : ℝ × ℝ), ∀ z, G.fieldLog z = L z + c) ↔
      G.A.η = 0 ∧ G.B.η = 0 := by
  constructor
  · rintro ⟨L, c, h⟩
    exact Hamiltonian.η_eq_zero_of_affine G h
  · intro h
    obtain ⟨L, hL⟩ := (Game.fieldLog_isLinear_iff G).mpr h
    exact ⟨L, 0, fun z => by rw [hL, add_zero]⟩

/-! ## Section 3.4: the Jacobian and its trace -/

namespace Hamiltonian

/-- The linear map with matrix `[[0, p], [q, 0]]`: `(dv, dw) ↦ (p dw, q dv)`. -/
noncomputable def jac (p q : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (q • ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma jac_apply (p q : ℝ) (z : ℝ × ℝ) : jac p q z = (p * z.2, q * z.1) := by
  simp [jac]

/-- The Fréchet derivative of an orthogonally decoupled field `(v, w) ↦ (a(w), b(v))`. -/
theorem hasFDerivAt_decoupled {a b : ℝ → ℝ} {p q v w : ℝ} (ha : HasDerivAt a p w)
    (hb : HasDerivAt b q v) : HasFDerivAt (decoupled a b) (jac p q) (v, w) := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => a z.2) (p • ContinuousLinearMap.snd ℝ ℝ ℝ) (v, w) :=
    ha.comp_hasFDerivAt (v, w) hasFDerivAt_snd
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => b z.1) (q • ContinuousLinearMap.fst ℝ ℝ ℝ) (v, w) :=
    hb.comp_hasFDerivAt (v, w) hasFDerivAt_fst
  exact h1.prodMk h2

/-- The matrix of `jac p q` in the standard basis is `[[0, p], [q, 0]]`. -/
theorem toMatrix_jac (p q : ℝ) :
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (jac p q).toLinearMap = !![0, p; q, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, jac]

/-- `jac p q` has zero trace. -/
theorem trace_jac (p q : ℝ) : LinearMap.trace ℝ (ℝ × ℝ) (jac p q).toLinearMap = 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.finTwoProd ℝ), toMatrix_jac]
  simp [Matrix.trace_fin_two]

/-- The derivative of `v̇_Log` in the opponent's log-odds: `Δ₁ y₁ - Δ₀ y₂`. -/
noncomputable def dvLog (Δ₀ Δ₁ w : ℝ) : ℝ := Δ₁ * Real.sigmoid w - Δ₀ * (1 - Real.sigmoid w)

/-- The derivative of `v̇_Lin` in the opponent's log-odds: `(Δ₁ - Δ₀) y₁ y₂`. -/
noncomputable def dvLin (Δ₀ Δ₁ w : ℝ) : ℝ :=
  (Δ₁ - Δ₀) * (Real.sigmoid w * (1 - Real.sigmoid w))

end Hamiltonian

open Hamiltonian in
/-- Section 3.4: the Fréchet derivative of `𝒳_Log` at `(v, w)` is the linear map with matrix
`[[0, ∂v̇/∂w], [∂ẇ/∂v, 0]]`, `∂v̇/∂w = Δ₁ᴬ σ(w) - Δ₀ᴬ (1 - σ(w))`,
`∂ẇ/∂v = Δ₁ᴮ σ(v) - Δ₀ᴮ (1 - σ(v))`. -/
theorem Game.hasFDerivAt_fieldLog (G : Game) (v w : ℝ) :
    HasFDerivAt G.fieldLog (jac (dvLog G.A.Δ₀ G.A.Δ₁ w) (dvLog G.B.Δ₀ G.B.Δ₁ v)) (v, w) :=
  hasFDerivAt_decoupled (hasDerivAt_vLog _ _ w) (hasDerivAt_vLog _ _ v)

open Hamiltonian in
/-- The same for the linear field `𝒳_Lin`: the Jacobian is `[[0, ∂v̇/∂w], [∂ẇ/∂v, 0]]` with
`∂v̇/∂w = (Δ₁ᴬ - Δ₀ᴬ) y₁ y₂`. -/
theorem Game.hasFDerivAt_fieldLin (G : Game) (v w : ℝ) :
    HasFDerivAt G.fieldLin (jac (dvLin G.A.Δ₀ G.A.Δ₁ w) (dvLin G.B.Δ₀ G.B.Δ₁ v)) (v, w) :=
  hasFDerivAt_decoupled (hasDerivAt_vLin _ _ w) (hasDerivAt_vLin _ _ v)

/-- Section 3.4: "Each velocity depends only on the opponent's coordinate, so the Jacobian has
zero trace for every game in the class". At every point `(v, w)` the field `𝒳_Log` is
differentiable, its Jacobian matrix is
`[[0, Δ₁ᴬ y₁ - Δ₀ᴬ y₂], [Δ₁ᴮ x₁ - Δ₀ᴮ x₂, 0]]` (`y₁ = σ(w)`, `x₁ = σ(v)`), and its trace is `0`. -/
theorem Game.jacobian_fieldLog (G : Game) (v w : ℝ) :
    HasFDerivAt G.fieldLog (fderiv ℝ G.fieldLog (v, w)) (v, w) ∧
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (fderiv ℝ G.fieldLog (v, w)).toLinearMap =
      !![0, G.A.Δ₁ * Real.sigmoid w - G.A.Δ₀ * (1 - Real.sigmoid w);
        G.B.Δ₁ * Real.sigmoid v - G.B.Δ₀ * (1 - Real.sigmoid v), 0] ∧
    LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ G.fieldLog (v, w)).toLinearMap = 0 := by
  have h := G.hasFDerivAt_fieldLog v w
  rw [h.fderiv]
  exact ⟨h, Hamiltonian.toMatrix_jac _ _, Hamiltonian.trace_jac _ _⟩

/-- The same for the linear field `𝒳_Lin`: Jacobian `[[0, (Δ₁ᴬ - Δ₀ᴬ) y₁ y₂],
[(Δ₁ᴮ - Δ₀ᴮ) x₁ x₂, 0]]`, trace `0`. -/
theorem Game.jacobian_fieldLin (G : Game) (v w : ℝ) :
    HasFDerivAt G.fieldLin (fderiv ℝ G.fieldLin (v, w)) (v, w) ∧
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (fderiv ℝ G.fieldLin (v, w)).toLinearMap =
      !![0, (G.A.Δ₁ - G.A.Δ₀) * (Real.sigmoid w * (1 - Real.sigmoid w));
        (G.B.Δ₁ - G.B.Δ₀) * (Real.sigmoid v * (1 - Real.sigmoid v)), 0] ∧
    LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ G.fieldLin (v, w)).toLinearMap = 0 := by
  have h := G.hasFDerivAt_fieldLin v w
  rw [h.fderiv]
  exact ⟨h, Hamiltonian.toMatrix_jac _ _, Hamiltonian.trace_jac _ _⟩

/-- Section 3.4, the divergence as printed: "`∇·𝒳_Log = ∂v̇/∂v + ∂ẇ/∂w = 0 + 0 = 0`". -/
theorem Game.partial_fieldLog_diag (G : Game) (v w : ℝ) :
    HasDerivAt (fun v' => (G.fieldLog (v', w)).1) 0 v ∧
    HasDerivAt (fun w' => (G.fieldLog (v, w')).2) 0 w :=
  ⟨hasDerivAt_const (x := v) (vLog G.A.Δ₀ G.A.Δ₁ w),
    hasDerivAt_const (x := w) (vLog G.B.Δ₀ G.B.Δ₁ v)⟩

/-- The same for `𝒳_Lin`: `∂v̇/∂v = 0` and `∂ẇ/∂w = 0`. -/
theorem Game.partial_fieldLin_diag (G : Game) (v w : ℝ) :
    HasDerivAt (fun v' => (G.fieldLin (v', w)).1) 0 v ∧
    HasDerivAt (fun w' => (G.fieldLin (v, w')).2) 0 w :=
  ⟨hasDerivAt_const (x := v) (vLin G.A.Δ₀ G.A.Δ₁ w),
    hasDerivAt_const (x := w) (vLin G.B.Δ₀ G.B.Δ₁ v)⟩

/-! ## The dilogarithm (Proposition 3.3) -/

namespace Hamiltonian

/-- The integrand `ln(1 - t)/t` of the dilogarithm with its removable singularity at `t = 0`
filled in by the limit `-1`: the slope of `t ↦ ln(1 - t)` at `0`. -/
noncomputable def dilogKer : ℝ → ℝ := dslope (fun t => Real.log (1 - t)) 0

lemma hasDerivAt_log_one_sub {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - t)) t := by
  have h := ((hasDerivAt_id t).const_sub 1).log (sub_pos.mpr ht).ne'
  simpa using h

lemma dilogKer_of_ne {t : ℝ} (ht : t ≠ 0) : dilogKer t = Real.log (1 - t) / t := by
  rw [dilogKer, dslope_of_ne _ ht, slope_def_field]
  simp

lemma dilogKer_zero : dilogKer 0 = -1 := by
  rw [dilogKer, dslope_same, (hasDerivAt_log_one_sub zero_lt_one).deriv]
  norm_num

lemma continuousOn_dilogKer : ContinuousOn dilogKer (Iio 1) := by
  rw [dilogKer, continuousOn_dslope (Iio_mem_nhds zero_lt_one)]
  refine ⟨?_, (hasDerivAt_log_one_sub zero_lt_one).differentiableAt⟩
  exact ContinuousOn.log (continuousOn_const.sub continuousOn_id)
    (fun t ht => (sub_pos.mpr (mem_Iio.mp ht)).ne')

/-- The dilogarithm with the continuous integrand: the two integrands differ only at `t = 0`. -/
lemma dilog_eq_integral_ker (x : ℝ) : dilog x = -∫ t in (0:ℝ)..x, dilogKer t := by
  rw [dilog]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0:ℝ)] with t ht _
  rw [dilogKer_of_ne ht]

/-- `Li₂'(x) = -(the extended integrand)(x)` on `(-∞, 1)`. -/
lemma hasDerivAt_dilog_ker {x : ℝ} (hx : x < 1) : HasDerivAt dilog (-dilogKer x) x := by
  have hsub : uIcc 0 x ⊆ Iio 1 := by
    intro t ht
    rcases le_total 0 x with h | h
    · rw [uIcc_of_le h] at ht; exact lt_of_le_of_lt ht.2 hx
    · rw [uIcc_of_ge h] at ht; exact lt_of_le_of_lt ht.2 zero_lt_one
  have hint : IntervalIntegrable dilogKer MeasureTheory.volume 0 x :=
    (continuousOn_dilogKer.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter dilogKer (𝓝 x) MeasureTheory.volume :=
    continuousOn_dilogKer.stronglyMeasurableAtFilter isOpen_Iio x hx
  have hcont : ContinuousAt dilogKer x := continuousOn_dilogKer.continuousAt (Iio_mem_nhds hx)
  have h := (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).neg
  have e : dilog = fun u => -∫ t in (0:ℝ)..u, dilogKer t := funext dilog_eq_integral_ker
  rw [e]
  exact h

end Hamiltonian

/-- The dilogarithm `Li₂(x) = -∫₀ˣ ln(1 - t)/t dt` satisfies `Li₂(0) = 0`. -/
theorem dilog_zero : dilog 0 = 0 := by
  simp [dilog]

/-- The dilogarithm satisfies `Li₂'(x) = -ln(1 - x)/x` for `x < 1`, `x ≠ 0`. -/
theorem hasDerivAt_dilog {x : ℝ} (hx : x < 1) (hx0 : x ≠ 0) :
    HasDerivAt dilog (-Real.log (1 - x) / x) x := by
  have h := Hamiltonian.hasDerivAt_dilog_ker hx
  rw [Hamiltonian.dilogKer_of_ne hx0, ← neg_div] at h
  exact h

/-- `Li₂'(0) = 1` (the value of `-ln(1 - x)/x` at `x → 0`; Lean's `-ln(1 - 0)/0` is `0`, so
this case is stated separately). -/
theorem hasDerivAt_dilog_zero : HasDerivAt dilog 1 0 := by
  have h := Hamiltonian.hasDerivAt_dilog_ker zero_lt_one
  rw [Hamiltonian.dilogKer_zero, neg_neg] at h
  exact h

/-- Proposition 3.3: "`d/dz Li₂(-e^z) = -ln(1 + e^z)`", for every real `z`. -/
theorem hasDerivAt_dilog_neg_exp (z : ℝ) :
    HasDerivAt (fun z => dilog (-Real.exp z)) (-Real.log (1 + Real.exp z)) z := by
  have hez := Real.exp_pos z
  have h1 : -Real.exp z < 1 := by linarith
  have h := (hasDerivAt_dilog h1 (by linarith : -Real.exp z ≠ 0)).comp z
    (Real.hasDerivAt_exp z).neg
  rw [div_mul_cancel₀ _ (neg_ne_zero.mpr hez.ne'), sub_neg_eq_add] at h
  exact h

/-- Proposition 3.3: `S̃(z) = z²/2 + 2 Li₂(-e^z)` is an antiderivative of `s̃`. -/
theorem hasDerivAt_STilde (z : ℝ) : HasDerivAt STilde (sTilde z) z := by
  have h1 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) z z := by
    simpa using (hasDerivAt_pow 2 z).div_const 2
  have h := h1.add ((hasDerivAt_dilog_neg_exp z).const_mul 2)
  have e : z + 2 * -Real.log (1 + Real.exp z) = sTilde z := by unfold sTilde; ring
  rw [e] at h
  exact h

/-- Proposition 3.3, "The additive constant of integration leaves the level sets of `H`
unchanged": every antiderivative of `s̃` is `S̃` plus a constant. -/
theorem STilde_unique {S : ℝ → ℝ} (hS : ∀ z, HasDerivAt S (sTilde z) z) :
    ∃ c, ∀ z, S z = STilde z + c := by
  have hd : ∀ z, HasDerivAt (fun z => S z - STilde z) 0 z := fun z => by
    have := (hS z).sub (hasDerivAt_STilde z)
    rwa [sub_self] at this
  refine ⟨S 0 - STilde 0, fun z => ?_⟩
  have := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) z 0
  linarith

/-! ## Proposition 3.3: `H` is a Hamiltonian and is conserved -/

/-- Section 3.4: `s̃'(w) = y₂ - y₁`. -/
theorem Hamiltonian.hasDerivAt_sTilde (w : ℝ) :
    HasDerivAt sTilde ((1 - Real.sigmoid w) - Real.sigmoid w) w := by
  have h := (hasDerivAt_id' w).sub ((hasDerivAt_splus w).const_mul 2)
  exact h.congr_deriv (by ring)

/-- Section 3.4: the potential `g(z) = μ z² + 2η S̃(z)` of one agent, so that
`H(v, w) = g_A(w) - g_B(v)`. -/
noncomputable def Hamiltonian.gPot (a : Payoffs) (z : ℝ) : ℝ := a.μ * z ^ 2 + 2 * a.η * STilde z

open Hamiltonian in
/-- Section 3.4: "the decomposition `H(v, w) = g_A(w) - g_B(v)` holds with
`g_A(w) = μ_A w² + 2η_A S̃(w)`, `g_B(v) = μ_B v² + 2η_B S̃(v)`". -/
theorem Game.hamLog_eq_gPot (G : Game) (v w : ℝ) : G.hamLog v w = gPot G.A w - gPot G.B v := by
  unfold Game.hamLog gPot; ring

open Hamiltonian in
/-- `g'(z) = 2μ z + 2η s̃(z) = v̇_Log(z)` (eq. (9)). -/
theorem Hamiltonian.hasDerivAt_gPot (a : Payoffs) (z : ℝ) :
    HasDerivAt (gPot a) (vLog a.Δ₀ a.Δ₁ z) z := by
  have h1 : HasDerivAt (fun z : ℝ => a.μ * z ^ 2) (a.μ * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul a.μ
  have h := h1.add ((hasDerivAt_STilde z).const_mul (2 * a.η))
  rw [vLog_eq_eq9]
  exact h.congr_deriv (by ring)

/-- Section 3.4: "`g_A''(w) = 2μ_A + 2η_A s̃'(w) = Δ₁ᴬ y₁ - Δ₀ᴬ y₂`": the derivative of
`v̇_Log = g_A'` written both ways. -/
theorem hasDerivAt_vLog_eq_mu_eta (a : Payoffs) (w : ℝ) :
    HasDerivAt (vLog a.Δ₀ a.Δ₁) (2 * a.μ + 2 * a.η * ((1 - Real.sigmoid w) - Real.sigmoid w)) w ∧
    2 * a.μ + 2 * a.η * ((1 - Real.sigmoid w) - Real.sigmoid w) =
      a.Δ₁ * Real.sigmoid w - a.Δ₀ * (1 - Real.sigmoid w) := by
  have e : 2 * a.μ + 2 * a.η * ((1 - Real.sigmoid w) - Real.sigmoid w) =
      a.Δ₁ * Real.sigmoid w - a.Δ₀ * (1 - Real.sigmoid w) := by
    unfold Payoffs.μ Payoffs.η; ring
  refine ⟨?_, e⟩
  rw [e]
  exact hasDerivAt_vLog _ _ w

/-- Proposition 3.3, first canonical equation: "`v̇ = ∂H/∂w`". -/
theorem Game.hasDerivAt_hamLog_w (G : Game) (v w : ℝ) :
    HasDerivAt (fun w' => G.hamLog v w') (G.fieldLog (v, w)).1 w := by
  simp only [Game.hamLog_eq_gPot]
  exact (Hamiltonian.hasDerivAt_gPot G.A w).sub_const _

/-- Proposition 3.3, second canonical equation: "`ẇ = -∂H/∂v`". -/
theorem Game.hasDerivAt_hamLog_v (G : Game) (v w : ℝ) :
    HasDerivAt (fun v' => G.hamLog v' w) (-(G.fieldLog (v, w)).2) v := by
  simp only [Game.hamLog_eq_gPot]
  exact (Hamiltonian.hasDerivAt_gPot G.B v).const_sub _

namespace Hamiltonian

/-- A *separable* Hamiltonian `H(v, w) = g_A(w) - g_B(v)` with `g_A' = a`, `g_B' = b` is
constant along every solution of `v̇ = a(w)`, `ẇ = b(v)` defined for all real times. -/
theorem sep_conserved {a b gA gB : ℝ → ℝ} (ha : ∀ w, HasDerivAt gA (a w) w)
    (hb : ∀ v, HasDerivAt gB (b v) v) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (decoupled a b (γ t)) t) (t : ℝ) :
    gA (γ t).2 - gB (γ t).1 = gA (γ 0).2 - gB (γ 0).1 := by
  have hd : ∀ s, HasDerivAt (fun s => gA (γ s).2 - gB (γ s).1) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => (γ s).1) (a (γ s).2) s :=
      (hasFDerivAt_fst (p := γ s)).comp_hasDerivAt s (hγ s)
    have h2 : HasDerivAt (fun s => (γ s).2) (b (γ s).1) s :=
      (hasFDerivAt_snd (p := γ s)).comp_hasDerivAt s (hγ s)
    have := ((ha _).comp s h2).sub ((hb _).comp s h1)
    exact this.congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- The same for solutions on `[0, ∞)` (derivative within `[0, ∞)`). -/
theorem sep_conserved_forward {a b gA gB : ℝ → ℝ} (ha : ∀ w, HasDerivAt gA (a w) w)
    (hb : ∀ v, HasDerivAt gB (b v) v) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, 0 ≤ t → HasDerivWithinAt γ (decoupled a b (γ t)) (Ici 0) t) {t : ℝ}
    (ht : 0 ≤ t) : gA (γ t).2 - gB (γ t).1 = gA (γ 0).2 - gB (γ 0).1 := by
  set f : ℝ → ℝ := fun s => gA (γ s).2 - gB (γ s).1
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt f 0 (Ici 0) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun s => (γ s).1) (a (γ s).2) (Ici 0) s :=
      (hasFDerivAt_fst (p := γ s)).comp_hasDerivWithinAt s (hγ s hs)
    have h2 : HasDerivWithinAt (fun s => (γ s).2) (b (γ s).1) (Ici 0) s :=
      (hasFDerivAt_snd (p := γ s)).comp_hasDerivWithinAt s (hγ s hs)
    have := ((ha _).comp_hasDerivWithinAt s h2).sub ((hb _).comp_hasDerivWithinAt s h1)
    exact this.congr_deriv (by ring)
  have hcont : ContinuousOn f (Icc 0 t) := fun s hs =>
    ((hd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  exact constant_of_has_deriv_right_zero hcont
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩

end Hamiltonian

/-- Proposition 3.3, conservation: along every solution `(v(t), w(t))` of eq. (9), defined for
all real times, `H(v(t), w(t)) = H(v(0), w(0))`. -/
theorem Game.hamLog_conserved (G : Game) {v w : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt v (vLog G.A.Δ₀ G.A.Δ₁ (w t)) t ∧
      HasDerivAt w (vLog G.B.Δ₀ G.B.Δ₁ (v t)) t) (t : ℝ) :
    G.hamLog (v t) (w t) = G.hamLog (v 0) (w 0) := by
  have hγ : ∀ t, HasDerivAt (fun s => (v s, w s)) (G.fieldLog (v t, w t)) t :=
    fun t => (hs t).1.prodMk (hs t).2
  have := Hamiltonian.sep_conserved (Hamiltonian.hasDerivAt_gPot G.A)
    (Hamiltonian.hasDerivAt_gPot G.B) hγ t
  simpa only [Game.hamLog_eq_gPot] using this

/-- Proposition 3.3, conservation, for a solution `γ : ℝ → ℝ²` of `γ' = 𝒳_Log(γ)`. -/
theorem Game.hamLog_conserved_curve (G : Game) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (G.fieldLog (γ t)) t) (t : ℝ) :
    G.hamLog (γ t).1 (γ t).2 = G.hamLog (γ 0).1 (γ 0).2 := by
  have := Hamiltonian.sep_conserved (Hamiltonian.hasDerivAt_gPot G.A)
    (Hamiltonian.hasDerivAt_gPot G.B) hγ t
  simpa only [Game.hamLog_eq_gPot] using this

/-- Proposition 3.3, conservation, for the phase flow `φ` of `𝒳_Log`: `H(φ(z, t)) = H(z)`. -/
theorem Game.hamLog_conserved_flow (G : Game) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) (t : ℝ) :
    G.hamLog (φ z t).1 (φ z t).2 = G.hamLog z.1 z.2 := by
  have := G.hamLog_conserved_curve (hφ z).2 t
  rwa [(hφ z).1] at this

/-- **Proposition 3.3** (Closed-form Hamiltonian for the log-linear dynamics). "The log-linear
dynamics (9) of any `2 × 2` bimatrix game [have] the global conserved quantity
`H(v, w) = μ_A w² - μ_B v² + 2η_A S̃(w) - 2η_B S̃(v)`, which is a Hamiltonian for the flow in the
canonical coordinates `(v, w)` (that is, `v̇ = ∂H/∂w` and `ẇ = -∂H/∂v`), where
`S̃(z) = ∫ s̃(z) dz` denotes an antiderivative of the sum-of-log-probabilities function `s̃`;
explicitly, `S̃(z) = z²/2 + 2 Li₂(-e^z)`, where `Li₂` is the dilogarithm (a standard special
function), since `d/dz Li₂(-e^z) = -ln(1 + e^z)`. The additive constant of integration leaves
the level sets of `H` unchanged."

(One verb of the printed sentence is replaced by "[have]".) Here `Li₂(x) = -∫₀ˣ ln(1 - t)/t dt`
(`dilog`), `H` is `Game.hamLog`, and the solutions of eq. (9) are pairs `(v, w)` defined for all
real times; the existence of such solutions (the phase flow) is proved in `Flow.lean`. -/
theorem prop_3_3 (G : Game) :
    (∀ z, HasDerivAt (fun z => dilog (-Real.exp z)) (-Real.log (1 + Real.exp z)) z) ∧
    (∀ z, HasDerivAt STilde (sTilde z) z) ∧
    (∀ S : ℝ → ℝ, (∀ z, HasDerivAt S (sTilde z) z) → ∃ c, ∀ z, S z = STilde z + c) ∧
    (∀ v w, HasDerivAt (fun w' => G.hamLog v w') (vLog G.A.Δ₀ G.A.Δ₁ w) w ∧
      HasDerivAt (fun v' => G.hamLog v' w) (-vLog G.B.Δ₀ G.B.Δ₁ v) v) ∧
    (∀ v w : ℝ → ℝ, (∀ t, HasDerivAt v (vLog G.A.Δ₀ G.A.Δ₁ (w t)) t ∧
        HasDerivAt w (vLog G.B.Δ₀ G.B.Δ₁ (v t)) t) →
      ∀ t, G.hamLog (v t) (w t) = G.hamLog (v 0) (w 0)) :=
  ⟨hasDerivAt_dilog_neg_exp, hasDerivAt_STilde, fun _ hS => STilde_unique hS,
    fun v w => ⟨G.hasDerivAt_hamLog_w v w, G.hasDerivAt_hamLog_v v w⟩,
    fun _ _ hs t => G.hamLog_conserved hs t⟩

/-! ## Remark 3.3: the linear replicator in logit coordinates -/

/-- Remark 3.3: "`v̇ = -Δ₁ᴬ + 4μ_A σ(w)`". -/
theorem vLin_eq_rem33 (a : Payoffs) (w : ℝ) :
    vLin a.Δ₀ a.Δ₁ w = -a.Δ₁ + 4 * a.μ * Real.sigmoid w := by
  unfold vLin Payoffs.μ; ring

/-- Remark 3.3: the potential `4μ ln(1 + e^z) - Δ₁ z` of one agent, so that
`H_Lin(v, w) = gLin_A(w) - gLin_B(v)`. -/
noncomputable def Hamiltonian.gLin (a : Payoffs) (z : ℝ) : ℝ := 4 * a.μ * splus z - a.Δ₁ * z

open Hamiltonian in
/-- `H_Lin(v, w) = gLin_A(w) - gLin_B(v)`. -/
theorem Game.hamLin_eq_gLin (G : Game) (v w : ℝ) : G.hamLin v w = gLin G.A w - gLin G.B v := by
  unfold Game.hamLin gLin splus; ring

open Hamiltonian in
/-- `gLin'(z) = 4μ σ(z) - Δ₁ = v̇_Lin(z)`. -/
theorem Hamiltonian.hasDerivAt_gLin (a : Payoffs) (z : ℝ) :
    HasDerivAt (gLin a) (vLin a.Δ₀ a.Δ₁ z) z := by
  have h := ((hasDerivAt_splus z).const_mul (4 * a.μ)).sub ((hasDerivAt_id' z).const_mul a.Δ₁)
  rw [vLin_eq_rem33]
  exact h.congr_deriv (by ring)

/-- Remark 3.3, first canonical equation for `H_Lin`: "`v̇ = ∂H_Lin/∂w`". -/
theorem Game.hasDerivAt_hamLin_w (G : Game) (v w : ℝ) :
    HasDerivAt (fun w' => G.hamLin v w') (G.fieldLin (v, w)).1 w := by
  simp only [Game.hamLin_eq_gLin]
  exact (Hamiltonian.hasDerivAt_gLin G.A w).sub_const _

/-- Remark 3.3, second canonical equation for `H_Lin`: "`ẇ = -∂H_Lin/∂v`". -/
theorem Game.hasDerivAt_hamLin_v (G : Game) (v w : ℝ) :
    HasDerivAt (fun v' => G.hamLin v' w) (-(G.fieldLin (v, w)).2) v := by
  simp only [Game.hamLin_eq_gLin]
  exact (Hamiltonian.hasDerivAt_gLin G.B v).const_sub _

/-- Remark 3.3: `H_Lin` is conserved along every solution of the linear dynamics in logit
coordinates, `v̇ = v̇_Lin(w)`, `ẇ = ẇ_Lin(v)`, defined for all real times. -/
theorem Game.hamLin_conserved (G : Game) {v w : ℝ → ℝ}
    (hs : ∀ t, HasDerivAt v (vLin G.A.Δ₀ G.A.Δ₁ (w t)) t ∧
      HasDerivAt w (vLin G.B.Δ₀ G.B.Δ₁ (v t)) t) (t : ℝ) :
    G.hamLin (v t) (w t) = G.hamLin (v 0) (w 0) := by
  have hγ : ∀ t, HasDerivAt (fun s => (v s, w s)) (G.fieldLin (v t, w t)) t :=
    fun t => (hs t).1.prodMk (hs t).2
  have := Hamiltonian.sep_conserved (Hamiltonian.hasDerivAt_gLin G.A)
    (Hamiltonian.hasDerivAt_gLin G.B) hγ t
  simpa only [Game.hamLin_eq_gLin] using this

/-- Remark 3.3: `H_Lin` is conserved by the phase flow of `𝒳_Lin`. -/
theorem Game.hamLin_conserved_flow (G : Game) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) (t : ℝ) :
    G.hamLin (φ z t).1 (φ z t).2 = G.hamLin z.1 z.2 := by
  have := Hamiltonian.sep_conserved (Hamiltonian.hasDerivAt_gLin G.A)
    (Hamiltonian.hasDerivAt_gLin G.B) (hφ z).2 t
  simp only [← Game.hamLin_eq_gLin, (hφ z).1] at this
  exact this

/-- Remark 3.3: "as `w → ±∞`, `v̇` approaches the finite limits `-Δ₀ᴬ` (as `w → +∞`)". -/
theorem Hamiltonian.tendsto_vLin_atTop (Δ₀ Δ₁ : ℝ) : Tendsto (vLin Δ₀ Δ₁) atTop (𝓝 (-Δ₀)) := by
  have h := (Real.tendsto_sigmoid_atTop.const_mul (-Δ₀)).sub
    ((tendsto_const_nhds (x := (1 : ℝ)).sub Real.tendsto_sigmoid_atTop).const_mul Δ₁)
  rw [show -Δ₀ * 1 - Δ₁ * (1 - 1) = -Δ₀ by ring] at h
  exact h

/-- Remark 3.3: "and `-Δ₁ᴬ` (as `w → -∞`)". -/
theorem Hamiltonian.tendsto_vLin_atBot (Δ₀ Δ₁ : ℝ) : Tendsto (vLin Δ₀ Δ₁) atBot (𝓝 (-Δ₁)) := by
  have h := (Real.tendsto_sigmoid_atBot.const_mul (-Δ₀)).sub
    ((tendsto_const_nhds (x := (1 : ℝ)).sub Real.tendsto_sigmoid_atBot).const_mul Δ₁)
  rw [show -Δ₀ * 0 - Δ₁ * (1 - 0) = -Δ₁ by ring] at h
  exact h

namespace Hamiltonian

/-- `v̇_Log(-w)` with the incentives exchanged: `v̇_Log(Δ₀, Δ₁; -w) = v̇_Log(Δ₁, Δ₀; w)`. -/
lemma vLog_neg_arg (Δ₀ Δ₁ w : ℝ) : vLog Δ₀ Δ₁ (-w) = vLog Δ₁ Δ₀ w := by
  rw [vLog_eq_splus, vLog_eq_splus, neg_neg]; ring

end Hamiltonian

/-- Remark 3.3, the log-linear velocity is unbounded: for `Δ₁ ≠ 0`, `|v̇_Log(w)| → ∞` as
`w → +∞`. -/
theorem Hamiltonian.tendsto_abs_vLog_atTop {Δ₀ Δ₁ : ℝ} (h1 : Δ₁ ≠ 0) :
    Tendsto (fun w => |vLog Δ₀ Δ₁ w|) atTop atTop := by
  have hlow : Tendsto (fun w => |Δ₁| * w + -(|Δ₀| * Real.log 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (abs_pos.mpr h1) tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [vLog_eq_splus]
  have hp := splus_pos w
  have hn := splus_pos (-w)
  have hlt := lt_splus w
  have hle := splus_le_log_two (neg_nonpos.mpr hw)
  have key := abs_sub_abs_le_abs_sub (Δ₁ * splus w) (-(Δ₀ * splus (-w)))
  rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hn,
    add_comm (Δ₁ * splus w)] at key
  have e1 := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg Δ₁)
  have e2 := mul_le_mul_of_nonneg_left hle (abs_nonneg Δ₀)
  linarith

/-- Remark 3.3: for `Δ₀ ≠ 0`, `|v̇_Log(w)| → ∞` as `w → -∞`. -/
theorem Hamiltonian.tendsto_abs_vLog_atBot {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ ≠ 0) :
    Tendsto (fun w => |vLog Δ₀ Δ₁ w|) atBot atTop := by
  have h := (Hamiltonian.tendsto_abs_vLog_atTop (Δ₀ := Δ₁) h0).comp tendsto_neg_atBot_atTop
  refine h.congr (fun w => ?_)
  simp only [Function.comp, Hamiltonian.vLog_neg_arg]

/-- Remark 3.3, "The log-linear model, by contrast, has `v̇ = 2μ_A w + 2η_A s̃(w)`, which is
unbounded unless the agent is fully indifferent (`Δ₀ᴬ = Δ₁ᴬ = 0`)", as an equivalence: the
velocity is unbounded if and only if `(Δ₀, Δ₁) ≠ (0, 0)`. For `Δ₀ = Δ₁ = 0` it is identically
`0` (`Hamiltonian.vLog_zero_zero`). -/
theorem vLog_unbounded_iff (Δ₀ Δ₁ : ℝ) :
    (¬ ∃ M, ∀ w, |vLog Δ₀ Δ₁ w| ≤ M) ↔ (Δ₀ ≠ 0 ∨ Δ₁ ≠ 0) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h
    refine ⟨0, fun w => ?_⟩
    rw [hc.1, hc.2, vLog]; simp
  · rintro hne ⟨M, hM⟩
    rcases hne with h0 | h1
    · obtain ⟨w, hw⟩ :=
        ((Hamiltonian.tendsto_abs_vLog_atBot (Δ₁ := Δ₁) h0).eventually_gt_atTop M).exists
      linarith [hM w]
    · obtain ⟨w, hw⟩ :=
        ((Hamiltonian.tendsto_abs_vLog_atTop (Δ₀ := Δ₀) h1).eventually_gt_atTop M).exists
      linarith [hM w]

/-- A fully indifferent agent (`Δ₀ = Δ₁ = 0`) has `v̇_Log ≡ 0`, a bounded velocity. -/
theorem Hamiltonian.vLog_zero_zero (w : ℝ) : vLog 0 0 w = 0 := by
  simp [vLog]

/-- **Remark 3.3** (Contrast with the linear replicator in logit coordinates), the formulas:
"`v̇ = -Δ₁ᴬ + 4μ_A σ(w)`, ... whose Hamiltonian is
`H_Lin(v, w) = 4μ_A ln(1 + e^w) - Δ₁ᴬ w - 4μ_B ln(1 + e^v) + Δ₁ᴮ v`, as verified directly from the
canonical equations `v̇ = ∂H_Lin/∂w` and `ẇ = -∂H_Lin/∂v`. This velocity is bounded and
saturating: as `w → ±∞`, `v̇` approaches the finite limits `-Δ₀ᴬ` (as `w → +∞`) and `-Δ₁ᴬ` (as
`w → -∞`) respectively." The contrast with the log-linear velocity is `vLog_unbounded_iff`. -/
theorem rem_3_3 (G : Game) :
    (∀ w, vLin G.A.Δ₀ G.A.Δ₁ w = -G.A.Δ₁ + 4 * G.A.μ * Real.sigmoid w) ∧
    (∀ v w, HasDerivAt (fun w' => G.hamLin v w') (vLin G.A.Δ₀ G.A.Δ₁ w) w ∧
      HasDerivAt (fun v' => G.hamLin v' w) (-vLin G.B.Δ₀ G.B.Δ₁ v) v) ∧
    (∀ w, |vLin G.A.Δ₀ G.A.Δ₁ w| ≤ max |G.A.Δ₀| |G.A.Δ₁|) ∧
    Tendsto (vLin G.A.Δ₀ G.A.Δ₁) atTop (𝓝 (-G.A.Δ₀)) ∧
    Tendsto (vLin G.A.Δ₀ G.A.Δ₁) atBot (𝓝 (-G.A.Δ₁)) :=
  ⟨vLin_eq_rem33 G.A, fun v w => ⟨G.hasDerivAt_hamLin_w v w, G.hasDerivAt_hamLin_v v w⟩,
    abs_vLin_le _ _, Hamiltonian.tendsto_vLin_atTop _ _, Hamiltonian.tendsto_vLin_atBot _ _⟩

/-! ## No interior attractor (Sections 3.4 and 4) -/

namespace Hamiltonian

/-- An orthogonally decoupled field with Lipschitz components is Lipschitz. -/
theorem lipschitzWith_decoupled {a b : ℝ → ℝ} {Ka Kb : ℝ≥0} (ha : LipschitzWith Ka a)
    (hb : LipschitzWith Kb b) : LipschitzWith (max Ka Kb) (decoupled a b) := by
  have h := (ha.comp LipschitzWith.prod_snd).prodMk (hb.comp LipschitzWith.prod_fst)
  rw [mul_one, mul_one] at h
  exact h

/-- `z` attracts a neighbourhood of itself under the flow `φ`: there is a neighbourhood `U` of
`z` such that `φ(p, t) → z` as `t → +∞` for every `p ∈ U`. -/
def AttractsNhd (φ : ℝ × ℝ → ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ U ∈ 𝓝 z, ∀ p ∈ U, Tendsto (φ p) atTop (𝓝 z)

/-- Asymptotic stability of `z` under the flow `φ` (Lyapunov): stable (orbits starting close to
`z` stay close for `t ≥ 0`) and attracting a neighbourhood. -/
def IsAsymptoticallyStable (φ : ℝ × ℝ → ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ p, dist p z < δ → ∀ t, 0 ≤ t → dist (φ p t) z < ε) ∧ AttractsNhd φ z

/-- The core argument. Let `H(v, w) = g_A(w) - g_B(v)` with `g_A' = a`, `g_B' = b`, and let the
field `(v, w) ↦ (a(w), b(v))` be Lipschitz. Then every neighbourhood `U` of any point `z`
contains a point `p` from which no forward solution converges to `z`.

Either `H` takes a value `H(p) ≠ H(z)` on `U`, and then `H(γ(t)) = H(p)` along every solution from
`p` rules out `γ(t) → z` by continuity of `H`; or `H` is constant on `U`, and then the field
vanishes at an interior point `p ≠ z` of `U` (the partial derivatives of `H` vanish there), and
by uniqueness the only solution from `p` is constant. -/
theorem sep_no_attractor {a b gA gB : ℝ → ℝ} (ha : ∀ w, HasDerivAt gA (a w) w)
    (hb : ∀ v, HasDerivAt gB (b v) v) {K : ℝ≥0} (hL : LipschitzWith K (decoupled a b))
    (z : ℝ × ℝ) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 z) :
    ∃ p ∈ U, ∀ γ : ℝ → ℝ × ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt γ (decoupled a b (γ t)) (Ici 0) t) → γ 0 = p →
      ¬ Tendsto γ atTop (𝓝 z) := by
  set H : ℝ × ℝ → ℝ := fun q => gA q.2 - gB q.1 with hHdef
  have hcA : Continuous gA := continuous_iff_continuousAt.mpr fun w => (ha w).continuousAt
  have hcB : Continuous gB := continuous_iff_continuousAt.mpr fun v => (hb v).continuousAt
  have hHc : Continuous H := (hcA.comp continuous_snd).sub (hcB.comp continuous_fst)
  by_cases hconst : ∃ p ∈ U, H p ≠ H z
  · obtain ⟨p, hpU, hp⟩ := hconst
    refine ⟨p, hpU, fun γ hγ h0 hlim => hp ?_⟩
    have hcons : ∀ t, 0 ≤ t → H (γ t) = H p := fun t ht => by
      rw [← h0]; exact sep_conserved_forward ha hb hγ ht
    have h1 : Tendsto (fun t => H (γ t)) atTop (𝓝 (H z)) := (hHc.tendsto z).comp hlim
    have h2 : Tendsto (fun t => H (γ t)) atTop (𝓝 (H p)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hcons t ht).symm
    exact tendsto_nhds_unique h2 h1
  · push Not at hconst
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    set p : ℝ × ℝ := (z.1 + ε / 2, z.2) with hpdef
    have hpball : p ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, hpdef]
      simp only [add_sub_cancel_left, sub_self, abs_zero]
      rw [abs_of_pos (half_pos hε)]
      exact max_lt (half_lt_self hε) hε
    have hpz : p ≠ z := by
      intro h
      have := congrArg Prod.fst h
      rw [hpdef] at this
      simp only at this
      linarith [half_pos hε]
    have hUp : U ∈ 𝓝 p := Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hpball) hball
    have hX : decoupled a b p = 0 := by
      have hw : (fun w' => H (p.1, w')) =ᶠ[𝓝 p.2] fun _ => H z := by
        have ht : Tendsto (fun w' => (p.1, w')) (𝓝 p.2) (𝓝 p) :=
          ((continuous_const.prodMk continuous_id).tendsto p.2)
        filter_upwards [ht hUp] with w' hw'
        exact hconst _ hw'
      have hv : (fun v' => H (v', p.2)) =ᶠ[𝓝 p.1] fun _ => H z := by
        have ht : Tendsto (fun v' => (v', p.2)) (𝓝 p.1) (𝓝 p) :=
          ((continuous_id.prodMk continuous_const).tendsto p.1)
        filter_upwards [ht hUp] with v' hv'
        exact hconst _ hv'
      have d1 : HasDerivAt (fun w' => H (p.1, w')) (a p.2) p.2 := (ha p.2).sub_const (gB p.1)
      have d2 : HasDerivAt (fun v' => H (v', p.2)) (-b p.1) p.1 := (hb p.1).const_sub (gA p.2)
      have e1 : a p.2 = 0 := d1.unique ((hasDerivAt_const p.2 (H z)).congr_of_eventuallyEq hw)
      have e2 : -b p.1 = 0 := d2.unique ((hasDerivAt_const p.1 (H z)).congr_of_eventuallyEq hv)
      simp only [decoupled, e1, neg_eq_zero.mp e2, Prod.mk_zero_zero]
    refine ⟨p, hball hpball, fun γ hγ h0 hlim => hpz ?_⟩
    have heq : ∀ t, 0 ≤ t → γ t = p := by
      intro t ht
      have hfc : ContinuousOn γ (Icc 0 t) := fun s hs =>
        ((hγ s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
      have hf' : ∀ s ∈ Ico (0:ℝ) t,
          HasDerivWithinAt γ ((fun _ => decoupled a b) s (γ s)) (Ici s) s := fun s hs =>
        (hγ s hs.1).mono (Ici_subset_Ici.mpr hs.1)
      have hg' : ∀ s ∈ Ico (0:ℝ) t,
          HasDerivWithinAt (fun _ => p) ((fun _ => decoupled a b) s p) (Ici s) s := by
        intro s _
        simp only [hX]
        exact hasDerivWithinAt_const s _ p
      exact ODE_solution_unique (fun _ => hL) hfc hf' continuousOn_const hg' h0 ⟨ht, le_rfl⟩
    have hp : Tendsto γ atTop (𝓝 p) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (heq t ht).symm
    exact tendsto_nhds_unique hp hlim

end Hamiltonian

/-- The log-linear field `𝒳_Log` is globally Lipschitz. -/
theorem Hamiltonian.lipschitzWith_fieldLog (G : Game) :
    LipschitzWith (max (max |G.A.Δ₀| |G.A.Δ₁|).toNNReal (max |G.B.Δ₀| |G.B.Δ₁|).toNNReal)
      G.fieldLog :=
  Hamiltonian.lipschitzWith_decoupled (lipschitzWith_vLog _ _) (lipschitzWith_vLog _ _)

/-- The linear field `𝒳_Lin` is globally Lipschitz. -/
theorem Hamiltonian.lipschitzWith_fieldLin (G : Game) :
    LipschitzWith (max |G.A.Δ₁ - G.A.Δ₀|.toNNReal |G.B.Δ₁ - G.B.Δ₀|.toNNReal) G.fieldLin :=
  Hamiltonian.lipschitzWith_decoupled (lipschitzWith_vLin _ _) (lipschitzWith_vLin _ _)

/-! DEVIATION (Section 3.4, "The flow therefore preserves area in the `(v, w)` plane, and no
interior rest point can be asymptotically stable"): the paper derives the second clause from area
preservation (Liouville's theorem, absent from Mathlib; area preservation itself is not
formalised). Here it is derived from the conservation of `H` (Proposition 3.3) and the uniqueness
of solutions of a Lipschitz field. The conclusion is stronger than printed: no point of the
log-odds plane, rest point or not, isolated or not, attracts a neighbourhood of itself, under
either the log-linear or the linear flow. The theorems quantify over all solutions (or over the
phase flow); their existence is proved in `Flow.lean`. -/

/-- Section 3.4, "no interior rest point can be asymptotically stable", and Section 4, "no
choice of payoffs produces an interior attractor", for the log-linear dynamics (9) of every
`2 × 2` game: every neighbourhood `U` of every point `z` of the log-odds plane contains a point
`p` from which no solution on `[0, ∞)` converges to `z`. -/
theorem Game.no_attractor_log (G : Game) (z : ℝ × ℝ) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 z) :
    ∃ p ∈ U, ∀ γ : ℝ → ℝ × ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt γ (G.fieldLog (γ t)) (Ici 0) t) → γ 0 = p →
      ¬ Tendsto γ atTop (𝓝 z) :=
  Hamiltonian.sep_no_attractor (Hamiltonian.hasDerivAt_gPot G.A) (Hamiltonian.hasDerivAt_gPot G.B)
    (Hamiltonian.lipschitzWith_fieldLog G) z hU

/-- The same for the linear dynamics in logit coordinates (Remark 3.3), from the conservation of
`H_Lin`. -/
theorem Game.no_attractor_lin (G : Game) (z : ℝ × ℝ) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 z) :
    ∃ p ∈ U, ∀ γ : ℝ → ℝ × ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt γ (G.fieldLin (γ t)) (Ici 0) t) → γ 0 = p →
      ¬ Tendsto γ atTop (𝓝 z) :=
  Hamiltonian.sep_no_attractor (Hamiltonian.hasDerivAt_gLin G.A) (Hamiltonian.hasDerivAt_gLin G.B)
    (Hamiltonian.lipschitzWith_fieldLin G) z hU

/-- Section 3.4: "no interior rest point can be asymptotically stable", for the phase flow of
eq. (9): no point of the log-odds plane attracts a neighbourhood of itself. (The phase flow
exists: see `Flow.lean`.) -/
theorem Game.not_attractsNhd_log (G : Game) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) : ¬ Hamiltonian.AttractsNhd φ z := by
  rintro ⟨U, hU, hatt⟩
  obtain ⟨p, hpU, hp⟩ := G.no_attractor_log z hU
  exact hp (φ p) (fun t _ => ((hφ p).2 t).hasDerivWithinAt) (hφ p).1 (hatt p hpU)

/-- Section 3.4: "no interior rest point can be asymptotically stable" (log-linear flow). -/
theorem Game.not_isAsymptoticallyStable_log (G : Game) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) : ¬ Hamiltonian.IsAsymptoticallyStable φ z :=
  fun h => G.not_attractsNhd_log hφ z h.2

/-- The same for the linear flow (Remark 3.3). -/
theorem Game.not_attractsNhd_lin (G : Game) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) : ¬ Hamiltonian.AttractsNhd φ z := by
  rintro ⟨U, hU, hatt⟩
  obtain ⟨p, hpU, hp⟩ := G.no_attractor_lin z hU
  exact hp (φ p) (fun t _ => ((hφ p).2 t).hasDerivWithinAt) (hφ p).1 (hatt p hpU)

/-- The same for the linear flow (Remark 3.3). -/
theorem Game.not_isAsymptoticallyStable_lin (G : Game) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) : ¬ Hamiltonian.IsAsymptoticallyStable φ z :=
  fun h => G.not_attractsNhd_lin hφ z h.2

end DominanceInversion

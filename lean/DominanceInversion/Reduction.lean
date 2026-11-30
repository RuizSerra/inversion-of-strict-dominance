import DominanceInversion.LogOdds

/-!
# Two-action games in log-odds coordinates (Section 3.2)

The reduction of the coupled replicator dynamics eq. (3) for a `2 × 2` game to a planar,
orthogonally decoupled system `v̇ = v̇(w)`, `ẇ = ẇ(v)` in log-odds coordinates (Section 3.2).
Strategy 1 of the paper is index `0` of `Fin 2`; each agent's matrix is written from its own
perspective, `Payoffs.toMatrix = [[R, S], [T, P]]`.

* `Reduction.replicatorField_zero`, `Reduction.replicatorField_zero_eq`,
  `Reduction.mul_one_sub_pos`: "In the probability coordinate the same velocity reads
  `ẋ₁ = x₁(1 - x₁) v̇` ... The factor `x₁(1 - x₁)` is strictly positive" (Section 3.2).
  `Reduction.replicatorField_one`: `ẋ₂ ∝ (Ay)₂ - (Ay)₁` (before Definition 3.2).
* `Reduction.linFit_sub`, `Reduction.logFit_sub`: the two velocities displayed before
  Theorem 3.1, `v̇_Lin = -Δ₀ y₁ - Δ₁ y₂` and `v̇_Log = -Δ₀ ln y₁ - Δ₁ ln y₂`, for `v̇ = f₁ᴬ - f₂ᴬ`.
  `Reduction.linFit_sub_sig`, `Reduction.logFit_sub_sig`, `Reduction.linFit_sub_eq_vLin`,
  `Reduction.logFit_sub_eq_vLog`: "the velocity `v̇ = f₁ᴬ(y) - f₂ᴬ(y)` depends only on the
  opponent's coordinate `w`": it is `vLin Δ₀ Δ₁ w`, resp. `vLog Δ₀ Δ₁ w`. The same lemmas, applied
  to `G.B`, give `ẇ` for agent B.
* `Reduction.sign_xdot_lin`, `Reduction.sign_xdot_log`: "its sign is set by `y₁` alone on the
  interior".
* `Reduction.sTilde_eq_log_add`, `Reduction.vLog_eq_half`, `Reduction.vLog_eq_eq9`,
  `Reduction.fieldLog_eq_eq9`: Section 3.3 up to eq. (9): `s̃(w) = ln(y₁ y₂)`,
  `v̇ = ½(Δ₁ - Δ₀) w - ½(Δ₀ + Δ₁) s`, and the coupled system eq. (9).
* `Reduction.gauge_toMatrix`, `Reduction.gauge_toMatrix_offDiag`: Definition 3.2 and the sentence
  after it: subtracting `T` from the first column and `S` from the second is the gauge
  transformation `A + 𝟏cᵀ` with `c = (-T, -S)`, and it leaves `diag(-Δ₀, Δ₁)`.
  `Reduction.linFit_gauge_sub`, `Reduction.logFit_gauge_sub`: the gauge does not change the
  velocities. `Reduction.boundary_incentive_zero`, `Reduction.boundary_incentive_one`,
  `Reduction.tendsto_vLin_atTop`, `Reduction.tendsto_vLin_atBot`: eq. (7), `Δ₀`, `Δ₁` are the
  incentives to play Strategy 2 against pure Strategy 1 (`y₂ → 0`) and pure Strategy 2
  (`y₂ → 1`).
* `Reduction.isLinSolution_iff`, `Reduction.isLogSolution_iff`: an interior trajectory `(x, y)`
  of eq. (3) on a set of times `s` (for instance `ℝ`, or `[0, ∞)` with one-sided derivative at
  `0`) is the same as a solution `(v, w) = (ℓ(x), ℓ(y))` of the reduced system on `s`;
  `Reduction.isLinSolution_sig_iff`, `Reduction.isLogSolution_sig_iff`: conversely a solution
  `(v, w)` of the reduced system gives the interior trajectory `(σ(v), σ(w))`.
  `Reduction.isLinSolution_univ_iff'`, `Reduction.isLogSolution_univ_iff'`,
  `Reduction.isLinSolution_univ_iff`, `Reduction.isLogSolution_univ_iff` and the `_field`
  versions: the same for all real times, with two-sided derivatives, as the vector fields
  `Game.fieldLin`, `Game.fieldLog`.
-/

open Set Filter Topology

namespace DominanceInversion

namespace Reduction

open LogOdds

/-! ### The two-action replicator field -/

/-- `ẋ₁ = x₁ x₂ (f₁ - f₂)` for two actions. -/
lemma replicatorField_zero (f x : Fin 2 → ℝ) (hs : x 0 + x 1 = 1) :
    replicatorField f x 0 = x 0 * x 1 * (f 0 - f 1) := by
  simp only [replicatorField, Fin.sum_univ_two]
  linear_combination (-(x 0) * f 0) * hs

/-- `ẋ₂ = x₁ x₂ (f₂ - f₁)` for two actions: before Definition 3.2, "`ẋ₂ ∝ (Ay)₂ - (Ay)₁`". -/
lemma replicatorField_one (f x : Fin 2 → ℝ) (hs : x 0 + x 1 = 1) :
    replicatorField f x 1 = -(x 0 * x 1 * (f 0 - f 1)) := by
  simp only [replicatorField, Fin.sum_univ_two]
  linear_combination (-(x 1) * f 1) * hs

/-- Section 3.2: "In the probability coordinate the same velocity reads `ẋ₁ = x₁(1 - x₁) v̇`",
with `v̇ = f₁ - f₂`. -/
theorem replicatorField_zero_eq (f : Fin 2 → ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ openSimplex (Fin 2)) :
    replicatorField f x 0 = x 0 * (1 - x 0) * (f 0 - f 1) := by
  obtain ⟨-, -, hs⟩ := mem_openSimplex_iff.1 hx
  rw [replicatorField_zero f x hs, show x 1 = 1 - x 0 by linarith]

/-- Section 3.2: "The factor `x₁(1 - x₁)` is strictly positive". -/
theorem mul_one_sub_pos {x : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2)) :
    0 < x 0 * (1 - x 0) := by
  obtain ⟨h0, h1, hs⟩ := mem_openSimplex_iff.1 hx
  exact mul_pos h0 (by linarith)

/-! ### The velocities before Theorem 3.1 -/

/-- The linear velocity before Theorem 3.1: `v̇_Lin = f₁ - f₂ = -Δ₀ y₁ - Δ₁ y₂` for the matrix
`[[R, S], [T, P]]`. -/
theorem linFit_sub (a : Payoffs) (y : Fin 2 → ℝ) :
    linFit a.toMatrix y 0 - linFit a.toMatrix y 1 = -a.Δ₀ * y 0 - a.Δ₁ * y 1 := by
  simp [linFit, Payoffs.toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Payoffs.Δ₀,
    Payoffs.Δ₁]
  ring

/-- The log-linear velocity before Theorem 3.1: `v̇_Log = f₁ - f₂ = -Δ₀ ln y₁ - Δ₁ ln y₂`. -/
theorem logFit_sub (a : Payoffs) (y : Fin 2 → ℝ) :
    logFit a.toMatrix y 0 - logFit a.toMatrix y 1 =
      -a.Δ₀ * Real.log (y 0) - a.Δ₁ * Real.log (y 1) := by
  simp [logFit, Payoffs.toMatrix, Fin.sum_univ_two, Payoffs.Δ₀, Payoffs.Δ₁]
  ring

/-- Section 3.2: the linear velocity `v̇ = f₁ᴬ(y) - f₂ᴬ(y)` at `y = (σ(w), 1 - σ(w))` is
`vLin Δ₀ Δ₁ w`, a function of the opponent's log-odds `w` alone. -/
theorem linFit_sub_sig (a : Payoffs) (w : ℝ) :
    linFit a.toMatrix (sig w) 0 - linFit a.toMatrix (sig w) 1 = vLin a.Δ₀ a.Δ₁ w := by
  rw [linFit_sub]
  rfl

/-- Section 3.2: the log-linear velocity `v̇ = f₁ᴬ(y) - f₂ᴬ(y)` at `y = (σ(w), 1 - σ(w))` is
`vLog Δ₀ Δ₁ w`, a function of the opponent's log-odds `w` alone. -/
theorem logFit_sub_sig (a : Payoffs) (w : ℝ) :
    logFit a.toMatrix (sig w) 0 - logFit a.toMatrix (sig w) 1 = vLog a.Δ₀ a.Δ₁ w := by
  rw [logFit_sub]
  rfl

/-- The linear velocity at an interior `y`, as a function of `w = ℓ(y)`. -/
theorem linFit_sub_eq_vLin (a : Payoffs) {y : Fin 2 → ℝ} (hy : y ∈ openSimplex (Fin 2)) :
    linFit a.toMatrix y 0 - linFit a.toMatrix y 1 = vLin a.Δ₀ a.Δ₁ (lodds y) := by
  conv_lhs => rw [← sig_lodds hy]
  exact linFit_sub_sig a _

/-- The log-linear velocity at an interior `y`, as a function of `w = ℓ(y)`. -/
theorem logFit_sub_eq_vLog (a : Payoffs) {y : Fin 2 → ℝ} (hy : y ∈ openSimplex (Fin 2)) :
    logFit a.toMatrix y 0 - logFit a.toMatrix y 1 = vLog a.Δ₀ a.Δ₁ (lodds y) := by
  conv_lhs => rw [← sig_lodds hy]
  exact logFit_sub_sig a _

/-- Agent B, with its matrix written from B's perspective: `ẇ = f₁ᴮ(x) - f₂ᴮ(x)` is
`vLin Δ₀ᴮ Δ₁ᴮ v`. -/
theorem linFit_sub_sig_B (G : Game) (v : ℝ) :
    linFit G.B.toMatrix (sig v) 0 - linFit G.B.toMatrix (sig v) 1 = vLin G.B.Δ₀ G.B.Δ₁ v :=
  linFit_sub_sig G.B v

/-- Agent B, with its matrix written from B's perspective: `ẇ = f₁ᴮ(x) - f₂ᴮ(x)` is
`vLog Δ₀ᴮ Δ₁ᴮ v`. -/
theorem logFit_sub_sig_B (G : Game) (v : ℝ) :
    logFit G.B.toMatrix (sig v) 0 - logFit G.B.toMatrix (sig v) 1 = vLog G.B.Δ₀ G.B.Δ₁ v :=
  logFit_sub_sig G.B v

/-! ### Section 3.3: the velocities in the form of eq. (9) -/

/-- Section 3.3: `s̃(w) = ln(y₁ y₂)` for `y = (σ(w), 1 - σ(w))`. -/
theorem sTilde_eq_log_add (w : ℝ) :
    sTilde w = Real.log (Real.sigmoid w) + Real.log (1 - Real.sigmoid w) := by
  have h := splus_eq_add_splus_neg w
  have hs : sTilde w = w - 2 * splus w := rfl
  rw [hs, log_sigmoid, log_one_sub_sigmoid]
  linarith

/-- Section 3.3, first display: with `s = ln y₁ + ln y₂`,
`v̇ = -Δ₀ ln y₁ - Δ₁ ln y₂ = ½(Δ₁ - Δ₀) w - ½(Δ₀ + Δ₁) s`. -/
theorem vLog_eq_half (Δ₀ Δ₁ w : ℝ) :
    vLog Δ₀ Δ₁ w = (Δ₁ - Δ₀) / 2 * w - (Δ₀ + Δ₁) / 2 * sTilde w := by
  have h := log_sigmoid_sub_log_one_sub w
  rw [sTilde_eq_log_add]
  unfold vLog
  linear_combination (-(Δ₀ - Δ₁) / 2) * h

/-- eq. (9): `v̇ = 2 μ w + 2 η s̃(w)`, with `μ`, `η` of eq. (10). -/
theorem vLog_eq_eq9 (a : Payoffs) (w : ℝ) :
    vLog a.Δ₀ a.Δ₁ w = 2 * a.μ * w + 2 * a.η * sTilde w := by
  rw [vLog_eq_half]
  simp only [Payoffs.μ, Payoffs.η]
  ring

/-- eq. (9): the log-linear field is `(2 μ_A w + 2 η_A s̃(w), 2 μ_B v + 2 η_B s̃(v))`. -/
theorem fieldLog_eq_eq9 (G : Game) (z : ℝ × ℝ) :
    G.fieldLog z =
      (2 * G.A.μ * z.2 + 2 * G.A.η * sTilde z.2, 2 * G.B.μ * z.1 + 2 * G.B.η * sTilde z.1) := by
  simp only [Game.fieldLog, decoupled, vLog_eq_eq9]

/-! ### The sign of `ẋ₁` -/

/-- Section 3.2: on the interior the sign of `ẋ₁` (linear model) is the sign of
`-Δ₀ y₁ - Δ₁ (1 - y₁)`: it does not depend on `x` and is set by `y₁` alone. -/
theorem sign_xdot_lin (a : Payoffs) {x y : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2))
    (hy : y ∈ openSimplex (Fin 2)) :
    SignType.sign (replicatorField (linFit a.toMatrix y) x 0) =
      SignType.sign (-a.Δ₀ * y 0 - a.Δ₁ * (1 - y 0)) := by
  obtain ⟨-, -, hs⟩ := mem_openSimplex_iff.1 hy
  rw [replicatorField_zero_eq _ hx, linFit_sub, sign_mul, sign_pos (mul_one_sub_pos hx), one_mul,
    show y 1 = 1 - y 0 by linarith]

/-- Section 3.2: on the interior the sign of `ẋ₁` (log-linear model) is the sign of
`-Δ₀ ln y₁ - Δ₁ ln (1 - y₁)`: it does not depend on `x` and is set by `y₁` alone. -/
theorem sign_xdot_log (a : Payoffs) {x y : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2))
    (hy : y ∈ openSimplex (Fin 2)) :
    SignType.sign (replicatorField (logFit a.toMatrix y) x 0) =
      SignType.sign (-a.Δ₀ * Real.log (y 0) - a.Δ₁ * Real.log (1 - y 0)) := by
  obtain ⟨-, -, hs⟩ := mem_openSimplex_iff.1 hy
  rw [replicatorField_zero_eq _ hx, logFit_sub, sign_mul, sign_pos (mul_one_sub_pos hx), one_mul,
    show y 1 = 1 - y 0 by linarith]

/-! ### Definition 3.2: boundary incentives and the gauge -/

/-- Definition 3.2 and the sentence after it: "Subtracting `T_i` from the first column of
agent `i`'s payoff matrix and `S_i` from the second is a gauge transformation (§2.3). It sets the
off-diagonal entries to zero and leaves the diagonal matrix `diag(-Δ₀ⁱ, Δ₁ⁱ)`." For
`[[R, S], [T, P]]` and `c = (-T, -S)`: `A + 𝟏cᵀ = [[R - T, 0], [0, P - S]] = diag(-Δ₀, Δ₁)`. -/
theorem gauge_toMatrix (a : Payoffs) :
    gauge a.toMatrix ![-a.T, -a.S] = Matrix.diagonal ![-a.Δ₀, a.Δ₁] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gauge, Payoffs.toMatrix, Payoffs.Δ₀, Payoffs.Δ₁, Matrix.diagonal] <;> ring

/-- The off-diagonal entries that vanish are `(1, 2)` (`S - S`) and `(2, 1)` (`T - T`). -/
theorem gauge_toMatrix_offDiag (a : Payoffs) :
    gauge a.toMatrix ![-a.T, -a.S] 0 1 = 0 ∧ gauge a.toMatrix ![-a.T, -a.S] 1 0 = 0 := by
  simp [gauge, Payoffs.toMatrix]

/-- The gauge `A ↦ A + 𝟏cᵀ` does not change the linear velocity `f₁ - f₂`. -/
theorem linFit_gauge_sub (A : Matrix (Fin 2) (Fin 2) ℝ) (c y : Fin 2 → ℝ) :
    linFit (gauge A c) y 0 - linFit (gauge A c) y 1 = linFit A y 0 - linFit A y 1 := by
  simp [linFit, gauge, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The gauge `A ↦ A + 𝟏cᵀ` does not change the log-linear velocity `f₁ - f₂`. -/
theorem logFit_gauge_sub (A : Matrix (Fin 2) (Fin 2) ℝ) (c y : Fin 2 → ℝ) :
    logFit (gauge A c) y 0 - logFit (gauge A c) y 1 = logFit A y 0 - logFit A y 1 := by
  simp [logFit, gauge, Fin.sum_univ_two]
  ring

/-- Definition 3.2, eq. (7): `Δ₀ = T - R` is the incentive `f₂ - f₁` to play Strategy 2 when the
opponent plays pure Strategy 1. -/
theorem boundary_incentive_zero (a : Payoffs) :
    linFit a.toMatrix (Pi.single 0 1) 1 - linFit a.toMatrix (Pi.single 0 1) 0 = a.Δ₀ := by
  simp [linFit, Payoffs.toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Payoffs.Δ₀]

/-- Definition 3.2, eq. (7): `Δ₁ = P - S` is the incentive `f₂ - f₁` to play Strategy 2 when the
opponent plays pure Strategy 2. -/
theorem boundary_incentive_one (a : Payoffs) :
    linFit a.toMatrix (Pi.single 1 1) 1 - linFit a.toMatrix (Pi.single 1 1) 0 = a.Δ₁ := by
  simp [linFit, Payoffs.toMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Payoffs.Δ₁]

/-- Before Definition 3.2: the linear velocity tends to `-Δ₀` as `y₂ → 0` (`w → +∞`). -/
theorem tendsto_vLin_atTop (Δ₀ Δ₁ : ℝ) : Tendsto (vLin Δ₀ Δ₁) atTop (𝓝 (-Δ₀)) := by
  have h : Tendsto (fun w => -Δ₀ * Real.sigmoid w - Δ₁ * (1 - Real.sigmoid w)) atTop
      (𝓝 (-Δ₀ * 1 - Δ₁ * (1 - 1))) :=
    (Real.tendsto_sigmoid_atTop.const_mul (-Δ₀)).sub
      ((tendsto_const_nhds.sub Real.tendsto_sigmoid_atTop).const_mul Δ₁)
  rw [show -Δ₀ * 1 - Δ₁ * (1 - 1) = -Δ₀ by ring] at h
  exact h

/-- Before Definition 3.2: the linear velocity tends to `-Δ₁` as `y₂ → 1` (`w → -∞`). -/
theorem tendsto_vLin_atBot (Δ₀ Δ₁ : ℝ) : Tendsto (vLin Δ₀ Δ₁) atBot (𝓝 (-Δ₁)) := by
  have h : Tendsto (fun w => -Δ₀ * Real.sigmoid w - Δ₁ * (1 - Real.sigmoid w)) atBot
      (𝓝 (-Δ₀ * 0 - Δ₁ * (1 - 0))) :=
    (Real.tendsto_sigmoid_atBot.const_mul (-Δ₀)).sub
      ((tendsto_const_nhds.sub Real.tendsto_sigmoid_atBot).const_mul Δ₁)
  rw [show -Δ₀ * 0 - Δ₁ * (1 - 0) = -Δ₁ by ring] at h
  exact h

/-! ### Chain rules between the simplex and the log-odds line -/

/-- Along a curve in the open simplex that follows the replicator field of `f`, the log-odds
`ℓ(x)` has derivative `f₁ - f₂`. -/
lemma hasDerivWithinAt_lodds {x : ℝ → Fin 2 → ℝ} {f : Fin 2 → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : x t ∈ openSimplex (Fin 2)) (h : HasDerivWithinAt x (replicatorField f (x t)) s t) :
    HasDerivWithinAt (fun t => lodds (x t)) (f 0 - f 1) s t := by
  obtain ⟨h0, h1, hs⟩ := mem_openSimplex_iff.1 hx
  have d0 := hasDerivWithinAt_pi.1 h 0
  have d1 := hasDerivWithinAt_pi.1 h 1
  have hq := (d0.div d1 h1.ne').log (div_pos h0 h1).ne'
  refine hq.congr_deriv ?_
  simp only [Pi.div_apply]
  rw [replicatorField_zero f _ hs, replicatorField_one f _ hs]
  field_simp
  linear_combination (f 0 - f 1) * hs

/-- Conversely, if `v` has derivative `c` and `f₁ - f₂ = c`, the curve `(σ(v), 1 - σ(v))`
follows the replicator field of `f`. -/
lemma hasDerivWithinAt_sig {v : ℝ → ℝ} {c : ℝ} {f : Fin 2 → ℝ} {s : Set ℝ} {t : ℝ}
    (hv : HasDerivWithinAt v c s t) (hf : f 0 - f 1 = c) :
    HasDerivWithinAt (fun t => sig (v t)) (replicatorField f (sig (v t))) s t := by
  have hσ := (Real.hasDerivAt_sigmoid (v t)).comp_hasDerivWithinAt t hv
  have hsum : sig (v t) 0 + sig (v t) 1 = 1 := by simp
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · show HasDerivWithinAt (fun t => sig (v t) 0) (replicatorField f (sig (v t)) 0) s t
    rw [replicatorField_zero f _ hsum, hf]
    exact hσ.congr_deriv (by simp)
  · show HasDerivWithinAt (fun t => sig (v t) 1) (replicatorField f (sig (v t)) 1) s t
    rw [replicatorField_one f _ hsum, hf]
    exact (hσ.const_sub 1).congr_deriv (by simp)

/-! ### Interior trajectories of eq. (3) and solutions of the reduced system -/

/-- Interior trajectories of eq. (3) for two actions, for any fitnesses whose differences
`f₁ᴬ - f₂ᴬ` and `f₁ᴮ - f₂ᴮ` are functions `a(w)`, `b(v)` of the opponent's log-odds, are the
solutions `(v, w) = (ℓ(x), ℓ(y))` of `v̇ = a(w)`, `ẇ = b(v)`, on any set of times `s`. -/
theorem isCoupledSolution_iff {fA fB : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ} {a b : ℝ → ℝ}
    (hA : ∀ x y, x ∈ openSimplex (Fin 2) → y ∈ openSimplex (Fin 2) →
      fA x y 0 - fA x y 1 = a (lodds y))
    (hB : ∀ x y, x ∈ openSimplex (Fin 2) → y ∈ openSimplex (Fin 2) →
      fB x y 0 - fB x y 1 = b (lodds x))
    (s : Set ℝ) (x y : ℝ → Fin 2 → ℝ) :
    IsCoupledSolution fA fB s x y ↔
      (∀ t ∈ s, x t ∈ openSimplex (Fin 2) ∧ y t ∈ openSimplex (Fin 2)) ∧
      ∀ t ∈ s, HasDerivWithinAt (fun t => lodds (x t)) (a (lodds (y t))) s t ∧
        HasDerivWithinAt (fun t => lodds (y t)) (b (lodds (x t))) s t := by
  constructor
  · intro h
    refine ⟨h.interior, fun t ht => ?_⟩
    obtain ⟨hx, hy⟩ := h.interior t ht
    refine ⟨?_, ?_⟩
    · rw [← hA _ _ hx hy]
      exact hasDerivWithinAt_lodds hx (h.derivA t ht)
    · rw [← hB _ _ hx hy]
      exact hasDerivWithinAt_lodds hy (h.derivB t ht)
  · rintro ⟨hint, hder⟩
    refine ⟨hint, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨hx, hy⟩ := hint t ht
      have h1 := hasDerivWithinAt_sig (hder t ht).1 (hA _ _ hx hy)
      rw [sig_lodds hx] at h1
      exact h1.congr_of_mem (fun u hu => (sig_lodds (hint u hu).1).symm) ht
    · obtain ⟨hx, hy⟩ := hint t ht
      have h1 := hasDerivWithinAt_sig (hder t ht).2 (hB _ _ hx hy)
      rw [sig_lodds hy] at h1
      exact h1.congr_of_mem (fun u hu => (sig_lodds (hint u hu).2).symm) ht

/-- Section 3.2, linear model: `(x, y)` is an interior trajectory of the bimatrix replicator
equations on `s` iff `(v, w) = (ℓ(x), ℓ(y))` solves `v̇ = v̇_Lin(w)`, `ẇ = ẇ_Lin(v)` on `s`. -/
theorem isLinSolution_iff (G : Game) (s : Set ℝ) (x y : ℝ → Fin 2 → ℝ) :
    IsLinSolution G.A.toMatrix G.B.toMatrix s x y ↔
      (∀ t ∈ s, x t ∈ openSimplex (Fin 2) ∧ y t ∈ openSimplex (Fin 2)) ∧
      ∀ t ∈ s, HasDerivWithinAt (fun t => lodds (x t)) (vLin G.A.Δ₀ G.A.Δ₁ (lodds (y t))) s t ∧
        HasDerivWithinAt (fun t => lodds (y t)) (vLin G.B.Δ₀ G.B.Δ₁ (lodds (x t))) s t :=
  isCoupledSolution_iff (fun _ _ _ hy => linFit_sub_eq_vLin G.A hy)
    (fun _ _ hx _ => linFit_sub_eq_vLin G.B hx) s x y

/-- Section 3.2, log-linear model: `(x, y)` is an interior trajectory of eq. (6) on `s` iff
`(v, w) = (ℓ(x), ℓ(y))` solves `v̇ = v̇_Log(w)`, `ẇ = ẇ_Log(v)` on `s`. -/
theorem isLogSolution_iff (G : Game) (s : Set ℝ) (x y : ℝ → Fin 2 → ℝ) :
    IsLogSolution G.A.toMatrix G.B.toMatrix s x y ↔
      (∀ t ∈ s, x t ∈ openSimplex (Fin 2) ∧ y t ∈ openSimplex (Fin 2)) ∧
      ∀ t ∈ s, HasDerivWithinAt (fun t => lodds (x t)) (vLog G.A.Δ₀ G.A.Δ₁ (lodds (y t))) s t ∧
        HasDerivWithinAt (fun t => lodds (y t)) (vLog G.B.Δ₀ G.B.Δ₁ (lodds (x t))) s t :=
  isCoupledSolution_iff (fun _ _ _ hy => logFit_sub_eq_vLog G.A hy)
    (fun _ _ hx _ => logFit_sub_eq_vLog G.B hx) s x y

/-- Section 3.2, linear model, from `ℝ²` to the simplex: `(v, w)` solves the reduced system
on `s` iff `(x, y) = ((σ(v), 1 - σ(v)), (σ(w), 1 - σ(w)))` is an interior trajectory on `s`. -/
theorem isLinSolution_sig_iff (G : Game) (s : Set ℝ) (v w : ℝ → ℝ) :
    IsLinSolution G.A.toMatrix G.B.toMatrix s (fun t => sig (v t)) (fun t => sig (w t)) ↔
      ∀ t ∈ s, HasDerivWithinAt v (vLin G.A.Δ₀ G.A.Δ₁ (w t)) s t ∧
        HasDerivWithinAt w (vLin G.B.Δ₀ G.B.Δ₁ (v t)) s t := by
  rw [isLinSolution_iff]
  simp only [lodds_sig, sig_mem, and_self, implies_true, true_and]

/-- Section 3.2, log-linear model, from `ℝ²` to the simplex: `(v, w)` solves the reduced
system on `s` iff `((σ(v), 1 - σ(v)), (σ(w), 1 - σ(w)))` is an interior trajectory on `s`. -/
theorem isLogSolution_sig_iff (G : Game) (s : Set ℝ) (v w : ℝ → ℝ) :
    IsLogSolution G.A.toMatrix G.B.toMatrix s (fun t => sig (v t)) (fun t => sig (w t)) ↔
      ∀ t ∈ s, HasDerivWithinAt v (vLog G.A.Δ₀ G.A.Δ₁ (w t)) s t ∧
        HasDerivWithinAt w (vLog G.B.Δ₀ G.B.Δ₁ (v t)) s t := by
  rw [isLogSolution_iff]
  simp only [lodds_sig, sig_mem, and_self, implies_true, true_and]

/-! ### All real times, two-sided derivatives -/

/-- Section 3.2, linear model, all real times, with two-sided derivatives. -/
theorem isLinSolution_univ_iff' (G : Game) (x y : ℝ → Fin 2 → ℝ) :
    IsLinSolution G.A.toMatrix G.B.toMatrix univ x y ↔
      (∀ t, x t ∈ openSimplex (Fin 2) ∧ y t ∈ openSimplex (Fin 2)) ∧
      ∀ t, HasDerivAt (fun t => lodds (x t)) (vLin G.A.Δ₀ G.A.Δ₁ (lodds (y t))) t ∧
        HasDerivAt (fun t => lodds (y t)) (vLin G.B.Δ₀ G.B.Δ₁ (lodds (x t))) t := by
  rw [isLinSolution_iff]
  simp only [mem_univ, forall_const, hasDerivWithinAt_univ]

/-- Section 3.2, log-linear model, all real times, with two-sided derivatives. -/
theorem isLogSolution_univ_iff' (G : Game) (x y : ℝ → Fin 2 → ℝ) :
    IsLogSolution G.A.toMatrix G.B.toMatrix univ x y ↔
      (∀ t, x t ∈ openSimplex (Fin 2) ∧ y t ∈ openSimplex (Fin 2)) ∧
      ∀ t, HasDerivAt (fun t => lodds (x t)) (vLog G.A.Δ₀ G.A.Δ₁ (lodds (y t))) t ∧
        HasDerivAt (fun t => lodds (y t)) (vLog G.B.Δ₀ G.B.Δ₁ (lodds (x t))) t := by
  rw [isLogSolution_iff]
  simp only [mem_univ, forall_const, hasDerivWithinAt_univ]

/-- A curve in `ℝ²` has a derivative iff both coordinates do. -/
lemma hasDerivAt_prodMk_iff {f g : ℝ → ℝ} {p q t : ℝ} :
    HasDerivAt (fun t => (f t, g t)) (p, q) t ↔ HasDerivAt f p t ∧ HasDerivAt g q t := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.prodMk h.2⟩
  · have := (hasFDerivAt_fst (𝕜 := ℝ) (p := (f t, g t))).comp_hasDerivAt t h
    exact this
  · have := (hasFDerivAt_snd (𝕜 := ℝ) (p := (f t, g t))).comp_hasDerivAt t h
    exact this

/-- All real times, for any fitnesses whose differences are functions `a(w)`, `b(v)` of the
opponent's log-odds: a curve `(x, y)` in `𝓢°₂ × 𝓢°₂` is a trajectory of eq. (3) iff
`(v, w) = (ℓ(x), ℓ(y))` is a solution of the orthogonally decoupled field `(a(w), b(v))`. -/
theorem isCoupledSolution_univ_iff_field {fA fB : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ}
    {a b : ℝ → ℝ}
    (hA : ∀ x y, x ∈ openSimplex (Fin 2) → y ∈ openSimplex (Fin 2) →
      fA x y 0 - fA x y 1 = a (lodds y))
    (hB : ∀ x y, x ∈ openSimplex (Fin 2) → y ∈ openSimplex (Fin 2) →
      fB x y 0 - fB x y 1 = b (lodds x))
    (x y : ℝ → openSimplex (Fin 2)) :
    IsCoupledSolution fA fB univ (fun t => (x t).1) (fun t => (y t).1) ↔
      ∀ t, HasDerivAt (fun t => (ell (x t), ell (y t)))
        (decoupled a b (ell (x t), ell (y t))) t := by
  rw [isCoupledSolution_iff hA hB]
  simp only [mem_univ, forall_const, hasDerivWithinAt_univ, Subtype.coe_prop, and_self,
    true_and]
  exact forall_congr' fun t => hasDerivAt_prodMk_iff.symm

/-- Section 3.2, linear model, all real times: a curve `(x, y)` in `𝓢°₂ × 𝓢°₂` is a trajectory of
the bimatrix replicator equations iff `(v, w) = (ℓ(x), ℓ(y))` solves `v̇ = v̇_Lin(w)`,
`ẇ = ẇ_Lin(v)`. -/
theorem isLinSolution_univ_iff (G : Game) (x y : ℝ → openSimplex (Fin 2)) :
    IsLinSolution G.A.toMatrix G.B.toMatrix univ (fun t => (x t).1) (fun t => (y t).1) ↔
      ∀ t, HasDerivAt (fun t => ell (x t)) (vLin G.A.Δ₀ G.A.Δ₁ (ell (y t))) t ∧
        HasDerivAt (fun t => ell (y t)) (vLin G.B.Δ₀ G.B.Δ₁ (ell (x t))) t := by
  rw [isLinSolution_iff]
  simp only [mem_univ, forall_const, hasDerivWithinAt_univ, Subtype.coe_prop, and_self,
    true_and]
  rfl

/-- Section 3.2, log-linear model, all real times: a curve `(x, y)` in `𝓢°₂ × 𝓢°₂` is a
trajectory of eq. (6) iff `(v, w) = (ℓ(x), ℓ(y))` solves `v̇ = v̇_Log(w)`, `ẇ = ẇ_Log(v)`. -/
theorem isLogSolution_univ_iff (G : Game) (x y : ℝ → openSimplex (Fin 2)) :
    IsLogSolution G.A.toMatrix G.B.toMatrix univ (fun t => (x t).1) (fun t => (y t).1) ↔
      ∀ t, HasDerivAt (fun t => ell (x t)) (vLog G.A.Δ₀ G.A.Δ₁ (ell (y t))) t ∧
        HasDerivAt (fun t => ell (y t)) (vLog G.B.Δ₀ G.B.Δ₁ (ell (x t))) t := by
  rw [isLogSolution_iff]
  simp only [mem_univ, forall_const, hasDerivWithinAt_univ, Subtype.coe_prop, and_self,
    true_and]
  rfl

/-- The linear model as the vector field `𝒳_Lin = Game.fieldLin`. -/
theorem isLinSolution_univ_iff_field (G : Game) (x y : ℝ → openSimplex (Fin 2)) :
    IsLinSolution G.A.toMatrix G.B.toMatrix univ (fun t => (x t).1) (fun t => (y t).1) ↔
      ∀ t, HasDerivAt (fun t => (ell (x t), ell (y t))) (G.fieldLin (ell (x t), ell (y t))) t := by
  rw [isLinSolution_univ_iff]
  exact forall_congr' fun t => hasDerivAt_prodMk_iff.symm

/-- The log-linear model as the vector field `𝒳_Log = Game.fieldLog`. -/
theorem isLogSolution_univ_iff_field (G : Game) (x y : ℝ → openSimplex (Fin 2)) :
    IsLogSolution G.A.toMatrix G.B.toMatrix univ (fun t => (x t).1) (fun t => (y t).1) ↔
      ∀ t, HasDerivAt (fun t => (ell (x t), ell (y t))) (G.fieldLog (ell (x t), ell (y t))) t := by
  rw [isLogSolution_univ_iff]
  exact forall_congr' fun t => hasDerivAt_prodMk_iff.symm

end Reduction

end DominanceInversion

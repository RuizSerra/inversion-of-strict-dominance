import DominanceInversion.Defs
import DominanceInversion.Softplus
import DominanceInversion.Replicator
import DominanceInversion.Inversion
import DominanceInversion.Gauge

/-!
# Restoring the multinomial coefficient (Remark 2.2)

Remark 2.2: "The fitness (5) omits the combinatorial coefficient of the multinomial counts
likelihood. Restoring it would add the constant `ln(N_i!/Π_k A_ik!)`, with `N_i = Σ_k A_ik`, to
the fitness of strategy `i`. In a two-action game such a constant leaves the boundary
orientations intact when both boundary incentives of Section 3.2 are non-zero, but not always
when one of them is zero, since the log-linear velocity then tends to zero at one edge. In every
case it moves interior nullclines."

* `Multinomial.logCoeff`, `Multinomial.logCoeff_eq`, `Multinomial.logFitCoeff` : the coefficient
  and the fitness (5) with the coefficient restored, for rows of natural-number counts (for real
  pseudo-counts the factorials would be Gamma functions; the examples of the remark use natural
  numbers).
* `remark_2_2_shift` : "Raising every payoff by the same amount leaves the dynamics under (5)
  unchanged, but it changes the coefficient."
* "such a constant leaves the boundary orientations intact when both boundary incentives [...]
  are non-zero": `remark_2_2_boundary_orientation_intact` (the orientations near both edges are
  intact, for any added constant, `Multinomial.vLog_add_const_sign_eventually`); "but not always
  when one of them is zero": `remark_2_2_boundary_orientation_changes` (counts
  `[[1, 0], [1, 1]]`, `Δ₀ = 0 < Δ₁ = 1`: the orientation near the edge `y₂ → 1` is reversed);
  for a fully indifferent agent (`Δ₀ = Δ₁ = 0`) the coefficient adds nothing
  (`Multinomial.logFitCoeff_sub_of_indifferent`).
* The Prisoner's Dilemma `(R, S, T, P) = (3, 0, 5, 1)` (`Multinomial.pdPayoffs`, the game
  `Gauge.pd` of footnote 5, `Multinomial.pdPayoffs_eq_gauge_pd`):
  `remark_2_2_lead` ("Under (5), cooperation's lead over defection is smallest, about 1.91, when
  the opponent cooperates with probability `y₁ = 2/3`"), `remark_2_2_coeff` ("the coefficient
  favours defection by `ln 6 ≈ 1.79`"), `remark_2_2_survives` ("This is less than 1.91, so the
  inversion survives everywhere").
* The same game with every payoff raised by `20`: `remark_2_2_coeff_shifted` ("the coefficient
  favours defection by about 1.98. This is more than 1.91"), `remark_2_2_nullclines` ("each agent
  gains two interior nullclines"), `remark_2_2_rest_points` ("the symmetric game gains four
  interior rest points"), `remark_2_2_saddles_centres` ("two saddles and two centres", for the
  linearisation: the sign of the Jacobian determinant and the trace).

Sign convention (as in `Defs.lean` and Proposition 2.3): Strategy 1 = cooperate = index `0`,
`A = [[R, S], [T, P]] = [[3, 0], [5, 1]]`, `Δ₀ = T − R = 2`, `Δ₁ = P − S = 1`; defection (row
`1`) dominates cooperation (row `0`) entrywise, and cooperation's lead is
`f_C − f_D = −2 ln y₁ − ln(1 − y₁) = v̇_Log` (`Multinomial.pdLead_sigmoid`).
-/

open Set Filter Topology

namespace DominanceInversion

namespace Multinomial

/-! ## The coefficient and the shift -/

section General

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Remark 2.2: the logarithm `ln(N!/Π_k a_k!)` of the multinomial coefficient of a row
`a = (A_ik)_k` of natural-number counts, `N = Σ_k a_k`. -/
noncomputable def logCoeff (a : κ → ℕ) : ℝ := Real.log (Nat.multinomial Finset.univ a)

/-- The coefficient as printed: `ln(N!/Π_k a_k!)` with `N = Σ_k a_k`. -/
lemma logCoeff_eq (a : κ → ℕ) :
    logCoeff a = Real.log (((∑ k, a k).factorial : ℝ) / ∏ k, ((a k).factorial : ℝ)) := by
  have h := Nat.multinomial_spec Finset.univ a
  have hpos : (0:ℝ) < ∏ k, ((a k).factorial : ℝ) :=
    Finset.prod_pos fun k _ => by exact_mod_cast Nat.factorial_pos _
  have h' : (∏ k, ((a k).factorial : ℝ)) * (Nat.multinomial Finset.univ a : ℝ)
      = ((∑ k, a k).factorial : ℝ) := by exact_mod_cast h
  unfold logCoeff
  congr 1
  rw [eq_div_iff hpos.ne', ← h']
  ring

/-- Remark 2.2: the fitness (5) with the multinomial coefficient restored,
`f_i = (A ln y)_i + ln(N_i!/Π_k A_ik!)`, for a matrix `A` of natural-number counts. -/
noncomputable def logFitCoeff (A : Matrix ι κ ℕ) (y : κ → ℝ) : ι → ℝ :=
  fun i => logFit (fun i k => (A i k : ℝ)) y i + logCoeff (A i)

omit [Fintype ι] in
/-- Raising every payoff by `d` adds the term `d Σ_k ln y_k`, common to all strategies, to every
log-linear fitness. -/
lemma logFit_add_const (A : Matrix ι κ ℝ) (d : ℝ) (y : κ → ℝ) (i : ι) :
    logFit (fun i k => A i k + d) y i = logFit A y i + d * ∑ k, Real.log (y k) := by
  simp only [logFit, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- A term common to all fitnesses cancels in the excess fitness on the hyperplane
`Σ x_i = 1`. -/
lemma replicatorField_add_const (f : ι → ℝ) (c : ℝ) {x : ι → ℝ} (hx : ∑ i, x i = 1) :
    replicatorField (fun i => f i + c) x = replicatorField f x := by
  funext i
  simp only [replicatorField, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx, one_mul]
  ring

/-- Remark 2.2: "Raising every payoff by the same amount leaves the dynamics under (5)
unchanged". The interior trajectories of the log-linear model for `A + d 𝟏𝟏ᵀ`, `B + e 𝟏𝟏ᵀ` are
those for `A`, `B`, on any set of times. -/
theorem isLogSolution_add_const_iff (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (d e : ℝ) (s : Set ℝ)
    (x : ℝ → ι → ℝ) (y : ℝ → κ → ℝ) :
    IsLogSolution (fun i k => A i k + d) (fun k i => B k i + e) s x y ↔
      IsLogSolution A B s x y := by
  have hA : ∀ t ∈ s, x t ∈ openSimplex ι → y t ∈ openSimplex κ →
      replicatorField (logFit (fun i k => A i k + d) (y t)) (x t)
        = replicatorField (logFit A (y t)) (x t) := by
    intro t _ hx _
    have : logFit (fun i k => A i k + d) (y t)
        = fun i => logFit A (y t) i + d * ∑ k, Real.log (y t k) :=
      funext fun i => logFit_add_const A d (y t) i
    rw [this, replicatorField_add_const _ _ hx.2]
  have hB : ∀ t ∈ s, x t ∈ openSimplex ι → y t ∈ openSimplex κ →
      replicatorField (logFit (fun k i => B k i + e) (x t)) (y t)
        = replicatorField (logFit B (x t)) (y t) := by
    intro t _ _ hy
    have : logFit (fun k i => B k i + e) (x t)
        = fun k => logFit B (x t) k + e * ∑ i, Real.log (x t i) :=
      funext fun k => logFit_add_const B e (x t) k
    rw [this, replicatorField_add_const _ _ hy.2]
  unfold IsLogSolution
  constructor
  · rintro ⟨hi, hdA, hdB⟩
    refine ⟨hi, fun t ht => ?_, fun t ht => ?_⟩
    · rw [← hA t ht (hi t ht).1 (hi t ht).2]; exact hdA t ht
    · rw [← hB t ht (hi t ht).1 (hi t ht).2]; exact hdB t ht
  · rintro ⟨hi, hdA, hdB⟩
    refine ⟨hi, fun t ht => ?_, fun t ht => ?_⟩
    · show HasDerivWithinAt x (replicatorField (logFit (fun i k => A i k + d) (y t)) (x t)) s t
      rw [hA t ht (hi t ht).1 (hi t ht).2]; exact hdA t ht
    · show HasDerivWithinAt y (replicatorField (logFit (fun k i => B k i + e) (x t)) (y t)) s t
      rw [hB t ht (hi t ht).1 (hi t ht).2]; exact hdB t ht

end General

/-! ## Two actions -/

lemma y_one_eq {y : Fin 2 → ℝ} (hy : y ∈ openSimplex (Fin 2)) : y 1 = 1 - y 0 := by
  have := hy.2
  rw [Fin.sum_univ_two] at this
  linarith

/-- For two strategies, `ẋ_1 = x_1 (1 − x_1)(f_1 − f_2)` (Section 3.2), and the replicator
field vanishes at an interior point exactly when `f_1 = f_2`. -/
lemma replicatorField_two {f x : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2)) :
    replicatorField f x 0 = x 0 * (1 - x 0) * (f 0 - f 1) ∧
      (replicatorField f x = 0 ↔ f 0 = f 1) := by
  have h1 := y_one_eq hx
  have e0 : replicatorField f x 0 = x 0 * (1 - x 0) * (f 0 - f 1) := by
    simp only [replicatorField, Fin.sum_univ_two, h1]
    ring
  have e1 : replicatorField f x 1 = -(x 0 * (1 - x 0) * (f 0 - f 1)) := by
    simp only [replicatorField, Fin.sum_univ_two, h1]
    ring
  have hp : 0 < x 0 * (1 - x 0) := by
    have := hx.1 1
    rw [h1] at this
    exact mul_pos (hx.1 0) this
  refine ⟨e0, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := congrFun h 0
    rw [e0, Pi.zero_apply] at this
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hp.ne'
    · linarith
  · funext i
    fin_cases i
    · simp [e0, h]
    · simp [e1, h]

/-! ## The Prisoner's Dilemma `(3, 0, 5, 1)` -/

/-- The Prisoner's Dilemma of Remark 2.2: `(R, S, T, P) = (3, 0, 5, 1)`. -/
def pdPayoffs : Payoffs := ⟨3, 0, 5, 1⟩

/-- It is the Prisoner's Dilemma `Gauge.pd` of footnote 5. -/
lemma pdPayoffs_eq_gauge_pd : pdPayoffs = Gauge.pd := rfl

/-- Its payoff matrix `[[R, S], [T, P]]` as natural-number counts. -/
def pd : Matrix (Fin 2) (Fin 2) ℕ := !![3, 0; 5, 1]

/-- The same game with every payoff raised by `20`. -/
def pd20 : Matrix (Fin 2) (Fin 2) ℕ := !![23, 20; 25, 21]

lemma pd_cast : (fun i k => (pd i k : ℝ)) = pdPayoffs.toMatrix := by
  funext i k
  fin_cases i <;> fin_cases k <;> simp [pd, pdPayoffs, Payoffs.toMatrix]

lemma pd20_cast : (fun i k => (pd20 i k : ℝ)) = fun i k => pdPayoffs.toMatrix i k + 20 := by
  funext i k
  fin_cases i <;> fin_cases k <;> norm_num [pd20, pdPayoffs, Payoffs.toMatrix]

lemma pd_Δ : pdPayoffs.Δ₀ = 2 ∧ pdPayoffs.Δ₁ = 1 := by
  norm_num [Payoffs.Δ₀, Payoffs.Δ₁, pdPayoffs]

/-- Defection (row `1`) dominates cooperation (row `0`) entrywise, strictly. -/
lemma pd_dominates : StrictlyDominant pdPayoffs.toMatrix 1 := by
  intro j hj k
  fin_cases j
  · fin_cases k <;> norm_num [pdPayoffs, Payoffs.toMatrix]
  · exact absurd rfl hj

/-- Cooperation's lead over defection under (5), as a function of the probability `y₁` that the
opponent cooperates: `−2 ln y₁ − ln(1 − y₁)`. -/
noncomputable def pdLead (y₁ : ℝ) : ℝ := -2 * Real.log y₁ - Real.log (1 - y₁)

/-- Under (5), `f_C − f_D = Σ_k (A_Ck − A_Dk) ln y_k = −2 ln y₁ − ln(1 − y₁)` on the open
simplex. -/
lemma logFit_pd_sub {y : Fin 2 → ℝ} (hy : y ∈ openSimplex (Fin 2)) :
    logFit pdPayoffs.toMatrix y 0 - logFit pdPayoffs.toMatrix y 1 = pdLead (y 0) := by
  rw [Inversion.logFit_sub, Fin.sum_univ_two, y_one_eq hy]
  simp only [pdPayoffs, Payoffs.toMatrix, pdLead]
  simp
  ring

/-- The lead is the log-odds velocity `v̇_Log = −Δ₀ ln y₁ − Δ₁ ln y₂` of Section 3.2 for this
game, with `y₁ = σ(w)`. -/
lemma pdLead_sigmoid (w : ℝ) : pdLead (Real.sigmoid w) = vLog pdPayoffs.Δ₀ pdPayoffs.Δ₁ w := by
  rw [pd_Δ.1, pd_Δ.2, pdLead, vLog]
  ring

/-- The cubic `y²(1 − y)`, with `pdLead y = −ln(y²(1 − y))`. -/
def cubic (y : ℝ) : ℝ := y ^ 2 * (1 - y)

lemma cubic_pos {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : 0 < cubic y :=
  mul_pos (pow_pos h0 2) (by linarith)

lemma pdLead_eq {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : pdLead y = -Real.log (cubic y) := by
  rw [cubic, Real.log_mul (pow_pos h0 2).ne' (by linarith), Real.log_pow, pdLead]
  push_cast
  ring

/-- `4/27 − y²(1 − y) = (y − 2/3)² (y + 1/3)`. -/
lemma cubic_le {y : ℝ} (h0 : 0 ≤ y) : cubic y ≤ 4 / 27 := by
  have : 4 / 27 - cubic y = (y - 2 / 3) ^ 2 * (y + 1 / 3) := by unfold cubic; ring
  nlinarith [sq_nonneg (y - 2 / 3)]

lemma cubic_eq_iff {y : ℝ} (h0 : 0 ≤ y) : cubic y = 4 / 27 ↔ y = 2 / 3 := by
  have e : 4 / 27 - cubic y = (y - 2 / 3) ^ 2 * (y + 1 / 3) := by unfold cubic; ring
  constructor
  · intro h
    rw [h, sub_self] at e
    rcases mul_eq_zero.mp e.symm with h' | h'
    · nlinarith [pow_eq_zero_iff (n := 2) (a := y - 2 / 3) two_ne_zero |>.mp h']
    · linarith
  · rintro rfl
    norm_num [cubic]

lemma cubic_strictMonoOn {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 2 / 3) :
    cubic a < cubic b := by
  have e : cubic b - cubic a = (b - a) * (a + b - a ^ 2 - a * b - b ^ 2) := by
    unfold cubic; ring
  have h : 0 < a + b - a ^ 2 - a * b - b ^ 2 := by
    nlinarith [mul_nonneg ha.le (by linarith : (0:ℝ) ≤ 2 / 3 - a),
      mul_nonneg (ha.trans hab).le (by linarith : (0:ℝ) ≤ 2 / 3 - b),
      mul_nonneg ha.le (by linarith : (0:ℝ) ≤ 2 / 3 - b)]
  nlinarith [mul_pos (sub_pos.mpr hab) h]

lemma cubic_strictAntiOn {a b : ℝ} (ha : 2 / 3 ≤ a) (hab : a < b) :
    cubic b < cubic a := by
  have e : cubic a - cubic b = (b - a) * (a ^ 2 + a * b + b ^ 2 - a - b) := by
    unfold cubic; ring
  have h : 0 < a ^ 2 + a * b + b ^ 2 - a - b := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a) (by linarith : (0:ℝ) ≤ a - 2 / 3),
      mul_nonneg (by linarith : (0:ℝ) ≤ b) (by linarith : (0:ℝ) ≤ b - 2 / 3),
      mul_nonneg (by linarith : (0:ℝ) ≤ b) (by linarith : (0:ℝ) ≤ a - 2 / 3)]
  nlinarith [mul_pos (sub_pos.mpr hab) h]

lemma pdLead_two_thirds : pdLead (2 / 3) = 3 * Real.log 3 - 2 * Real.log 2 := by
  have h1 : (1:ℝ) - 2 / 3 = 3⁻¹ := by norm_num
  rw [pdLead, h1, Real.log_inv, Real.log_div two_ne_zero three_ne_zero]
  ring

/-- `ln 3 > (1054/665) ln 2`, from `2^1054 < 3^665`. -/
lemma log_three_gt : 1054 / 665 * Real.log 2 < Real.log 3 := by
  have h : (2:ℝ) ^ 1054 < 3 ^ 665 := by
    rw [show 1054 = 31 * 34 by norm_num, show 665 = 35 * 19 by norm_num, pow_mul, pow_mul]
    norm_num
  have := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

/-- `ln 3 < (485/306) ln 2`, from `3^306 < 2^485`. -/
lemma log_three_lt : Real.log 3 < 485 / 306 * Real.log 2 := by
  have h : (3:ℝ) ^ 306 < 2 ^ 485 := by
    rw [show 306 = 18 * 17 by norm_num, show 485 = 97 * 5 by norm_num, pow_mul, pow_mul]
    norm_num
  have := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

/-- Remark 2.2: "Under (5), cooperation's lead over defection is smallest, about 1.91, when the
opponent cooperates with probability `y₁ = 2/3`." On the open simplex the lead is
`f_C − f_D = −2 ln y₁ − ln(1 − y₁)`; its minimum over `(0, 1)` is attained exactly at
`y₁ = 2/3`, with value `3 ln 3 − 2 ln 2 ∈ (1.9095, 1.9096)` (so "about 1.91" is the correct
rounding to two decimals). -/
theorem _root_.DominanceInversion.remark_2_2_lead :
    (∀ y ∈ openSimplex (Fin 2),
      logFit pdPayoffs.toMatrix y 0 - logFit pdPayoffs.toMatrix y 1 = pdLead (y 0)) ∧
    (∀ y₁ ∈ Ioo (0:ℝ) 1, pdLead (2 / 3) ≤ pdLead y₁) ∧
    (∀ y₁ ∈ Ioo (0:ℝ) 1, pdLead y₁ = pdLead (2 / 3) → y₁ = 2 / 3) ∧
    pdLead (2 / 3) = 3 * Real.log 3 - 2 * Real.log 2 ∧
    1.9095 < pdLead (2 / 3) ∧ pdLead (2 / 3) < 1.9096 := by
  have h23 : pdLead (2 / 3) = -Real.log (4 / 27) := by
    rw [pdLead_eq (by norm_num) (by norm_num)]
    norm_num [cubic]
  refine ⟨fun y hy => logFit_pd_sub hy, fun y₁ hy => ?_, fun y₁ hy h => ?_, pdLead_two_thirds,
    ?_, ?_⟩
  · rw [h23, pdLead_eq hy.1 hy.2, neg_le_neg_iff]
    exact Real.log_le_log (cubic_pos hy.1 hy.2) (cubic_le hy.1.le)
  · rw [h23, pdLead_eq hy.1 hy.2, neg_inj] at h
    have := Real.log_injOn_pos (cubic_pos hy.1 hy.2) (by norm_num : (4:ℝ) / 27 ∈ Ioi 0) h
    exact (cubic_eq_iff hy.1.le).mp this
  · rw [pdLead_two_thirds]
    linarith [log_three_gt, Real.log_two_gt_d9]
  · rw [pdLead_two_thirds]
    linarith [log_three_lt, Real.log_two_lt_d9]

lemma logCoeff_pd_zero : logCoeff (pd 0) = 0 := by
  have : Nat.multinomial Finset.univ (pd 0) = 1 := by
    show Nat.multinomial Finset.univ ![3, 0] = 1
    rw [Nat.multinomial_univ_two]
    decide
  rw [logCoeff, this, Nat.cast_one, Real.log_one]

lemma logCoeff_pd_one : logCoeff (pd 1) = Real.log 6 := by
  have : Nat.multinomial Finset.univ (pd 1) = 6 := by
    show Nat.multinomial Finset.univ ![5, 1] = 6
    rw [Nat.multinomial_univ_two]
    decide
  rw [logCoeff, this]
  norm_num

/-- Remark 2.2: "At these payoffs, the coefficient favours defection by `ln 6 ≈ 1.79`". The
coefficient of cooperation's row `(3, 0)` is `3!/(3! 0!) = 1`, that of defection's row `(5, 1)`
is `6!/(5! 1!) = 6`, and `1.7917 < ln 6 < 1.7918`. -/
theorem _root_.DominanceInversion.remark_2_2_coeff :
    logCoeff (pd 0) = 0 ∧ logCoeff (pd 1) = Real.log 6 ∧
    logCoeff (pd 1) - logCoeff (pd 0) = Real.log 6 ∧
    1.7917 < Real.log 6 ∧ Real.log 6 < 1.7918 := by
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero three_ne_zero]
  refine ⟨logCoeff_pd_zero, logCoeff_pd_one, by rw [logCoeff_pd_zero, logCoeff_pd_one, sub_zero],
    ?_, ?_⟩
  · rw [h6]; linarith [log_three_gt, Real.log_two_gt_d9]
  · rw [h6]; linarith [log_three_lt, Real.log_two_lt_d9]

/-- The lead of cooperation in the Prisoner's Dilemma `(3, 0, 5, 1)`, coefficient restored:
`f_C − f_D = −2 ln y₁ − ln(1 − y₁) − ln 6`. -/
lemma logFitCoeff_pd_sub {y : Fin 2 → ℝ} (hy : y ∈ openSimplex (Fin 2)) :
    logFitCoeff pd y 0 - logFitCoeff pd y 1 = pdLead (y 0) - Real.log 6 := by
  have h := logFit_pd_sub hy
  rw [← pd_cast] at h
  simp only [logFitCoeff, logCoeff_pd_zero, logCoeff_pd_one]
  linarith

/-- Remark 2.2: "This is less than 1.91, so the inversion survives everywhere". With the
coefficient restored, cooperation (the dominated strategy) still has the higher fitness at every
interior state; its lead is at least `ln(9/8) > 0`, attained at `y₁ = 2/3`. Hence the replicator
field of either agent vanishes nowhere in the interior. -/
theorem _root_.DominanceInversion.remark_2_2_survives :
    Real.log 6 < pdLead (2 / 3) ∧
    (∀ y ∈ openSimplex (Fin 2), logFitCoeff pd y 1 < logFitCoeff pd y 0 ∧
      Real.log (9 / 8) ≤ logFitCoeff pd y 0 - logFitCoeff pd y 1) ∧
    0 < Real.log (9 / 8) ∧
    ∀ x ∈ openSimplex (Fin 2), ∀ y ∈ openSimplex (Fin 2),
      replicatorField (logFitCoeff pd y) x ≠ 0 := by
  have h98 : Real.log (9 / 8) = 3 * Real.log 3 - 2 * Real.log 2 - Real.log 6 := by
    rw [show (9:ℝ) / 8 = 3 ^ 2 / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, show (6:ℝ) = 2 * 3 by norm_num,
      Real.log_mul two_ne_zero three_ne_zero]
    push_cast
    ring
  have hpos : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hmin := remark_2_2_lead
  have key : ∀ y ∈ openSimplex (Fin 2),
      Real.log (9 / 8) ≤ logFitCoeff pd y 0 - logFitCoeff pd y 1 := by
    intro y hy
    rw [logFitCoeff_pd_sub hy, h98, ← pdLead_two_thirds]
    have hy0 : y 0 ∈ Ioo (0:ℝ) 1 := ⟨hy.1 0, by have := hy.1 1; rw [y_one_eq hy] at this; linarith⟩
    linarith [hmin.2.1 (y 0) hy0]
  refine ⟨by linarith [pdLead_two_thirds], fun y hy => ⟨by linarith [key y hy], key y hy⟩,
    hpos, fun x hx y hy h => ?_⟩
  have := ((replicatorField_two hx).2.mp h)
  linarith [key y hy]

/-! ## Every payoff raised by `20` -/

/-- The difference of the log-coefficients of defection's row `(25, 21)` and cooperation's row
`(23, 20)`. -/
noncomputable def c20 : ℝ := logCoeff (pd20 1) - logCoeff (pd20 0)

lemma c20_eq : c20 = Real.log (253 / 35) := by
  have hnat : Nat.multinomial Finset.univ (pd20 1) * 35
      = Nat.multinomial Finset.univ (pd20 0) * 253 := by
    show Nat.multinomial Finset.univ ![25, 21] * 35 = Nat.multinomial Finset.univ ![23, 20] * 253
    rw [Nat.multinomial_univ_two, Nat.multinomial_univ_two]
    decide
  have h0' := Nat.multinomial_pos Finset.univ (pd20 0)
  have h1' := Nat.multinomial_pos Finset.univ (pd20 1)
  rw [c20, logCoeff, logCoeff]
  generalize Nat.multinomial Finset.univ (pd20 0) = m0 at hnat h0' ⊢
  generalize Nat.multinomial Finset.univ (pd20 1) = m1 at hnat h1' ⊢
  have h : (m1 : ℝ) * 35 = (m0 : ℝ) * 253 := by exact_mod_cast hnat
  have h0 : (0:ℝ) < m0 := by exact_mod_cast h0'
  have h1 : (0:ℝ) < m1 := by exact_mod_cast h1'
  rw [← Real.log_div h1.ne' h0.ne']
  congr 1
  rw [div_eq_div_iff h0.ne' (by norm_num)]
  linarith

/-- Remark 2.2: "If every payoff is first raised by 20, the coefficient favours defection by about
1.98. This is more than 1.91". The difference of the log-coefficients of the rows `(25, 21)` and
`(23, 20)` is `ln(46!/(25! 21!)) − ln(43!/(23! 20!)) = ln((46·45·44)/(25·24·21)) = ln(253/35)`,
with `1.975 < ln(253/35) < 1.979` (so "about 1.98" is the correct rounding), and it exceeds the
minimum lead `3 ln 3 − 2 ln 2 = ln(27/4)` exactly, because `253/35 > 27/4`. -/
theorem _root_.DominanceInversion.remark_2_2_coeff_shifted :
    c20 = Real.log (253 / 35) ∧ 1.975 < c20 ∧ c20 < 1.979 ∧ pdLead (2 / 3) < c20 := by
  have hl : 10 * Real.log 3 - 13 * Real.log 2 = Real.log (3 ^ 10 / 2 ^ 13) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlow : Real.log (3 ^ 10 / 2 ^ 13) < Real.log (253 / 35) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hup : Real.log (253 / 35) ≤ Real.log (3 ^ 10 / 2 ^ 13) + 5861 / 2066715 := by
    have hr : (253:ℝ) / 35 = 3 ^ 10 / 2 ^ 13 * (2072576 / 2066715) := by norm_num
    rw [hr, Real.log_mul (by norm_num) (by norm_num)]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2072576 / 2066715 by norm_num)
    linarith
  refine ⟨c20_eq, ?_, ?_, ?_⟩
  · rw [c20_eq]
    linarith [log_three_gt, Real.log_two_gt_d9]
  · rw [c20_eq]
    linarith [log_three_lt, Real.log_two_lt_d9]
  · rw [c20_eq, pdLead_two_thirds]
    have : 3 * Real.log 3 - 2 * Real.log 2 = Real.log (27 / 4) := by
      rw [show (27:ℝ) / 4 = 3 ^ 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [this]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Remark 2.2: "Raising every payoff by the same amount leaves the dynamics under (5) unchanged,
but it changes the coefficient." For the Prisoner's Dilemma: the interior trajectories of the
symmetric game under (5) are the same before and after raising every payoff by `20`, while the
coefficient difference changes from `ln 6` to `ln(253/35)`. -/
theorem _root_.DominanceInversion.remark_2_2_shift (s : Set ℝ) (x y : ℝ → Fin 2 → ℝ) :
    (IsLogSolution (fun i k => (pd20 i k : ℝ)) (fun i k => (pd20 i k : ℝ)) s x y ↔
      IsLogSolution pdPayoffs.toMatrix pdPayoffs.toMatrix s x y) ∧
    c20 ≠ logCoeff (pd 1) - logCoeff (pd 0) := by
  refine ⟨?_, ?_⟩
  · rw [pd20_cast]
    exact isLogSolution_add_const_iff _ _ 20 20 s x y
  · rw [(remark_2_2_coeff).2.2.1]
    have h1 := (remark_2_2_coeff_shifted).2.1
    have h2 := (remark_2_2_coeff).2.2.2.2
    intro h
    linarith

/-- The lead of cooperation after raising every payoff by `20`, coefficient restored:
`F(y₁) = −2 ln y₁ − ln(1 − y₁) − ln(253/35)`. -/
noncomputable def F20 (y₁ : ℝ) : ℝ := pdLead y₁ - c20

lemma logFitCoeff_pd20_sub {y : Fin 2 → ℝ} (hy : y ∈ openSimplex (Fin 2)) :
    logFitCoeff pd20 y 0 - logFitCoeff pd20 y 1 = F20 (y 0) := by
  have h := logFit_pd_sub hy
  have e : ∀ i, logFit (fun i k => (pd20 i k : ℝ)) y i
      = logFit pdPayoffs.toMatrix y i + 20 * ∑ k, Real.log (y k) := fun i => by
    rw [pd20_cast]; exact logFit_add_const _ 20 y i
  simp only [logFitCoeff, e, F20, c20]
  linarith

lemma F20_eq_zero_iff {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : F20 y = 0 ↔ cubic y = 35 / 253 := by
  rw [F20, pdLead_eq h0 h1, c20_eq, sub_eq_zero, neg_eq_iff_eq_neg, ← Real.log_inv,
    show (253 / 35 : ℝ)⁻¹ = 35 / 253 by norm_num]
  constructor
  · intro h
    exact Real.log_injOn_pos (cubic_pos h0 h1) (by norm_num : (35:ℝ) / 253 ∈ Ioi 0) h
  · intro h
    rw [h]

lemma continuous_cubic : Continuous cubic := by
  unfold cubic
  fun_prop

/-- The two zeros of the velocity with the coefficient restored. -/
lemma exists_zeros :
    ∃ a b : ℝ, 0.56 < a ∧ a < 0.57 ∧ 0.76 < b ∧ b < 0.77 ∧
      cubic a = 35 / 253 ∧ cubic b = 35 / 253 := by
  obtain ⟨a, ha, hca⟩ := intermediate_value_Ioo (by norm_num : (0.56:ℝ) ≤ 0.57)
    continuous_cubic.continuousOn (show (35:ℝ) / 253 ∈ Ioo (cubic 0.56) (cubic 0.57) by
      constructor <;> norm_num [cubic])
  obtain ⟨b, hb, hcb⟩ := intermediate_value_Ioo' (by norm_num : (0.76:ℝ) ≤ 0.77)
    continuous_cubic.continuousOn (show (35:ℝ) / 253 ∈ Ioo (cubic 0.77) (cubic 0.76) by
      constructor <;> norm_num [cubic])
  exact ⟨a, b, ha.1, ha.2, hb.1, hb.2, hca, hcb⟩

/-- Remark 2.2: "each agent gains two interior nullclines". After raising every payoff by `20`,
the velocity `y₁ ↦ −2 ln y₁ − ln(1 − y₁) − ln(253/35)` of an agent with the coefficient
restored has exactly two
zeros `a ∈ (0.56, 0.57)` and `b ∈ (0.76, 0.77)` in `(0, 1)`, one on each side of `2/3` (they are
the roots in `(0, 1)` of `y²(1 − y) = 35/253`). So Agent A's replicator field, with the
coefficient restored, vanishes at an interior state exactly on the two lines `y₁ = a`,
`y₁ = b` (and likewise for Agent B). Under (5) itself there is no interior nullcline
(`remark_2_2_lead`: the lead is at least `1.9095`). -/
theorem _root_.DominanceInversion.remark_2_2_nullclines :
    ∃ a b : ℝ, 0.56 < a ∧ a < 0.57 ∧ 0.76 < b ∧ b < 0.77 ∧
      (∀ y₁ ∈ Ioo (0:ℝ) 1, (F20 y₁ = 0 ↔ y₁ = a ∨ y₁ = b)) ∧
      ∀ x ∈ openSimplex (Fin 2), ∀ y ∈ openSimplex (Fin 2),
        (replicatorField (logFitCoeff pd20 y) x = 0 ↔ y 0 = a ∨ y 0 = b) := by
  obtain ⟨a, b, ha1, ha2, hb1, hb2, hca, hcb⟩ := exists_zeros
  have hzero : ∀ y₁ ∈ Ioo (0:ℝ) 1, (F20 y₁ = 0 ↔ y₁ = a ∨ y₁ = b) := by
    intro y hy
    rw [F20_eq_zero_iff hy.1 hy.2]
    constructor
    · intro h
      rcases le_or_gt y (2 / 3) with hy23 | hy23
      · left
        rcases lt_trichotomy y a with h' | h' | h'
        · have := cubic_strictMonoOn hy.1 h' (by linarith)
          linarith
        · exact h'
        · have := cubic_strictMonoOn (by linarith) h' hy23
          linarith
      · right
        rcases lt_trichotomy y b with h' | h' | h'
        · have := cubic_strictAntiOn hy23.le h'
          linarith
        · exact h'
        · have := cubic_strictAntiOn (by linarith) h'
          linarith
    · rintro (rfl | rfl)
      · exact hca
      · exact hcb
  refine ⟨a, b, ha1, ha2, hb1, hb2, hzero, fun x hx y hy => ?_⟩
  rw [(replicatorField_two hx).2, ← sub_eq_zero, logFitCoeff_pd20_sub hy]
  have hy0 : y 0 ∈ Ioo (0:ℝ) 1 :=
    ⟨hy.1 0, by have := hy.1 1; rw [y_one_eq hy] at this; linarith⟩
  exact hzero (y 0) hy0

/-- The interior rest points of the symmetric game with every payoff raised by `20`, under the
fitness with the coefficient restored, in the coordinates `(x₁, y₁)`: both replicator fields
vanish exactly when `F(x₁) = F(y₁) = 0`. -/
lemma restPoint_iff {x y : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2))
    (hy : y ∈ openSimplex (Fin 2)) :
    (replicatorField (logFitCoeff pd20 y) x = 0 ∧ replicatorField (logFitCoeff pd20 x) y = 0) ↔
      F20 (x 0) = 0 ∧ F20 (y 0) = 0 := by
  rw [(replicatorField_two hx).2, (replicatorField_two hy).2, ← sub_eq_zero,
    logFitCoeff_pd20_sub hy, ← sub_eq_zero (a := logFitCoeff pd20 x 0),
    logFitCoeff_pd20_sub hx]
  exact And.comm

lemma mem_Ioo_of_openSimplex {x : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2)) :
    x 0 ∈ Ioo (0:ℝ) 1 :=
  ⟨hx.1 0, by have := hx.1 1; rw [y_one_eq hx] at this; linarith⟩

/-- The point `(s, 1 − s)` of the open simplex. -/
def pt (s : ℝ) : Fin 2 → ℝ := ![s, 1 - s]

lemma pt_mem {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : pt s ∈ openSimplex (Fin 2) := by
  refine ⟨fun i => ?_, by simp [pt, Fin.sum_univ_two]⟩
  fin_cases i
  · simpa [pt] using hs.1
  · simpa [pt] using hs.2

lemma eq_pt {x : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2)) : x = pt (x 0) := by
  funext i
  fin_cases i
  · simp [pt]
  · simp [pt, y_one_eq hx]

/-- Remark 2.2: "the symmetric game gains four interior rest points". After raising every payoff
by `20`, with the coefficient restored, the interior rest points of eq. (3) for the symmetric
game (both agents with the counts `[[23, 20], [25, 21]]`) are exactly the four points
`((s, 1 − s), (r, 1 − r))` with `s, r ∈ {a, b}`. -/
theorem _root_.DominanceInversion.remark_2_2_rest_points :
    ∃ a b : ℝ, 0.56 < a ∧ a < 0.57 ∧ 0.76 < b ∧ b < 0.77 ∧ F20 a = 0 ∧ F20 b = 0 ∧
      {z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | z.1 ∈ openSimplex (Fin 2) ∧ z.2 ∈ openSimplex (Fin 2) ∧
        replicatorField (logFitCoeff pd20 z.2) z.1 = 0 ∧
        replicatorField (logFitCoeff pd20 z.1) z.2 = 0}
        = {(pt a, pt a), (pt a, pt b), (pt b, pt a), (pt b, pt b)} ∧
      ({(pt a, pt a), (pt a, pt b), (pt b, pt a), (pt b, pt b)} :
        Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))).ncard = 4 := by
  obtain ⟨a, b, ha1, ha2, hb1, hb2, hab, -⟩ := remark_2_2_nullclines
  have haI : a ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbI : b ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hFa : F20 a = 0 := (hab a haI).mpr (Or.inl rfl)
  have hFb : F20 b = 0 := (hab b hbI).mpr (Or.inr rfl)
  have hne : pt a ≠ pt b := by
    intro h
    have := congrFun h 0
    simp [pt] at this
    linarith
  refine ⟨a, b, ha1, ha2, hb1, hb2, hFa, hFb, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, hr⟩
      obtain ⟨h1, h2⟩ := (restPoint_iff hx hy).mp hr
      have h1' := (hab (x 0) (mem_Ioo_of_openSimplex hx)).mp h1
      have h2' := (hab (y 0) (mem_Ioo_of_openSimplex hy)).mp h2
      rw [eq_pt hx, eq_pt hy]
      rcases h1' with e1 | e1 <;> rcases h2' with e2 | e2 <;> simp [e1, e2]
    · have key : ∀ s r, s ∈ Ioo (0:ℝ) 1 → r ∈ Ioo (0:ℝ) 1 → F20 s = 0 → F20 r = 0 →
          pt s ∈ openSimplex (Fin 2) ∧ pt r ∈ openSimplex (Fin 2) ∧
          replicatorField (logFitCoeff pd20 (pt r)) (pt s) = 0 ∧
          replicatorField (logFitCoeff pd20 (pt s)) (pt r) = 0 := by
        intro s r hs hr hFs hFr
        refine ⟨pt_mem hs, pt_mem hr, (restPoint_iff (pt_mem hs) (pt_mem hr)).mpr ?_⟩
        simpa [pt] using ⟨hFs, hFr⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact key a a haI haI hFa hFa
      · exact key a b haI hbI hFa hFb
      · exact key b a hbI haI hFb hFa
      · exact key b b hbI hbI hFb hFb
  · rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · simp [hne]
    · simp [hne]
    · simp [hne]

/-! ### The linearisation at the four rest points -/

/-- The derivative of the lead: `d/dy (−2 ln y − ln(1 − y)) = (3y − 2)/(y(1 − y))`. -/
lemma hasDerivAt_pdLead {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    HasDerivAt pdLead ((3 * y - 2) / (y * (1 - y))) y := by
  have hl := (Real.hasDerivAt_log h0.ne').const_mul (-2)
  have hm : HasDerivAt (fun y => Real.log (1 - y)) ((-1) / (1 - y)) y := by
    have := ((hasDerivAt_id y).const_sub 1).log (by simp; linarith)
    simpa using this
  have := hl.sub hm
  unfold pdLead
  convert this using 1
  have : 1 - y ≠ 0 := by linarith
  field_simp
  ring

/-- The field of the symmetric game in the coordinates `(x₁, y₁) ∈ (0, 1)²`, after
raising every payoff by `20` and restoring the coefficient:
`(ẋ₁, ẏ₁) = (x₁(1 − x₁) F(y₁), y₁(1 − y₁) F(x₁))` (`X20_eq_replicator`). -/
noncomputable def X20 (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 - z.1) * F20 z.2, z.2 * (1 - z.2) * F20 z.1)

/-- `X20` is eq. (3) in the coordinates `(x₁, y₁)`. -/
lemma X20_eq_replicator {x y : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2))
    (hy : y ∈ openSimplex (Fin 2)) :
    X20 (x 0, y 0) = (replicatorField (logFitCoeff pd20 y) x 0,
      replicatorField (logFitCoeff pd20 x) y 0) := by
  rw [(replicatorField_two hx).1, (replicatorField_two hy).1, logFitCoeff_pd20_sub hy,
    logFitCoeff_pd20_sub hx]
  rfl

/-- The derivative of `pdLead − c20`. -/
noncomputable def dF (y : ℝ) : ℝ := (3 * y - 2) / (y * (1 - y))

/-- The Jacobian of `X20` at an interior point `(p, q)`:
`[[(1 − 2p) F(q), p(1 − p) F'(q)], [q(1 − q) F'(p), (1 − 2q) F(p)]]`. -/
lemma hasFDerivAt_X20 {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    HasFDerivAt X20
      ((((1 - 2 * p) * F20 q) • ContinuousLinearMap.fst ℝ ℝ ℝ
          + (p * (1 - p) * dF q) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((q * (1 - q) * dF p) • ContinuousLinearMap.fst ℝ ℝ ℝ
          + ((1 - 2 * q) * F20 p) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (p, q) := by
  have hFq : HasDerivAt F20 (dF q) q := (hasDerivAt_pdLead hq.1 hq.2).sub_const c20
  have hFp : HasDerivAt F20 (dF p) p := (hasDerivAt_pdLead hp.1 hp.2).sub_const c20
  have hfst : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (p, q) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (p, q) :=
    hasFDerivAt_snd
  have h1 := (hfst.mul (hfst.const_sub 1)).mul (hFq.comp_hasFDerivAt (p, q) hsnd)
  have h2 := (hsnd.mul (hsnd.const_sub 1)).mul (hFp.comp_hasFDerivAt (p, q) hfst)
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [Prod.ext_iff]
  constructor
  · simp
    ring
  · simp
    ring

/-- At an interior rest point `(p, q)` (`F(p) = F(q) = 0`) the Jacobian of `X20` is
`[[0, p(1 − p) F'(q)], [q(1 − q) F'(p), 0]]`: its trace is `0` and its determinant is
`−(∂ẋ₁/∂y₁)(∂ẏ₁/∂x₁) = −(3p − 2)(3q − 2)`. -/
lemma jacobian_X20 {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) (hFp : F20 p = 0)
    (hFq : F20 q = 0) :
    (fderiv ℝ X20 (p, q) (1, 0)).1 = 0 ∧ (fderiv ℝ X20 (p, q) (0, 1)).2 = 0 ∧
    (fderiv ℝ X20 (p, q) (1, 0)).1 * (fderiv ℝ X20 (p, q) (0, 1)).2
      - (fderiv ℝ X20 (p, q) (0, 1)).1 * (fderiv ℝ X20 (p, q) (1, 0)).2
      = -((3 * p - 2) * (3 * q - 2)) := by
  rw [(hasFDerivAt_X20 hp hq).fderiv]
  have e1 : p * (1 - p) * dF q * (q * (1 - q) * dF p) = (3 * p - 2) * (3 * q - 2) := by
    have hp0 : p ≠ 0 := hp.1.ne'
    have hp1 : 1 - p ≠ 0 := by linarith [hp.2]
    have hq0 : q ≠ 0 := hq.1.ne'
    have hq1 : 1 - q ≠ 0 := by linarith [hq.2]
    unfold dF
    field_simp
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, hFp, hFq]
  refine ⟨by ring, by ring, ?_⟩
  linear_combination -e1

/-! DEVIATION (Remark 2.2, "two saddles and two centres"): proved for the linearisation only. At
the four rest points `(a, a)`, `(b, b)` the Jacobian determinant is negative (saddles); at
`(a, b)`, `(b, a)` it is positive with zero trace, which makes them centres of the linearisation.
That they are centres of the nonlinear flow (and not foci) is not proved here; it would follow
from the conserved quantity of the decoupled field (`v̇ = F(y₁)`, `ẇ = F(x₁)` in log-odds). -/

/-- Remark 2.2: "the symmetric game gains four interior rest points: two saddles and two centres",
for the linearisation in the coordinates `(x₁, y₁)`. With `a < 2/3 < b` the two zeros of the
velocity with the coefficient restored: at `(a, a)` and `(b, b)` the Jacobian determinant of
`X20` is negative (saddles); at `(a, b)` and `(b, a)` it is positive and the trace is zero
(linear centres). -/
theorem _root_.DominanceInversion.remark_2_2_saddles_centres :
    ∃ a b : ℝ, 0.56 < a ∧ a < 0.57 ∧ 0.76 < b ∧ b < 0.77 ∧ F20 a = 0 ∧ F20 b = 0 ∧
      (∀ p ∈ ({a, b} : Set ℝ), ∀ q ∈ ({a, b} : Set ℝ),
        (fderiv ℝ X20 (p, q) (1, 0)).1 + (fderiv ℝ X20 (p, q) (0, 1)).2 = 0 ∧
        ((p = q → (fderiv ℝ X20 (p, q) (1, 0)).1 * (fderiv ℝ X20 (p, q) (0, 1)).2
            - (fderiv ℝ X20 (p, q) (0, 1)).1 * (fderiv ℝ X20 (p, q) (1, 0)).2 < 0) ∧
         (p ≠ q → 0 < (fderiv ℝ X20 (p, q) (1, 0)).1 * (fderiv ℝ X20 (p, q) (0, 1)).2
            - (fderiv ℝ X20 (p, q) (0, 1)).1 * (fderiv ℝ X20 (p, q) (1, 0)).2))) := by
  obtain ⟨a, b, ha1, ha2, hb1, hb2, hab, -⟩ := remark_2_2_nullclines
  have haI : a ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbI : b ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hFa : F20 a = 0 := (hab a haI).mpr (Or.inl rfl)
  have hFb : F20 b = 0 := (hab b hbI).mpr (Or.inr rfl)
  refine ⟨a, b, ha1, ha2, hb1, hb2, hFa, hFb, fun p hp q hq => ?_⟩
  have hpI : p ∈ Ioo (0:ℝ) 1 := by rcases hp with rfl | rfl <;> assumption
  have hqI : q ∈ Ioo (0:ℝ) 1 := by rcases hq with rfl | rfl <;> assumption
  have hFp : F20 p = 0 := by rcases hp with rfl | rfl <;> assumption
  have hFq : F20 q = 0 := by rcases hq with rfl | rfl <;> assumption
  obtain ⟨j11, j22, hdet⟩ := jacobian_X20 hpI hqI hFp hFq
  refine ⟨by rw [j11, j22, add_zero], ?_, ?_⟩
  · intro hpq
    rw [hdet, ← hpq]
    rcases hp with rfl | rfl
    · nlinarith
    · nlinarith
  · intro hpq
    rw [hdet]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · nlinarith
    · nlinarith
    · exact absurd rfl hpq

/-! ## "Such a constant leaves the boundary orientations intact" (Remark 2.2)

For a two-action agent the fitness difference `f₁ − f₂` at the opponent state
`y = (σ(w), 1 − σ(w))` is `v̇_Log = vLog Δ₀ Δ₁ w` under (5) (`Multinomial.logFit_sub_sigPt`), and
`vLog Δ₀ Δ₁ w + (ln C₁ − ln C₂)` with the multinomial coefficients `C₁`, `C₂` of the two rows
restored (`Multinomial.logFitCoeff_sub_sigPt`). The boundary orientations are the signs of the
velocity near the edges `y₂ → 0` (`w → +∞`) and `y₂ → 1` (`w → −∞`) (Appendix A, Part I:
"`sign(lim_{y₂→0} v̇_Log) = sign(Δ₁)`, `sign(lim_{y₂→1} v̇_Log) = sign(Δ₀)`"). -/

/-- The opponent state `(σ(w), 1 − σ(w))` with log-odds `w`. -/
noncomputable def sigPt (w : ℝ) : Fin 2 → ℝ := pt (Real.sigmoid w)

lemma sigPt_mem (w : ℝ) : sigPt w ∈ openSimplex (Fin 2) :=
  pt_mem ⟨Real.sigmoid_pos w, Real.sigmoid_lt_one w⟩

/-- Under (5), `f₁ − f₂ = v̇_Log = −Δ₀ ln y₁ − Δ₁ ln y₂` at `y = (σ(w), 1 − σ(w))`, with
`Δ₀ = A₂₁ − A₁₁ = T − R` and `Δ₁ = A₂₂ − A₁₂ = P − S`. -/
lemma logFit_sub_sigPt (A : Matrix (Fin 2) (Fin 2) ℝ) (w : ℝ) :
    logFit A (sigPt w) 0 - logFit A (sigPt w) 1 = vLog (A 1 0 - A 0 0) (A 1 1 - A 0 1) w := by
  rw [Inversion.logFit_sub, Fin.sum_univ_two]
  simp only [sigPt, pt, vLog, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- With the coefficient restored the fitness difference is `v̇_Log` plus the constant
`ln C₁ − ln C₂`. -/
lemma logFitCoeff_sub (A : Matrix (Fin 2) (Fin 2) ℕ) (y : Fin 2 → ℝ) :
    logFitCoeff A y 0 - logFitCoeff A y 1
      = logFit (fun i k => (A i k : ℝ)) y 0 - logFit (fun i k => (A i k : ℝ)) y 1
        + (logCoeff (A 0) - logCoeff (A 1)) := by
  simp only [logFitCoeff]
  ring

lemma logFitCoeff_sub_sigPt (A : Matrix (Fin 2) (Fin 2) ℕ) (w : ℝ) :
    logFitCoeff A (sigPt w) 0 - logFitCoeff A (sigPt w) 1
      = vLog ((A 1 0 : ℝ) - A 0 0) ((A 1 1 : ℝ) - A 0 1) w + (logCoeff (A 0) - logCoeff (A 1)) := by
  rw [logFitCoeff_sub]
  congr 1
  exact logFit_sub_sigPt (fun i k => (A i k : ℝ)) w

/-- For `b ≠ 0` and any `a`, `c`, the function `a splus(−w) + b splus(w) + c` has the sign of
`b` for all large `w` (as `w < splus w` and `0 < splus(−w) ≤ ln 2 < 1` for `w ≥ 0`). -/
lemma eventually_sign_splus (a : ℝ) {b : ℝ} (hb : b ≠ 0) (c : ℝ) :
    ∀ᶠ w in atTop, SignType.sign (a * splus (-w) + b * splus w + c) = SignType.sign b := by
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hbound : ∀ w : ℝ, 0 ≤ w → |a * splus (-w)| ≤ |a| := fun w hw => by
    rw [abs_mul, abs_of_pos (splus_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg a)
      ((splus_le_log_two (neg_nonpos.2 hw)).trans hl2)
  rcases hb.lt_or_gt with hb | hb
  · filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop ((|a| + |c|) / (-b))]
      with w hw0 hw
    have h1 := (abs_le.1 (hbound w hw0)).2
    have h2 : b * splus w ≤ b * w := mul_le_mul_of_nonpos_left (lt_splus w).le hb.le
    have h3 : |a| + |c| < w * -b := (div_lt_iff₀ (neg_pos.2 hb)).1 hw
    have h4 := le_abs_self c
    rw [sign_neg (by nlinarith), sign_neg hb]
  · filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop ((|a| + |c|) / b)]
      with w hw0 hw
    have h1 := (abs_le.1 (hbound w hw0)).1
    have h2 : b * w ≤ b * splus w := mul_le_mul_of_nonneg_left (lt_splus w).le hb.le
    have h3 : |a| + |c| < w * b := (div_lt_iff₀ hb).1 hw
    have h4 := neg_abs_le c
    rw [sign_pos (by nlinarith), sign_pos hb]

/-- Remark 2.2, "such a constant leaves the boundary orientations intact when both boundary
incentives [...] are non-zero", in log-odds coordinates: for every real constant `c`
the velocity `v̇_Log + c` has the sign of `Δ₁` for all large `w` (near the edge `y₂ → 0`) and
the sign of `Δ₀` for all sufficiently negative `w` (near the edge `y₂ → 1`), exactly as
`v̇_Log` itself: `|v̇_Log| → ∞` at an end whenever the corresponding differential is non-zero. -/
theorem vLog_add_const_sign_eventually {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ ≠ 0) (h1 : Δ₁ ≠ 0) (c : ℝ) :
    (∀ᶠ w in atTop, SignType.sign (vLog Δ₀ Δ₁ w + c) = SignType.sign Δ₁ ∧
        SignType.sign (vLog Δ₀ Δ₁ w) = SignType.sign Δ₁) ∧
    (∀ᶠ w in atBot, SignType.sign (vLog Δ₀ Δ₁ w + c) = SignType.sign Δ₀ ∧
        SignType.sign (vLog Δ₀ Δ₁ w) = SignType.sign Δ₀) := by
  constructor
  · filter_upwards [eventually_sign_splus Δ₀ h1 c, eventually_sign_splus Δ₀ h1 0]
      with w hc hz
    rw [vLog_eq_splus]
    exact ⟨hc, by simpa using hz⟩
  · have hc := tendsto_neg_atBot_atTop.eventually (eventually_sign_splus Δ₁ h0 c)
    have hz := tendsto_neg_atBot_atTop.eventually (eventually_sign_splus Δ₁ h0 0)
    filter_upwards [hc, hz] with w hc hz
    simp only [neg_neg, add_zero] at hc hz
    rw [vLog_eq_splus, add_comm (Δ₀ * splus (-w)) (Δ₁ * splus w)]
    exact ⟨hc, hz⟩

/-- For a fully indifferent agent with natural-number counts (`Δ₀ = Δ₁ = 0`) the two rows are
equal, so the restored coefficients are equal and the fitness difference is the same with and
without them. -/
lemma logFitCoeff_sub_of_indifferent (A : Matrix (Fin 2) (Fin 2) ℕ)
    (h0 : (A 1 0 : ℝ) - A 0 0 = 0) (h1 : (A 1 1 : ℝ) - A 0 1 = 0) (y : Fin 2 → ℝ) :
    logFitCoeff A y 0 - logFitCoeff A y 1
      = logFit (fun i k => (A i k : ℝ)) y 0 - logFit (fun i k => (A i k : ℝ)) y 1 := by
  have hrow : A 0 = A 1 := by
    funext k
    fin_cases k
    · exact_mod_cast (sub_eq_zero.1 h0).symm
    · exact_mod_cast (sub_eq_zero.1 h1).symm
  rw [logFitCoeff_sub, hrow, sub_self, add_zero]

/-- **Remark 2.2**: "Restoring it would add the constant `ln(N_i!/Π_k A_ik!)`, with
`N_i = Σ_k A_ik`, to the fitness of strategy `i`. In a two-action game such a constant leaves the
boundary orientations intact when both boundary incentives [...] are non-zero". For a two-action
agent with natural-number counts `A` and BOTH boundary incentives `Δ₀ = A₂₁ − A₁₁ ≠ 0`,
`Δ₁ = A₂₂ − A₁₂ ≠ 0`, the fitness difference `f₁ − f₂` at `y = (σ(w), 1 − σ(w))` is `v̇_Log`
under (5) and `v̇_Log + (ln C₁ − ln C₂)` with the coefficients restored, and the two have the same
sign (that of `Δ₁`) for all large `w` (near the edge `y₂ → 0`) and the same sign (that of `Δ₀`)
for all sufficiently negative `w` (near the edge `y₂ → 1`).

The hypothesis `Δ₀ ≠ 0 ≠ Δ₁` cannot be dropped ("but not always when one of them is zero"):
`remark_2_2_boundary_orientation_changes` (with `Δ₀ = 0 < Δ₁` the orientation near `y₂ → 1`
is reversed). For `Δ₀ = Δ₁ = 0` the coefficient adds nothing
(`Multinomial.logFitCoeff_sub_of_indifferent`). -/
theorem _root_.DominanceInversion.remark_2_2_boundary_orientation_intact
    (A : Matrix (Fin 2) (Fin 2) ℕ) (h0 : (A 1 0 : ℝ) - A 0 0 ≠ 0)
    (h1 : (A 1 1 : ℝ) - A 0 1 ≠ 0) :
    (∀ w, logFitCoeff A (sigPt w) 0 - logFitCoeff A (sigPt w) 1
        = vLog ((A 1 0 : ℝ) - A 0 0) ((A 1 1 : ℝ) - A 0 1) w
          + (logCoeff (A 0) - logCoeff (A 1))) ∧
    (∀ w, logFit (fun i k => (A i k : ℝ)) (sigPt w) 0 - logFit (fun i k => (A i k : ℝ)) (sigPt w) 1
        = vLog ((A 1 0 : ℝ) - A 0 0) ((A 1 1 : ℝ) - A 0 1) w) ∧
    (∀ᶠ w in atTop,
      SignType.sign (logFitCoeff A (sigPt w) 0 - logFitCoeff A (sigPt w) 1)
          = SignType.sign ((A 1 1 : ℝ) - A 0 1) ∧
        SignType.sign (logFit (fun i k => (A i k : ℝ)) (sigPt w) 0
          - logFit (fun i k => (A i k : ℝ)) (sigPt w) 1)
          = SignType.sign ((A 1 1 : ℝ) - A 0 1)) ∧
    (∀ᶠ w in atBot,
      SignType.sign (logFitCoeff A (sigPt w) 0 - logFitCoeff A (sigPt w) 1)
          = SignType.sign ((A 1 0 : ℝ) - A 0 0) ∧
        SignType.sign (logFit (fun i k => (A i k : ℝ)) (sigPt w) 0
          - logFit (fun i k => (A i k : ℝ)) (sigPt w) 1)
          = SignType.sign ((A 1 0 : ℝ) - A 0 0)) := by
  have hl : ∀ w, logFit (fun i k => (A i k : ℝ)) (sigPt w) 0
      - logFit (fun i k => (A i k : ℝ)) (sigPt w) 1
        = vLog ((A 1 0 : ℝ) - A 0 0) ((A 1 1 : ℝ) - A 0 1) w := fun w =>
    logFit_sub_sigPt _ w
  obtain ⟨htop, hbot⟩ := vLog_add_const_sign_eventually h0 h1 (logCoeff (A 0) - logCoeff (A 1))
  refine ⟨logFitCoeff_sub_sigPt A, hl, ?_, ?_⟩
  · filter_upwards [htop] with w hw
    rw [logFitCoeff_sub_sigPt, hl]
    exact hw
  · filter_upwards [hbot] with w hw
    rw [logFitCoeff_sub_sigPt, hl]
    exact hw

/-- The counts `[[1, 0], [1, 1]]`: `(R, S, T, P) = (1, 0, 1, 1)`. -/
def halfCounts : Matrix (Fin 2) (Fin 2) ℕ := !![1, 0; 1, 1]

/-- The same game as real payoffs: `Δ₀ = T − R = 0`, `Δ₁ = P − S = 1`. -/
def halfPayoffs : Payoffs := ⟨1, 0, 1, 1⟩

lemma halfCounts_cast : (fun i k => (halfCounts i k : ℝ)) = halfPayoffs.toMatrix := by
  funext i k
  fin_cases i <;> fin_cases k <;> simp [halfCounts, halfPayoffs, Payoffs.toMatrix]

lemma logCoeff_halfCounts_zero : logCoeff (halfCounts 0) = 0 := by
  have : Nat.multinomial Finset.univ (halfCounts 0) = 1 := by
    show Nat.multinomial Finset.univ ![1, 0] = 1
    rw [Nat.multinomial_univ_two]
    decide
  rw [logCoeff, this, Nat.cast_one, Real.log_one]

lemma logCoeff_halfCounts_one : logCoeff (halfCounts 1) = Real.log 2 := by
  have : Nat.multinomial Finset.univ (halfCounts 1) = 2 := by
    show Nat.multinomial Finset.univ ![1, 1] = 2
    rw [Nat.multinomial_univ_two]
    decide
  rw [logCoeff, this]
  norm_num

/-- Under (5): `f₁ − f₂ = −ln y₂` for the counts `[[1, 0], [1, 1]]`. -/
lemma logFit_half_sub (y : Fin 2 → ℝ) :
    logFit halfPayoffs.toMatrix y 0 - logFit halfPayoffs.toMatrix y 1 = -Real.log (y 1) := by
  rw [Inversion.logFit_sub, Fin.sum_univ_two]
  simp [halfPayoffs, Payoffs.toMatrix]

/-- **Remark 2.2**: such a constant leaves the boundary orientations intact "when both boundary
incentives [...] are non-zero, but not always when one of them is zero, since the log-linear
velocity then tends to zero at one edge". An instance of the second case: the
counts `A = [[1, 0], [1, 1]]`, i.e. `(R, S, T, P) = (1, 0, 1, 1)`, `Δ₀ = 0 < Δ₁ = 1`, so
Strategy 2 weakly but not strictly dominates Strategy 1 (the case "When one strategy dominates
another" that the remark goes on to discuss). The log-coefficients of the rows are
`ln(1!/(1! 0!)) = 0` and `ln(2!/(1! 1!)) = ln 2`. Under (5) the fitness difference
`f₁ − f₂ = −ln y₂` is positive at every interior state and tends to `0` from above as `y₂ → 1`
(`w → −∞`, with `y = (σ(w), 1 − σ(w))`); with the coefficient restored it is
`−ln y₂ − ln 2 = −ln(2 y₂)`, which is negative at every interior state with `y₂ > 1/2` and tends
to `−ln 2 < 0` as `y₂ → 1`. So the orientation of the flow near the edge `y₂ → 1` is reversed,
towards the dominant strategy. The case with both `Δ₀ ≠ 0` and `Δ₁ ≠ 0` is
`remark_2_2_boundary_orientation_intact`. -/
theorem _root_.DominanceInversion.remark_2_2_boundary_orientation_changes :
    halfPayoffs.Δ₀ = 0 ∧ halfPayoffs.Δ₁ = 1 ∧
    RowDominates halfPayoffs.toMatrix 1 0 ∧ ¬ StrictlyDominant halfPayoffs.toMatrix 1 ∧
    (fun i k => (halfCounts i k : ℝ)) = halfPayoffs.toMatrix ∧
    logCoeff (halfCounts 0) = 0 ∧ logCoeff (halfCounts 1) = Real.log 2 ∧
    (∀ y ∈ openSimplex (Fin 2),
      logFit halfPayoffs.toMatrix y 0 - logFit halfPayoffs.toMatrix y 1 = -Real.log (y 1) ∧
      0 < logFit halfPayoffs.toMatrix y 0 - logFit halfPayoffs.toMatrix y 1) ∧
    (∀ y ∈ openSimplex (Fin 2),
      logFitCoeff halfCounts y 0 - logFitCoeff halfCounts y 1 = -Real.log (y 1) - Real.log 2 ∧
      (1 / 2 < y 1 → logFitCoeff halfCounts y 0 - logFitCoeff halfCounts y 1 < 0)) ∧
    Tendsto (fun w => logFit halfPayoffs.toMatrix (sigPt w) 0
      - logFit halfPayoffs.toMatrix (sigPt w) 1) atBot (𝓝[>] 0) ∧
    Tendsto (fun w => logFitCoeff halfCounts (sigPt w) 0 - logFitCoeff halfCounts (sigPt w) 1)
      atBot (𝓝 (-Real.log 2)) ∧
    -Real.log 2 < 0 := by
  have hΔ0 : halfPayoffs.Δ₀ = 0 := by norm_num [halfPayoffs, Payoffs.Δ₀]
  have hΔ1 : halfPayoffs.Δ₁ = 1 := by norm_num [halfPayoffs, Payoffs.Δ₁]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the difference with the coefficient restored
  have hcoeff : ∀ y : Fin 2 → ℝ, logFitCoeff halfCounts y 0 - logFitCoeff halfCounts y 1
      = -Real.log (y 1) - Real.log 2 := fun y => by
    rw [logFitCoeff_sub, halfCounts_cast, logFit_half_sub, logCoeff_halfCounts_zero,
      logCoeff_halfCounts_one]
    ring
  -- in log-odds: `−ln y₂ = splus w`
  have hsp : ∀ w, -Real.log (sigPt w 1) = splus w := fun w => by
    simp only [sigPt, pt, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [log_one_sub_sigmoid, neg_neg]
  have hsp0 : Tendsto splus atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Real.tendsto_exp_atBot
      (fun w => (splus_pos w).le) (fun w => splus_le_exp w)
  refine ⟨hΔ0, hΔ1, ?_, ?_, halfCounts_cast, logCoeff_halfCounts_zero, logCoeff_halfCounts_one,
    fun y hy => ⟨logFit_half_sub y, ?_⟩, fun y hy => ⟨hcoeff y, fun h => ?_⟩, ?_, ?_,
    neg_neg_of_pos hl2⟩
  · refine ⟨fun k => ?_, ⟨1, ?_⟩⟩
    · fin_cases k <;> norm_num [halfPayoffs, Payoffs.toMatrix]
    · norm_num [halfPayoffs, Payoffs.toMatrix]
  · intro h
    have := h 0 (by decide) 0
    norm_num [halfPayoffs, Payoffs.toMatrix] at this
  · rw [logFit_half_sub]
    have h1 : y 1 < 1 := by
      have := hy.1 0
      rw [y_one_eq hy]
      linarith
    exact neg_pos.2 (Real.log_neg (hy.1 1) h1)
  · rw [hcoeff]
    have h2 : Real.log 2 + Real.log (y 1) = Real.log (2 * y 1) :=
      (Real.log_mul two_ne_zero (hy.1 1).ne').symm
    have h3 : 0 < Real.log (2 * y 1) := Real.log_pos (by linarith)
    linarith
  · have e : (fun w => logFit halfPayoffs.toMatrix (sigPt w) 0
        - logFit halfPayoffs.toMatrix (sigPt w) 1) = splus := by
      funext w
      rw [logFit_half_sub, hsp]
    rw [e]
    exact tendsto_nhdsWithin_iff.2 ⟨hsp0, Eventually.of_forall splus_pos⟩
  · have e : (fun w => logFitCoeff halfCounts (sigPt w) 0 - logFitCoeff halfCounts (sigPt w) 1)
        = fun w => splus w - Real.log 2 := by
      funext w
      rw [hcoeff, hsp]
    rw [e]
    simpa using hsp0.sub_const (Real.log 2)

end Multinomial

end DominanceInversion

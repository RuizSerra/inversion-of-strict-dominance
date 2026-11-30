import DominanceInversion.Displacement
import DominanceInversion.Asymptotics

/-!
# The symmetric Stag Hunt of Remark 3.2 and Figure 1

Remark 3.2 (second part) and Figure 1 study the symmetric Stag Hunt with
`(R, S, T, P) = (5, 0, 3, 3)` for both agents (`stagHunt`, `game`); Strategy 1 is Stag.

* The numbers (Remark 3.2): `Δ₀ = -2`, `Δ₁ = 3`, `η = -1/4` (`Δ₀_eq`, `Δ₁_eq`, `η_eq`); the game
  is a coordination game in `ℰ` (`isCoordination`, `game_not_inD`); the linear rest point is
  `y₁ = 3/5 = 0.600` (`vLin_eq_zero_iff_three_fifths`); the log-linear rest point solves
  `y₁² = (1 - y₁)³` (`uLog_eq_zero_iff`, `vLog_eq_zero_iff_sq_eq_cube`), whose unique root in
  `(0, 1)` (`existsUnique_root`) is `y† = σ(w†)` (`wDagger`, `yDagger`) with
  `0.4301 < y† < 0.4302` (`yDagger_bounds`), so `y† ≈ 0.430` (`yDagger_approx`); "Hare remains
  risk-dominant" (`hare_riskDominant`, `hare_riskDominant_product`); `y† < 1/2 < 0.6`
  (`yDagger_lt_half_lt_three_fifths`); the thresholds of commitment to Stag
  (`vLog_pos_iff`, `vLin_pos_iff`).
* The anti-diagonal identities (Remark 3.2): `φ(u) = 2 ln u - 3 ln(1 - u)` and
  `φ_Lin(u) = 5u - 3` are the two velocities (`vLog_eq_φ`, `vLin_eq_φLin`); `ẋ₁ = x₁(1 - x₁) φ(y₁)`
  (`replicator_log`, `replicator_lin`); on `x₁ + y₁ = 1`,
  `d/dt(x₁ + y₁) = x₁y₁(φ(x₁) + φ(y₁)) = -x₁y₁ ln(x₁y₁) > 0` and `= -x₁y₁ < 0` under the linear
  model (`antidiagonal_log`, `antidiagonal_lin`, and along trajectories of eq. (3):
  `deriv_antidiagonal_log`, `deriv_antidiagonal_lin`).
* Basins (Remark 3.2), in log-odds coordinates where the anti-diagonal is `v + w = 0`
  (`sigmoid_add_sigmoid_eq_one_iff`, `one_lt_sigmoid_add_sigmoid_iff`): every log-linear
  solution starting on or above the anti-diagonal stays strictly above it for `t > 0` and
  converges to mutual Stag (`log_above_antidiagonal`, also from a band below it:
  `log_band`); every linear solution starting on or below it converges to mutual Hare
  (`lin_below_antidiagonal`, and from a band above it: `lin_band`); the log-linear saddle
  `(w†, w†)` lies strictly below the line
  (`fieldLog_eq_zero_iff_eq`, `logSaddle_below`), the linear one strictly above
  (`fieldLin_eq_zero_iff_eq`, `linSaddle_above`); no log-linear solution starting on or above
  the line converges to the saddle (`log_not_tendsto_saddle`, `log_stableSet_below`), and
  symmetrically for the linear model (`lin_not_tendsto_saddle`); the diagonal is invariant
  (`log_diagonal_invariant`, `lin_diagonal_invariant`); the same for phase flows
  (`phaseFlow_log_above_antidiagonal`, `phaseFlow_lin_below_antidiagonal`).
* "More than half of the square" (Remark 3.2): the set of initial conditions in the open unit
  square whose log-linear orbit converges to mutual Stag (`stagBasin`) contains the closed
  triangle above the anti-diagonal and a band below it (`triangle_subset_stagBasin`,
  `band_subset_stagBasin`) and has Lebesgue measure `> 1/2` (`basin_volume_gt_half`); under
  the linear model the containment reverses and the basin of mutual Hare (`hareBasin`) has
  measure `> 1/2` (`lowerTriangle_subset_hareBasin`, `band_subset_hareBasin`,
  `hareBasin_volume_gt_half`).
* The Folk Theorem (Remark 3.2, "Two consequences follow"): the log-linear interior rest point
  is not a Nash equilibrium, the agent being strictly better off with Hare there
  (`logRestPoint_payoffs`, `logRestPoint_not_nash`); the mixed Nash equilibrium is the linear
  rest point `(3/5, 3/5)` (`wStar`, `linRestPoint_nash`) and is not a log-linear rest point
  (`nash_not_logRestPoint`).

Solutions are taken on `[0, ∞)` with two-sided derivatives. That such solutions exist from every
initial condition and for all times (phase flows of `Game.fieldLog` and `Game.fieldLin`:
`exists_phaseFlow` with `Game.lipschitzWith_fieldLog`, `Game.lipschitzWith_fieldLin`) is proved
in `Flow.lean`, and their passage to interior trajectories of eq. (3) in `Reduction.lean`; this
file does not depend on either. All declarations are in the namespace
`DominanceInversion.StagHunt`.
-/

open Set Filter Topology MeasureTheory

namespace DominanceInversion

namespace StagHunt

open Characterisation Displacement

/-! ## The game and its numbers -/

/-- The Stag Hunt of Remark 3.2 and Figure 1: `(R, S, T, P) = (5, 0, 3, 3)`. -/
def stagHunt : Payoffs := ⟨5, 0, 3, 3⟩

/-- The symmetric Stag Hunt: both agents have the payoffs `(5, 0, 3, 3)`. -/
def game : Game := ⟨stagHunt, stagHunt⟩

/-- Remark 3.2: "`Δ₀ = -2`". -/
theorem Δ₀_eq : stagHunt.Δ₀ = -2 := by norm_num [stagHunt, Payoffs.Δ₀]

/-- Remark 3.2: "`Δ₁ = 3`". -/
theorem Δ₁_eq : stagHunt.Δ₁ = 3 := by norm_num [stagHunt, Payoffs.Δ₁]

/-- Remark 3.2: "and hence `η = -1/4 ≠ 0`". -/
theorem η_eq : stagHunt.η = -1 / 4 ∧ stagHunt.η ≠ 0 := by
  unfold Payoffs.η
  rw [Δ₀_eq, Δ₁_eq]
  norm_num

/-- The Stag Hunt is a coordination game in the sense of Corollary 3.1 (1). -/
theorem isCoordination : IsCoordination stagHunt := by
  norm_num [IsCoordination, stagHunt]

/-- Figure 1: "The game lies in Set `ℰ`." -/
theorem game_not_inD : ¬ game.InD :=
  not_inD_of_coordination game isCoordination isCoordination

lemma fieldLog_eq (z : ℝ × ℝ) : game.fieldLog z = (vLog (-2) 3 z.2, vLog (-2) 3 z.1) := by
  show (vLog stagHunt.Δ₀ stagHunt.Δ₁ z.2, vLog stagHunt.Δ₀ stagHunt.Δ₁ z.1) = _
  rw [Δ₀_eq, Δ₁_eq]

lemma fieldLin_eq (z : ℝ × ℝ) : game.fieldLin z = (vLin (-2) 3 z.2, vLin (-2) 3 z.1) := by
  show (vLin stagHunt.Δ₀ stagHunt.Δ₁ z.2, vLin stagHunt.Δ₀ stagHunt.Δ₁ z.1) = _
  rw [Δ₀_eq, Δ₁_eq]

lemma mul_neg_stag : (-2 : ℝ) * 3 < 0 := by norm_num

/-- The log-linear velocity of the Stag Hunt is strictly increasing. -/
lemma vLog_strictMono' : StrictMono (vLog (-2) 3) := vLog_strictMono (by norm_num) (by norm_num)

/-- The linear velocity of the Stag Hunt, `5 y₁ - 3`, is strictly increasing. -/
lemma vLin_strictMono' : StrictMono (vLin (-2) 3) := by
  intro a b hab
  rw [vLin_eq, vLin_eq]
  have := Real.sigmoid_lt hab
  linarith

/-- Remark 3.2: "the linear rest point is the mixed Nash equilibrium at `y₁^Nash = 0.600`". -/
theorem vLin_eq_zero_iff_three_fifths (w : ℝ) : vLin (-2) 3 w = 0 ↔ Real.sigmoid w = 3 / 5 := by
  rw [Displacement.vLin_eq_zero_iff mul_neg_stag]
  norm_num

/-- Remark 3.2: "the log-linear rest point solves `y₁² = (1 - y₁)³`", in the opponent's
probability `y₁ ∈ (0, 1)`. -/
theorem uLog_eq_zero_iff {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    uLog (-2) 3 y = 0 ↔ y ^ 2 = (1 - y) ^ 3 := by
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have e : uLog (-2) 3 y = Real.log (y ^ 2) - Real.log ((1 - y) ^ 3) := by
    unfold uLog
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [e, sub_eq_zero]
  constructor
  · intro h
    exact Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) h
  · intro h
    rw [h]

/-- Remark 3.2: the log-linear rest point condition in log-odds coordinates. -/
theorem vLog_eq_zero_iff_sq_eq_cube (w : ℝ) :
    vLog (-2) 3 w = 0 ↔ Real.sigmoid w ^ 2 = (1 - Real.sigmoid w) ^ 3 := by
  rw [vLog_eq_uLog]
  exact uLog_eq_zero_iff ⟨Real.sigmoid_pos w, Real.sigmoid_lt_one w⟩

/-- `p(y) = y² - (1 - y)³` is strictly increasing on `[0, 1]`. -/
lemma poly_strictMonoOn : StrictMonoOn (fun y : ℝ => y ^ 2 - (1 - y) ^ 3) (Icc 0 1) := by
  intro a ha b hb hab
  have h1 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.1 two_ne_zero
  have h2 : (1 - b) ^ 3 < (1 - a) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (by linarith [hb.2]) (by norm_num)
  simp only
  linarith

/-- The zero `w†` of the log-linear velocity of the Stag Hunt. -/
noncomputable def wDagger : ℝ := Classical.choose (exists_vLog_eq_zero mul_neg_stag)

lemma vLog_wDagger : vLog (-2) 3 wDagger = 0 :=
  Classical.choose_spec (exists_vLog_eq_zero mul_neg_stag)

lemma vLog_eq_zero_iff_eq (w : ℝ) : vLog (-2) 3 w = 0 ↔ w = wDagger :=
  ⟨fun h => vLog_strictMono'.injective (h.trans vLog_wDagger.symm), fun h => h ▸ vLog_wDagger⟩

/-- The log-linear rest point `y₁† = σ(w†)` of Remark 3.2 and Figure 1. -/
noncomputable def yDagger : ℝ := Real.sigmoid wDagger

lemma yDagger_mem : yDagger ∈ Ioo (0 : ℝ) 1 := ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- `y†² = (1 - y†)³`. -/
theorem yDagger_root : yDagger ^ 2 = (1 - yDagger) ^ 3 :=
  (vLog_eq_zero_iff_sq_eq_cube wDagger).mp vLog_wDagger

/-- The equation `y² = (1 - y)³` has exactly one root in `(0, 1)`, namely `y†`. -/
theorem existsUnique_root : ∃! y, y ∈ Ioo (0 : ℝ) 1 ∧ y ^ 2 = (1 - y) ^ 3 := by
  refine ⟨yDagger, ⟨yDagger_mem, yDagger_root⟩, fun y ⟨hy, hr⟩ => ?_⟩
  have hd := yDagger_mem
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := poly_strictMonoOn ⟨hy.1.le, hy.2.le⟩ ⟨hd.1.le, hd.2.le⟩ hlt
    simp only at this
    linarith [yDagger_root]
  · have := poly_strictMonoOn ⟨hd.1.le, hd.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hgt
    simp only at this
    linarith [yDagger_root]

/-- Remark 3.2, "giving `y₁† ≈ 0.430`": the root lies in `(0.4301, 0.4302)`, by the signs of
`y² - (1 - y)³` at the two endpoints. -/
theorem yDagger_bounds : (0.4301 : ℝ) < yDagger ∧ yDagger < 0.4302 := by
  have hd := yDagger_mem
  have hD : yDagger ∈ Icc (0 : ℝ) 1 := ⟨hd.1.le, hd.2.le⟩
  have hp : yDagger ^ 2 - (1 - yDagger) ^ 3 = 0 := by rw [yDagger_root]; ring
  constructor
  · have hlo : (0.4301 : ℝ) ^ 2 - (1 - 0.4301) ^ 3 < 0 := by norm_num
    by_contra h
    push Not at h
    have := poly_strictMonoOn.monotoneOn hD ⟨by norm_num, by norm_num⟩ h
    linarith
  · have hhi : 0 < (0.4302 : ℝ) ^ 2 - (1 - 0.4302) ^ 3 := by norm_num
    by_contra h
    push Not at h
    have := poly_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ hD h
    linarith

/-- Remark 3.2: `y₁† ≈ 0.430` to three decimals, i.e. `0.4295 < y† < 0.4305`. -/
theorem yDagger_approx : (0.4295 : ℝ) < yDagger ∧ yDagger < 0.4305 := by
  obtain ⟨h1, h2⟩ := yDagger_bounds
  constructor <;> linarith

/-- Remark 3.2: "`y₁^Nash = 0.600 > 1/2`" and "`y₁† ≈ 0.430 < 1/2`". -/
theorem yDagger_lt_half_lt_three_fifths : yDagger < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 5 := by
  obtain ⟨-, h2⟩ := yDagger_bounds
  exact ⟨by linarith, by norm_num⟩

/-- `w† < 0`, i.e. `y† < 1/2`. -/
lemma wDagger_neg : wDagger < 0 := by
  have h0 : 0 < vLog (-2) 3 0 := by
    rw [vLog_eq_splus, neg_zero, splus_zero]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have h0' : vLog (-2) 3 wDagger < vLog (-2) 3 0 := by rw [vLog_wDagger]; exact h0
  exact vLog_strictMono'.lt_iff_lt.mp h0'

/-- Remark 3.2: "Hare remains risk-dominant, since `|Δ₁| = 3 > |Δ₀| = 2`". -/
theorem hare_riskDominant :
    |stagHunt.Δ₁| = 3 ∧ |stagHunt.Δ₀| = 2 ∧ |stagHunt.Δ₀| < |stagHunt.Δ₁| := by
  rw [Δ₀_eq, Δ₁_eq]
  norm_num

/-- Risk dominance in the sense of Harsanyi and Selten: the product of the deviation losses at
mutual Hare, `(P - S)² = 9`, exceeds that at mutual Stag, `(R - T)² = 4`. -/
theorem hare_riskDominant_product :
    (stagHunt.R - stagHunt.T) * (stagHunt.R - stagHunt.T) <
      (stagHunt.P - stagHunt.S) * (stagHunt.P - stagHunt.S) := by
  norm_num [stagHunt]

/-- Remark 3.2: "Under log-linear dynamics, 43% confidence that the opponent hunts stag suffices
to commit to stag": `v̇_Log > 0` iff the opponent's probability of Stag exceeds `y†`, which is
about 43% (`0.4301 < y† < 0.4302`, `yDagger_bounds`; so a confidence of exactly 43% does not
quite suffice). -/
theorem vLog_pos_iff (w : ℝ) : 0 < vLog (-2) 3 w ↔ yDagger < Real.sigmoid w := by
  rw [← vLog_wDagger, vLog_strictMono'.lt_iff_lt, yDagger, Real.sigmoid_lt_iff]

/-- Remark 3.2: "rather than 60%": `v̇_Lin > 0` iff the opponent's probability of Stag exceeds
`3/5`. -/
theorem vLin_pos_iff (w : ℝ) : 0 < vLin (-2) 3 w ↔ 3 / 5 < Real.sigmoid w := by
  rw [vLin_eq]
  constructor <;> intro h <;> linarith

/-! ## The anti-diagonal identities (Remark 3.2) -/

/-- Remark 3.2: `φ(u) = 2 ln u - 3 ln(1 - u)`. -/
noncomputable def φ (u : ℝ) : ℝ := 2 * Real.log u - 3 * Real.log (1 - u)

/-- Remark 3.2: `φ_Lin(u) = 5u - 3`. -/
def φLin (u : ℝ) : ℝ := 5 * u - 3

/-- `φ` is the log-linear velocity `v̇_Log = -Δ₀ ln y₁ - Δ₁ ln y₂` of the Stag Hunt, written in
the opponent's probability `u = y₁ = σ(w)`. -/
theorem vLog_eq_φ (w : ℝ) : vLog stagHunt.Δ₀ stagHunt.Δ₁ w = φ (Real.sigmoid w) := by
  rw [Δ₀_eq, Δ₁_eq]
  unfold vLog φ
  ring

/-- `φ_Lin` is the linear velocity `v̇_Lin = -Δ₀ y₁ - Δ₁ y₂` of the Stag Hunt. -/
theorem vLin_eq_φLin (w : ℝ) : vLin stagHunt.Δ₀ stagHunt.Δ₁ w = φLin (Real.sigmoid w) := by
  rw [Δ₀_eq, Δ₁_eq]
  unfold vLin φLin
  ring

lemma replicatorField_zero {f x : Fin 2 → ℝ} (hx : x 0 + x 1 = 1) :
    replicatorField f x 0 = x 0 * x 1 * (f 0 - f 1) := by
  unfold replicatorField
  rw [Fin.sum_univ_two]
  have : x 1 = 1 - x 0 := by linarith
  rw [this]
  ring

lemma sum_two {x : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2)) : x 0 + x 1 = 1 := by
  have := hx.2
  rwa [Fin.sum_univ_two] at this

/-- Remark 3.2: "Under the log-linear model `ẋ₁ = x₁(1 - x₁) φ(y₁)`" (eq. (3) with the fitness
eq. (5) of the Stag Hunt, first coordinate). -/
theorem replicator_log {x y : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2))
    (hy : y ∈ openSimplex (Fin 2)) :
    replicatorField (logFit stagHunt.toMatrix y) x 0 = x 0 * (1 - x 0) * φ (y 0) := by
  have hx1 := sum_two hx
  have hy1 : y 1 = 1 - y 0 := by linarith [sum_two hy]
  rw [replicatorField_zero hx1, logFit_sub, Δ₀_eq, Δ₁_eq, hy1, show x 1 = 1 - x 0 by linarith]
  unfold φ
  ring

/-- The same computation under the linear model: `ẋ₁ = x₁(1 - x₁) φ_Lin(y₁)`. -/
theorem replicator_lin {x y : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2))
    (hy : y ∈ openSimplex (Fin 2)) :
    replicatorField (linFit stagHunt.toMatrix y) x 0 = x 0 * (1 - x 0) * φLin (y 0) := by
  have hx1 := sum_two hx
  have hy1 : y 1 = 1 - y 0 := by linarith [sum_two hy]
  rw [replicatorField_zero hx1, linFit_sub, Δ₀_eq, Δ₁_eq, hy1, show x 1 = 1 - x 0 by linarith]
  unfold φLin
  ring

/-- Remark 3.2: "on the anti-diagonal we have
`d/dt(x₁ + y₁) = x₁y₁[φ(x₁) + φ(y₁)] = -x₁y₁ ln(x₁y₁) > 0`" (log-linear model; the right-hand
sides of eq. (3) for the two agents, at a point with `x₁ + y₁ = 1`). -/
theorem antidiagonal_log {x y : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2))
    (hy : y ∈ openSimplex (Fin 2)) (had : x 0 + y 0 = 1) :
    replicatorField (logFit stagHunt.toMatrix y) x 0 +
        replicatorField (logFit stagHunt.toMatrix x) y 0 = x 0 * y 0 * (φ (x 0) + φ (y 0)) ∧
      x 0 * y 0 * (φ (x 0) + φ (y 0)) = -(x 0 * y 0) * Real.log (x 0 * y 0) ∧
      0 < -(x 0 * y 0) * Real.log (x 0 * y 0) := by
  have hx0 := hx.1 0
  have hy0 := hy.1 0
  have ex : 1 - x 0 = y 0 := by linarith
  have ey : 1 - y 0 = x 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [replicator_log hx hy, replicator_log hy hx, ex, ey]
    ring
  · unfold φ
    rw [ex, ey, Real.log_mul hx0.ne' hy0.ne']
    ring
  · have hx1 : x 0 < 1 := by linarith
    have hy1 : y 0 < 1 := by linarith
    have hlt : x 0 * y 0 < 1 := by nlinarith
    have hl := Real.log_neg (mul_pos hx0 hy0) hlt
    have hp := mul_pos hx0 hy0
    nlinarith

/-- Remark 3.2: "The same computation under the linear model gives `φ_Lin(u) = 5u - 3`, hence
`d/dt(x₁ + y₁) = -x₁y₁ < 0` on the anti-diagonal". -/
theorem antidiagonal_lin {x y : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2))
    (hy : y ∈ openSimplex (Fin 2)) (had : x 0 + y 0 = 1) :
    replicatorField (linFit stagHunt.toMatrix y) x 0 +
        replicatorField (linFit stagHunt.toMatrix x) y 0 = x 0 * y 0 * (φLin (x 0) + φLin (y 0)) ∧
      x 0 * y 0 * (φLin (x 0) + φLin (y 0)) = -(x 0 * y 0) ∧ -(x 0 * y 0) < 0 := by
  have hx0 := hx.1 0
  have hy0 := hy.1 0
  have ex : 1 - x 0 = y 0 := by linarith
  have ey : 1 - y 0 = x 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [replicator_lin hx hy, replicator_lin hy hx, ex, ey]
    ring
  · unfold φLin
    have : 5 * x 0 - 3 + (5 * y 0 - 3) = -1 := by linarith
    rw [this]
    ring
  · have := mul_pos hx0 hy0
    linarith

/-- Remark 3.2, along an interior trajectory of eq. (3) with the log-linear fitness eq. (5): at
a time when `x₁ + y₁ = 1`, `d/dt(x₁ + y₁) = -x₁y₁ ln(x₁y₁) > 0`. -/
theorem deriv_antidiagonal_log {x y : ℝ → Fin 2 → ℝ}
    (hs : IsLogSolution stagHunt.toMatrix stagHunt.toMatrix univ x y) {t : ℝ}
    (had : x t 0 + y t 0 = 1) :
    HasDerivAt (fun s => x s 0 + y s 0) (-(x t 0 * y t 0) * Real.log (x t 0 * y t 0)) t ∧
      0 < -(x t 0 * y t 0) * Real.log (x t 0 * y t 0) := by
  have hs' : IsCoupledSolution (fun _ y => logFit stagHunt.toMatrix y)
      (fun x _ => logFit stagHunt.toMatrix x) univ x y := hs
  obtain ⟨hx, hy⟩ := hs'.interior t (mem_univ t)
  have hA := hasDerivAt_pi.mp (hasDerivWithinAt_univ.mp (hs'.derivA t (mem_univ t))) 0
  have hB := hasDerivAt_pi.mp (hasDerivWithinAt_univ.mp (hs'.derivB t (mem_univ t))) 0
  obtain ⟨e1, e2, e3⟩ := antidiagonal_log hx hy had
  refine ⟨?_, e3⟩
  have h := hA.add hB
  rw [e1, e2] at h
  exact h

/-- Remark 3.2, along an interior trajectory of eq. (3) with the linear fitness eq. (4): at a
time when `x₁ + y₁ = 1`, `d/dt(x₁ + y₁) = -x₁y₁ < 0`. -/
theorem deriv_antidiagonal_lin {x y : ℝ → Fin 2 → ℝ}
    (hs : IsLinSolution stagHunt.toMatrix stagHunt.toMatrix univ x y) {t : ℝ}
    (had : x t 0 + y t 0 = 1) :
    HasDerivAt (fun s => x s 0 + y s 0) (-(x t 0 * y t 0)) t ∧ -(x t 0 * y t 0) < 0 := by
  have hs' : IsCoupledSolution (fun _ y => linFit stagHunt.toMatrix y)
      (fun x _ => linFit stagHunt.toMatrix x) univ x y := hs
  obtain ⟨hx, hy⟩ := hs'.interior t (mem_univ t)
  have hA := hasDerivAt_pi.mp (hasDerivWithinAt_univ.mp (hs'.derivA t (mem_univ t))) 0
  have hB := hasDerivAt_pi.mp (hasDerivWithinAt_univ.mp (hs'.derivB t (mem_univ t))) 0
  obtain ⟨e1, e2, e3⟩ := antidiagonal_lin hx hy had
  refine ⟨?_, e3⟩
  have h := hA.add hB
  rw [e1, e2] at h
  exact h

/-! ## Basins in log-odds coordinates (Remark 3.2) -/

/-- In log-odds coordinates the anti-diagonal `x₁ + y₁ = 1` is the line `v + w = 0`. -/
theorem sigmoid_add_sigmoid_eq_one_iff (v w : ℝ) :
    Real.sigmoid v + Real.sigmoid w = 1 ↔ v + w = 0 := by
  rw [← eq_sub_iff_add_eq, ← Real.sigmoid_neg, Real.sigmoid_inj]
  constructor <;> intro h <;> linarith

/-- The open triangle above the anti-diagonal, `x₁ + y₁ > 1`, is the half-plane `v + w > 0`. -/
theorem one_lt_sigmoid_add_sigmoid_iff (v w : ℝ) :
    1 < Real.sigmoid v + Real.sigmoid w ↔ 0 < v + w := by
  rw [← sub_lt_iff_lt_add, ← Real.sigmoid_neg, Real.sigmoid_lt_iff]
  constructor <;> intro h <;> linarith

section Planar

lemma hasDerivAt_fst {z : ℝ → ℝ × ℝ} {z' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt z z' t) :
    HasDerivAt (fun s => (z s).1) z'.1 t := by
  have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def] using this

lemma hasDerivAt_snd {z : ℝ → ℝ × ℝ} {z' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt z z' t) :
    HasDerivAt (fun s => (z s).2) z'.2 t := by
  have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def] using this

/-- A lower barrier: if `s' ≥ c > 0` whenever `s ≥ L`, and `s(0) ≥ L`, then
`s(t) ≥ s(0) + c t` for `t ≥ 0`. -/
lemma barrier_lower {s s' : ℝ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hs : ∀ t, 0 ≤ t → HasDerivAt s (s' t) t) (hL : L ≤ s 0)
    (hd : ∀ t, 0 ≤ t → L ≤ s t → c ≤ s' t) : ∀ t, 0 ≤ t → s 0 + c * t ≤ s t := by
  have key : ∀ c', 0 ≤ c' → c' < c → ∀ T, 0 ≤ T → s 0 + c' * T ≤ s T := by
    intro c' hc0 hc' T hT
    have hcont : ContinuousOn (fun t => -s t) (Icc 0 T) := fun t ht =>
      (hs t ht.1).continuousAt.neg.continuousWithinAt
    have hder : ∀ x ∈ Ico 0 T, HasDerivWithinAt (fun t => -s t) (-s' x) (Ici x) x :=
      fun x hx => (hs x hx.1).neg.hasDerivWithinAt
    have hBd : ∀ x, HasDerivAt (fun t => -(s 0 + c' * t)) (-c') x := by
      intro x
      have h := (((hasDerivAt_id x).const_mul c').const_add (s 0)).neg
      simp only [id_eq, mul_one] at h
      exact h
    have := image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => -s t)
      (f' := fun t => -s' t) (B := fun t => -(s 0 + c' * t)) (B' := fun _ => -c') hcont hder
      (by simp) (fun x _ => (hBd x).continuousAt.continuousWithinAt)
      (fun x _ => (hBd x).hasDerivWithinAt) (fun x hx hfx => ?_) ⟨hT, le_rfl⟩
    · linarith
    · have hsx : s x = s 0 + c' * x := by linarith
      have hLx : L ≤ s x := by rw [hsx]; nlinarith [hx.1]
      have := hd x hx.1 hLx
      linarith
  intro t ht
  by_contra hlt
  push Not at hlt
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht with h | h
    · subst h
      simp at hlt
    · exact h
  set δ := s 0 + c * t - s t with hδ_def
  have hδ : 0 < δ := by linarith
  set c' := max 0 (c - δ / (2 * t)) with hc'_def
  have hq : 0 < δ / (2 * t) := by positivity
  have hc'c : c' < c := max_lt hc (by linarith)
  have h1 := key c' (le_max_left _ _) hc'c t ht
  have h2 : c - δ / (2 * t) ≤ c' := le_max_right _ _
  have h3 : (c - δ / (2 * t)) * t ≤ c' * t := mul_le_mul_of_nonneg_right h2 ht
  have e : (c - δ / (2 * t)) * t = c * t - δ / 2 := by
    field_simp
  linarith

/-- For a monotone `F`, the difference `w - v` of a solution of `v̇ = F(w)`, `ẇ = F(v)` does
not grow in absolute value. -/
lemma diff_sq_le {F : ℝ → ℝ} (hF : Monotone F) {v w : ℝ → ℝ}
    (hv : ∀ t, 0 ≤ t → HasDerivAt v (F (w t)) t) (hw : ∀ t, 0 ≤ t → HasDerivAt w (F (v t)) t) :
    ∀ t, 0 ≤ t → (w t - v t) ^ 2 ≤ (w 0 - v 0) ^ 2 := by
  have hanti : AntitoneOn (fun t => (w t - v t) * (w t - v t)) (Ici 0) := by
    refine Asymp.antitoneOn_Ici_of_deriv_nonpos
      (f' := fun t => (F (v t) - F (w t)) * (w t - v t) + (w t - v t) * (F (v t) - F (w t)))
      (fun t ht => ((hw t ht).sub (hv t ht)).mul ((hw t ht).sub (hv t ht))) fun t _ => ?_
    rcases le_total (v t) (w t) with h | h
    · have := hF h
      nlinarith
    · have := hF h
      nlinarith
  intro t ht
  have := hanti (self_mem_Ici) (mem_Ici.mpr ht) ht
  simp only at this
  nlinarith [this]

/-- If `v + w ≥ v(0) + w(0) + c t` with `c > 0` and `|w - v|` does not grow, both coordinates
tend to `+∞`. -/
lemma tendsto_of_sum {F : ℝ → ℝ} (hF : Monotone F) {v w : ℝ → ℝ}
    (hv : ∀ t, 0 ≤ t → HasDerivAt v (F (w t)) t) (hw : ∀ t, 0 ≤ t → HasDerivAt w (F (v t)) t)
    {c : ℝ} (hc : 0 < c) (hs : ∀ t, 0 ≤ t → v 0 + w 0 + c * t ≤ v t + w t) :
    Tendsto v atTop atTop ∧ Tendsto w atTop atTop := by
  have hd := diff_sq_le hF hv hw
  set D := |w 0 - v 0|
  have habs : ∀ t, 0 ≤ t → |w t - v t| ≤ D := fun t ht => sq_le_sq.mp (hd t ht)
  have hlin : Tendsto (fun t : ℝ => (v 0 + w 0 - D) / 2 + c / 2 * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (half_pos hc))
  constructor
  · refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun t ht => ?_) hlin
    have h1 := hs t ht
    have h2 := (abs_le.mp (habs t ht)).2
    linarith
  · refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun t ht => ?_) hlin
    have h1 := hs t ht
    have h2 := (abs_le.mp (habs t ht)).1
    linarith

lemma splus_add_le (z : ℝ) {ε : ℝ} (hε : 0 ≤ ε) : splus (z + ε) ≤ splus z + ε := by
  unfold splus
  have h1 : 1 + Real.exp (z + ε) ≤ Real.exp ε * (1 + Real.exp z) := by
    rw [Real.exp_add, mul_add, mul_one, mul_comm]
    linarith [Real.one_le_exp hε]
  calc Real.log (1 + Real.exp (z + ε)) ≤ Real.log (Real.exp ε * (1 + Real.exp z)) :=
        Real.log_le_log (by positivity) h1
    _ = Real.log (1 + Real.exp z) + ε := by
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
        ring

/-- On the band `v + w ≥ -ε` the log-linear sum `v + w` grows at rate at least `2 ln 2 - 5ε`:
`F(u) + F(-u - ε) ≥ 2 ln 2 - 5 ε` for `F = v̇_Log` of the Stag Hunt. -/
lemma vLog_add_vLog_neg_sub (u : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    2 * Real.log 2 - 5 * ε ≤ vLog (-2) 3 u + vLog (-2) 3 (-u - ε) := by
  rw [vLog_eq_splus, vLog_eq_splus, neg_sub, sub_neg_eq_add]
  have h1 := splus_add_le u hε
  have h2 := splus_add_le (-u - ε) hε
  rw [sub_add_cancel] at h2
  have h3 := two_log_two_le_splus_add u
  rw [add_comm ε u]
  linarith

/-! DEVIATION (coordinates): Remark 3.2 argues in the probabilities `(x₁, y₁)`; the theorems
below are stated for solutions `z = (v, w)` of the log-odds system in `ℝ²` on `[0, ∞)`, with
`x₁ = σ(v)`, `y₁ = σ(w)`. The anti-diagonal `x₁ + y₁ = 1` is `v + w = 0` and the region above it
is `v + w > 0` (`sigmoid_add_sigmoid_eq_one_iff`, `one_lt_sigmoid_add_sigmoid_iff`); convergence
to the vertex `(1, 1)` is `x₁, y₁ → 1` (`log_above_antidiagonal_sigmoid`). The basin statements
`basin_volume_gt_half` and `hareBasin_volume_gt_half` are stated in `(x₁, y₁)`. -/

/-- Remark 3.2 (log-linear model), in log-odds coordinates: a solution starting in the band
`v + w ≥ -ε` with `5ε < 2 ln 2` has `v + w ≥ v(0) + w(0) + (2 ln 2 - 5ε) t` and converges to
mutual Stag (`v, w → +∞`, i.e. `x₁, y₁ → 1`). -/
theorem log_band {z : ℝ → ℝ × ℝ} (hz : ∀ t, 0 ≤ t → HasDerivAt z (game.fieldLog (z t)) t)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : 5 * ε < 2 * Real.log 2) (h0 : -ε ≤ (z 0).1 + (z 0).2) :
    (∀ t, 0 ≤ t → (z 0).1 + (z 0).2 + (2 * Real.log 2 - 5 * ε) * t ≤ (z t).1 + (z t).2) ∧
      Tendsto (fun t => (z t).1) atTop atTop ∧ Tendsto (fun t => (z t).2) atTop atTop := by
  have hv : ∀ t, 0 ≤ t → HasDerivAt (fun s => (z s).1) (vLog (-2) 3 (z t).2) t := by
    intro t ht
    have := hasDerivAt_fst (hz t ht)
    rwa [fieldLog_eq] at this
  have hw : ∀ t, 0 ≤ t → HasDerivAt (fun s => (z s).2) (vLog (-2) 3 (z t).1) t := by
    intro t ht
    have := hasDerivAt_snd (hz t ht)
    rwa [fieldLog_eq] at this
  have hsum := barrier_lower (s := fun t => (z t).1 + (z t).2)
    (s' := fun t => vLog (-2) 3 (z t).2 + vLog (-2) 3 (z t).1) (c := 2 * Real.log 2 - 5 * ε)
    (L := -ε) (by linarith)
    (fun t ht => (hv t ht).add (hw t ht)) h0 (fun t _ hL => by
      have hm : vLog (-2) 3 (-(z t).1 - ε) ≤ vLog (-2) 3 (z t).2 :=
        vLog_strictMono'.monotone (by linarith)
      have := vLog_add_vLog_neg_sub (z t).1 hε
      linarith)
  refine ⟨hsum, tendsto_of_sum vLog_strictMono'.monotone hv hw (by linarith) hsum⟩

/-- Remark 3.2: "every trajectory crosses the anti-diagonal upward ... a trajectory that meets
the line is carried above it for good ... the basin of mutual Stag contains the open triangle
above the anti-diagonal". In log-odds coordinates: every solution of the log-linear system of
the Stag Hunt with `v(0) + w(0) ≥ 0` has `v + w ≥ v(0) + w(0) + 2 ln 2 · t`, so `v + w > 0` for
all `t > 0`, and converges to mutual Stag (`v, w → +∞`). -/
theorem log_above_antidiagonal {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (game.fieldLog (z t)) t) (h0 : 0 ≤ (z 0).1 + (z 0).2) :
    (∀ t, 0 ≤ t → (z 0).1 + (z 0).2 + 2 * Real.log 2 * t ≤ (z t).1 + (z t).2) ∧
      (∀ t, 0 < t → 0 < (z t).1 + (z t).2) ∧
      Tendsto (fun t => (z t).1) atTop atTop ∧ Tendsto (fun t => (z t).2) atTop atTop := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨h1, h2, h3⟩ := log_band hz le_rfl (by linarith) (by linarith)
  simp only [mul_zero, sub_zero] at h1
  refine ⟨h1, fun t ht => ?_, h2, h3⟩
  have := h1 t ht.le
  have : 0 < 2 * Real.log 2 * t := by positivity
  linarith

/-- The same in the coordinates of the paper: along such a solution `x₁ = σ(v) → 1` and
`y₁ = σ(w) → 1`. -/
theorem log_above_antidiagonal_sigmoid {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (game.fieldLog (z t)) t) (h0 : 0 ≤ (z 0).1 + (z 0).2) :
    Tendsto (fun t => Real.sigmoid (z t).1) atTop (𝓝 1) ∧
      Tendsto (fun t => Real.sigmoid (z t).2) atTop (𝓝 1) := by
  obtain ⟨-, -, h1, h2⟩ := log_above_antidiagonal hz h0
  exact ⟨Real.tendsto_sigmoid_atTop.comp h1, Real.tendsto_sigmoid_atTop.comp h2⟩

/-- `σ` is `1/4`-Lipschitz: `σ(a + ε) ≤ σ(a) + ε/4` for `ε ≥ 0`. -/
lemma sigmoid_add_le (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.sigmoid (a + ε) ≤ Real.sigmoid a + ε / 4 := by
  have hanti : AntitoneOn (fun t => Real.sigmoid (a + t) - t / 4) (Ici 0) := by
    refine Asymp.antitoneOn_Ici_of_deriv_nonpos
      (f' := fun t => Real.sigmoid (a + t) * (1 - Real.sigmoid (a + t)) - 1 / 4)
      (fun t _ => ?_) fun t _ => by nlinarith [sq_nonneg (Real.sigmoid (a + t) - 1 / 2)]
    have h1 := (Real.hasDerivAt_sigmoid (a + t)).comp t ((hasDerivAt_id t).const_add a)
    have h2 := (hasDerivAt_id t).div_const 4
    simp only [id_eq, mul_one] at h1 h2
    exact h1.sub h2
  have := hanti (self_mem_Ici) (mem_Ici.mpr hε) hε
  simp only [add_zero, zero_div, sub_zero] at this
  linarith

/-- On the band `v + w ≤ ε` the linear sum `v + w` decreases at rate at least `1 - 5ε/4`:
`G(u) + G(ε - u) ≤ -1 + 5ε/4` for `G = v̇_Lin` of the Stag Hunt. -/
lemma vLin_add_vLin_sub (u : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    vLin (-2) 3 u + vLin (-2) 3 (ε - u) ≤ -1 + 5 * ε / 4 := by
  rw [vLin_eq, vLin_eq]
  have h := sigmoid_add_le (-u) hε
  rw [Real.sigmoid_neg, neg_add_eq_sub] at h
  linarith

/-- Remark 3.2 (linear model), in log-odds coordinates: a solution starting in the band
`v + w ≤ ε` with `5ε < 4` has `v + w ≤ v(0) + w(0) - (1 - 5ε/4) t` and converges to mutual Hare
(`v, w → -∞`, i.e. `x₁, y₁ → 0`). -/
theorem lin_band {z : ℝ → ℝ × ℝ} (hz : ∀ t, 0 ≤ t → HasDerivAt z (game.fieldLin (z t)) t)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : 5 * ε < 4) (h0 : (z 0).1 + (z 0).2 ≤ ε) :
    (∀ t, 0 ≤ t → (z t).1 + (z t).2 ≤ (z 0).1 + (z 0).2 - (1 - 5 * ε / 4) * t) ∧
      Tendsto (fun t => (z t).1) atTop atBot ∧ Tendsto (fun t => (z t).2) atTop atBot := by
  -- Pass to `(-v, -w)`, a solution of `ṽ' = G(w̃)`, `w̃' = G(ṽ)` with `G(u) = -v̇_Lin(-u)`.
  set G : ℝ → ℝ := fun u => -vLin (-2) 3 (-u) with hG
  have hGm : Monotone G := fun a b hab => by
    simp only [hG, neg_le_neg_iff]
    exact vLin_strictMono'.monotone (neg_le_neg hab)
  have hv : ∀ t, 0 ≤ t → HasDerivAt (fun s => -(z s).1) (G (-(z t).2)) t := by
    intro t ht
    have h := (hasDerivAt_fst (hz t ht)).neg
    rw [fieldLin_eq] at h
    exact h.congr_deriv (by simp [hG])
  have hw : ∀ t, 0 ≤ t → HasDerivAt (fun s => -(z s).2) (G (-(z t).1)) t := by
    intro t ht
    have h := (hasDerivAt_snd (hz t ht)).neg
    rw [fieldLin_eq] at h
    exact h.congr_deriv (by simp [hG])
  have hc : 0 < 1 - 5 * ε / 4 := by linarith
  have hsum := barrier_lower (s := fun t => -(z t).1 + -(z t).2)
    (s' := fun t => G (-(z t).2) + G (-(z t).1)) (c := 1 - 5 * ε / 4) (L := -ε) hc
    (fun t ht => (hv t ht).add (hw t ht)) (by linarith) (fun t _ hL => by
      have hm : vLin (-2) 3 (z t).2 ≤ vLin (-2) 3 (ε - (z t).1) :=
        vLin_strictMono'.monotone (by linarith)
      have := vLin_add_vLin_sub (z t).1 hε
      simp only [hG, neg_neg]
      linarith)
  obtain ⟨t1, t2⟩ := tendsto_of_sum hGm hv hw hc hsum
  refine ⟨fun t ht => ?_, tendsto_neg_atTop_iff.mp t1, tendsto_neg_atTop_iff.mp t2⟩
  have := hsum t ht
  linarith

/-- Remark 3.2, linear model: "In this case the containment reverses". Every solution of the
linear system of the Stag Hunt with `v(0) + w(0) ≤ 0` has `v + w ≤ v(0) + w(0) - t`, stays
strictly below the anti-diagonal for `t > 0`, and converges to mutual Hare (`v, w → -∞`). -/
theorem lin_below_antidiagonal {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (game.fieldLin (z t)) t) (h0 : (z 0).1 + (z 0).2 ≤ 0) :
    (∀ t, 0 ≤ t → (z t).1 + (z t).2 ≤ (z 0).1 + (z 0).2 - t) ∧
      (∀ t, 0 < t → (z t).1 + (z t).2 < 0) ∧
      Tendsto (fun t => (z t).1) atTop atBot ∧ Tendsto (fun t => (z t).2) atTop atBot := by
  obtain ⟨h1, h2, h3⟩ := lin_band hz le_rfl (by norm_num) h0
  simp only [mul_zero, zero_div, sub_zero, one_mul] at h1
  refine ⟨h1, fun t ht => ?_, h2, h3⟩
  have := h1 t ht.le
  linarith

end Planar

/-! ## The rest points and the saddles (Remark 3.2, Figure 1) -/

/-- The log-linear field of the Stag Hunt has exactly one rest point, `(w†, w†)`. -/
theorem fieldLog_eq_zero_iff_eq (z : ℝ × ℝ) : game.fieldLog z = 0 ↔ z = (wDagger, wDagger) := by
  rw [fieldLog_eq, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, vLog_eq_zero_iff_eq]
  tauto

/-- Remark 3.2: "The saddle lies strictly below that line": `w† + w† < 0`. -/
theorem logSaddle_below : wDagger + wDagger < 0 := by
  linarith [wDagger_neg]

/-- The linear rest point `w* = ln(3/2)`, at which `y₁ = σ(w*) = 3/5`. -/
noncomputable def wStar : ℝ := Real.log (3 / 2)

lemma sigmoid_wStar : Real.sigmoid wStar = 3 / 5 := by
  rw [Real.sigmoid_def, wStar, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

lemma vLin_eq_zero_iff_eq (w : ℝ) : vLin (-2) 3 w = 0 ↔ w = wStar := by
  rw [vLin_eq_zero_iff_three_fifths, ← sigmoid_wStar, Real.sigmoid_inj]

/-- The linear field of the Stag Hunt has exactly one rest point, `(w*, w*)`. -/
theorem fieldLin_eq_zero_iff_eq (z : ℝ × ℝ) : game.fieldLin z = 0 ↔ z = (wStar, wStar) := by
  rw [fieldLin_eq, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, vLin_eq_zero_iff_eq]
  tauto

/-- Remark 3.2: under the linear model the saddle lies strictly above the anti-diagonal. -/
theorem linSaddle_above : 0 < wStar + wStar := by
  have : 0 < wStar := Real.log_pos (by norm_num)
  linarith

/-- Remark 3.2: "the stable manifold of the saddle (the states whose orbits end at the saddle)
never meets its open segment": no log-linear solution starting on or above the anti-diagonal
(indeed in the band `v + w ≥ -1/5`) converges to the saddle `(w†, w†)`. -/
theorem log_not_tendsto_saddle {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (game.fieldLog (z t)) t)
    (h0 : -(1 / 5) ≤ (z 0).1 + (z 0).2) : ¬ Tendsto z atTop (𝓝 (wDagger, wDagger)) := by
  intro hc
  have l2 := Real.log_two_gt_d9
  obtain ⟨-, h1, -⟩ := log_band hz (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num at l2 ⊢; linarith)
    h0
  have hfst : Tendsto (fun t => (z t).1) atTop (𝓝 wDagger) :=
    ((continuous_fst.tendsto _).comp hc)
  exact not_tendsto_atTop_of_tendsto_nhds hfst h1

/-- Remark 3.2: "The separatrix therefore lies below the anti-diagonal": every log-linear
solution converging to the saddle starts strictly below the line, indeed below `v + w = -1/5`. -/
theorem log_stableSet_below {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (game.fieldLog (z t)) t)
    (hc : Tendsto z atTop (𝓝 (wDagger, wDagger))) : (z 0).1 + (z 0).2 < -(1 / 5) := by
  by_contra h
  push Not at h
  exact log_not_tendsto_saddle hz h hc

/-- Remark 3.2, linear model: no linear solution starting on or below the anti-diagonal converges
to the linear saddle `(w*, w*)`; its stable set lies strictly above the line. -/
theorem lin_not_tendsto_saddle {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (game.fieldLin (z t)) t) (h0 : (z 0).1 + (z 0).2 ≤ 0) :
    ¬ Tendsto z atTop (𝓝 (wStar, wStar)) := by
  intro hc
  obtain ⟨-, -, h1, -⟩ := lin_below_antidiagonal hz h0
  have hfst : Tendsto (fun t => (z t).1) atTop (𝓝 wStar) :=
    ((continuous_fst.tendsto _).comp hc)
  exact not_tendsto_atBot_of_tendsto_nhds hfst h1

/-- Figure 1: "the invariant diagonal": a log-linear solution starting on the diagonal `v = w`
stays on it. -/
theorem log_diagonal_invariant {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (game.fieldLog (z t)) t) (h0 : (z 0).1 = (z 0).2) :
    ∀ t, 0 ≤ t → (z t).1 = (z t).2 := by
  have hv : ∀ t, 0 ≤ t → HasDerivAt (fun s => (z s).1) (vLog (-2) 3 (z t).2) t := by
    intro t ht
    have := hasDerivAt_fst (hz t ht)
    rwa [fieldLog_eq] at this
  have hw : ∀ t, 0 ≤ t → HasDerivAt (fun s => (z s).2) (vLog (-2) 3 (z t).1) t := by
    intro t ht
    have := hasDerivAt_snd (hz t ht)
    rwa [fieldLog_eq] at this
  intro t ht
  have := diff_sq_le vLog_strictMono'.monotone hv hw t ht
  simp only [h0, sub_self] at this
  have : ((z t).2 - (z t).1) ^ 2 = 0 := le_antisymm (by simpa using this) (sq_nonneg _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

/-- Figure 1: the diagonal is invariant under the linear flow as well. -/
theorem lin_diagonal_invariant {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (game.fieldLin (z t)) t) (h0 : (z 0).1 = (z 0).2) :
    ∀ t, 0 ≤ t → (z t).1 = (z t).2 := by
  have hv : ∀ t, 0 ≤ t → HasDerivAt (fun s => (z s).1) (vLin (-2) 3 (z t).2) t := by
    intro t ht
    have := hasDerivAt_fst (hz t ht)
    rwa [fieldLin_eq] at this
  have hw : ∀ t, 0 ≤ t → HasDerivAt (fun s => (z s).2) (vLin (-2) 3 (z t).1) t := by
    intro t ht
    have := hasDerivAt_snd (hz t ht)
    rwa [fieldLin_eq] at this
  intro t ht
  have := diff_sq_le vLin_strictMono'.monotone hv hw t ht
  simp only [h0, sub_self] at this
  have : ((z t).2 - (z t).1) ^ 2 = 0 := le_antisymm (by simpa using this) (sq_nonneg _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

/-- `log_above_antidiagonal` for the phase flow of the log-linear field (whose existence is
proved in `Flow.lean`). -/
theorem phaseFlow_log_above_antidiagonal {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow game.fieldLog φ) {z₀ : ℝ × ℝ} (h0 : 0 ≤ z₀.1 + z₀.2) :
    (∀ t, 0 < t → 0 < (φ z₀ t).1 + (φ z₀ t).2) ∧
      Tendsto (fun t => (φ z₀ t).1) atTop atTop ∧ Tendsto (fun t => (φ z₀ t).2) atTop atTop := by
  have hz : ∀ t, 0 ≤ t → HasDerivAt (φ z₀) (game.fieldLog (φ z₀ t)) t :=
    fun t _ => (hφ z₀).2 t
  have h0' : 0 ≤ (φ z₀ 0).1 + (φ z₀ 0).2 := by rw [(hφ z₀).1]; exact h0
  obtain ⟨-, h1, h2, h3⟩ := log_above_antidiagonal hz h0'
  exact ⟨h1, h2, h3⟩

/-- `lin_below_antidiagonal` for the phase flow of the linear field (whose existence is proved
in `Flow.lean`). -/
theorem phaseFlow_lin_below_antidiagonal {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow game.fieldLin φ) {z₀ : ℝ × ℝ} (h0 : z₀.1 + z₀.2 ≤ 0) :
    (∀ t, 0 < t → (φ z₀ t).1 + (φ z₀ t).2 < 0) ∧
      Tendsto (fun t => (φ z₀ t).1) atTop atBot ∧ Tendsto (fun t => (φ z₀ t).2) atTop atBot := by
  have hz : ∀ t, 0 ≤ t → HasDerivAt (φ z₀) (game.fieldLin (φ z₀ t)) t :=
    fun t _ => (hφ z₀).2 t
  have h0' : (φ z₀ 0).1 + (φ z₀ 0).2 ≤ 0 := by rw [(hφ z₀).1]; exact h0
  obtain ⟨-, h1, h2, h3⟩ := lin_below_antidiagonal hz h0'
  exact ⟨h1, h2, h3⟩

/-! ## "More than half of the square" (Remark 3.2) -/

/-- The log-odds `ln(x/(1 - x))` of a probability `x ∈ (0, 1)`, the inverse of `σ`. -/
noncomputable def logit (x : ℝ) : ℝ := Real.log (x / (1 - x))

lemma sigmoid_logit {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : Real.sigmoid (logit x) = x := by
  have h0 := hx.1
  have h1 : 0 < 1 - x := by linarith [hx.2]
  rw [Real.sigmoid_def, logit, Real.exp_neg, Real.exp_log (div_pos h0 h1), inv_div]
  field_simp
  ring

/-- `x₁ + y₁ ≥ 1` iff `v + w ≥ 0` in log-odds coordinates. -/
lemma one_le_sigmoid_add_sigmoid_iff (v w : ℝ) :
    1 ≤ Real.sigmoid v + Real.sigmoid w ↔ 0 ≤ v + w := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, one_lt_sigmoid_add_sigmoid_iff, eq_comm,
    sigmoid_add_sigmoid_eq_one_iff, eq_comm]

/-- The basin of mutual Stag of the log-linear flow `φ`, in the coordinates `(x₁, y₁)` of the
paper: the initial conditions in the open unit square whose orbit converges to the vertex
`(1, 1)`. -/
def stagBasin (φ : ℝ × ℝ → ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧
    Tendsto (fun t => Real.sigmoid (φ (logit p.1, logit p.2) t).1) atTop (𝓝 1) ∧
    Tendsto (fun t => Real.sigmoid (φ (logit p.1, logit p.2) t).2) atTop (𝓝 1)}

/-- The band `ln(x₁/x₂) + ln(y₁/y₂) ≥ -1/5` of the open square lies in the basin of mutual
Stag. -/
theorem band_subset_stagBasin {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow game.fieldLog φ) :
    {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ -(1 / 5) ≤ logit p.1 + logit p.2} ⊆
      stagBasin φ := by
  rintro p ⟨hp1, hp2, hb⟩
  refine ⟨hp1, hp2, ?_⟩
  set z₀ : ℝ × ℝ := (logit p.1, logit p.2)
  have hz : ∀ t, 0 ≤ t → HasDerivAt (φ z₀) (game.fieldLog (φ z₀ t)) t :=
    fun t _ => (hφ z₀).2 t
  have h0 : -(1 / 5) ≤ (φ z₀ 0).1 + (φ z₀ 0).2 := by rw [(hφ z₀).1]; exact hb
  have l2 := Real.log_two_gt_d9
  obtain ⟨-, h1, h2⟩ := log_band hz (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num at l2 ⊢; linarith) h0
  exact ⟨Real.tendsto_sigmoid_atTop.comp h1, Real.tendsto_sigmoid_atTop.comp h2⟩

/-- Remark 3.2: "the basin of mutual Stag contains the open triangle above the anti-diagonal"
(together with the open segment of the anti-diagonal itself). -/
theorem triangle_subset_stagBasin {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow game.fieldLog φ) :
    {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ 1 ≤ p.1 + p.2} ⊆ stagBasin φ := by
  rintro p ⟨hp1, hp2, hs⟩
  refine band_subset_stagBasin hφ ⟨hp1, hp2, ?_⟩
  rw [← sigmoid_logit hp1, ← sigmoid_logit hp2, one_le_sigmoid_add_sigmoid_iff] at hs
  linarith

/-- The open triangle `{0 < x₁ < 1, 1 - x₁ < y₁ < 1}` has area `1/2`. -/
lemma volume_triangle :
    volume (regionBetween (fun x : ℝ => 1 - x) (fun _ => 1) (Ioo 0 1)) =
      ENNReal.ofReal (1 / 2) := by
  rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo (fun x hx => by linarith [hx.1])]
  congr 1
  have : ∀ y : ℝ, ((fun _ : ℝ => (1 : ℝ)) - fun x : ℝ => 1 - x) y = y := fun y => by simp
  simp only [this]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- A box strictly below the anti-diagonal, inside the band `v + w ≥ -1/5`. -/
def box : Set (ℝ × ℝ) := Ioo (1 / 2 : ℝ) (13 / 25) ×ˢ Ioo (23 / 50 : ℝ) (12 / 25)

lemma box_subset_band : box ⊆
    {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ -(1 / 5) ≤ logit p.1 + logit p.2} := by
  rintro p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have hx : 0 ≤ logit p.1 := by
    unfold logit
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hy : -(1 / 5) ≤ logit p.2 := by
    unfold logit
    have hq : 0 < p.2 / (1 - p.2) := div_pos (by linarith) (by linarith)
    have h := Real.one_sub_inv_le_log_of_pos hq
    rw [inv_div] at h
    have : (1 - p.2) / p.2 ≤ 6 / 5 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  linarith

/-- Remark 3.2: "the basin of mutual Stag contains the open triangle above the anti-diagonal
together with a band below it, i.e. more than half of the square": the basin of mutual Stag of
the log-linear flow has Lebesgue measure greater than `1/2`. -/
theorem basin_volume_gt_half {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow game.fieldLog φ) :
    (1 / 2 : ENNReal) < volume (stagBasin φ) := by
  set T := regionBetween (fun x : ℝ => 1 - x) (fun _ => 1) (Ioo 0 1)
  have hT : T ⊆ stagBasin φ := by
    rintro p ⟨hp1, hp2⟩
    exact triangle_subset_stagBasin hφ
      ⟨hp1, ⟨by linarith [hp1.2, hp2.1], hp2.2⟩, by linarith [hp2.1]⟩
  have hB : box ⊆ stagBasin φ := box_subset_band.trans (band_subset_stagBasin hφ)
  have hdisj : Disjoint T box := by
    rw [Set.disjoint_left]
    rintro p ⟨-, hp2⟩ ⟨⟨-, hx2⟩, ⟨-, hy2⟩⟩
    linarith [hp2.1]
  have hbox : 0 < volume box :=
    (isOpen_Ioo.prod isOpen_Ioo).measure_pos volume ⟨((51 / 100 : ℝ), (47 / 100 : ℝ)),
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have half : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  calc (1 / 2 : ENNReal) = volume T := by rw [half, volume_triangle]
    _ < volume T + volume box := ENNReal.lt_add_right (by rw [volume_triangle]; simp) hbox.ne'
    _ = volume (T ∪ box) := (measure_union hdisj (measurableSet_Ioo.prod measurableSet_Ioo)).symm
    _ ≤ volume (stagBasin φ) := measure_mono (union_subset hT hB)

/-- The basin of mutual Hare of the linear flow `φ`, in the coordinates `(x₁, y₁)` of the paper:
the initial conditions in the open unit square whose orbit converges to the vertex `(0, 0)`. -/
def hareBasin (φ : ℝ × ℝ → ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧
    Tendsto (fun t => Real.sigmoid (φ (logit p.1, logit p.2) t).1) atTop (𝓝 0) ∧
    Tendsto (fun t => Real.sigmoid (φ (logit p.1, logit p.2) t).2) atTop (𝓝 0)}

/-- The band `ln(x₁/x₂) + ln(y₁/y₂) ≤ 1/5` of the open square lies in the basin of mutual Hare
of the linear flow. -/
theorem band_subset_hareBasin {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow game.fieldLin φ) :
    {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ logit p.1 + logit p.2 ≤ 1 / 5} ⊆
      hareBasin φ := by
  rintro p ⟨hp1, hp2, hb⟩
  refine ⟨hp1, hp2, ?_⟩
  set z₀ : ℝ × ℝ := (logit p.1, logit p.2)
  have hz : ∀ t, 0 ≤ t → HasDerivAt (φ z₀) (game.fieldLin (φ z₀ t)) t :=
    fun t _ => (hφ z₀).2 t
  have h0 : (φ z₀ 0).1 + (φ z₀ 0).2 ≤ 1 / 5 := by rw [(hφ z₀).1]; exact hb
  obtain ⟨-, h1, h2⟩ := lin_band hz (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num) h0
  exact ⟨Real.tendsto_sigmoid_atBot.comp h1, Real.tendsto_sigmoid_atBot.comp h2⟩

/-- Remark 3.2, linear model: the basin of mutual Hare contains the closed triangle on and below
the anti-diagonal. -/
theorem lowerTriangle_subset_hareBasin {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow game.fieldLin φ) :
    {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ p.1 + p.2 ≤ 1} ⊆ hareBasin φ := by
  rintro p ⟨hp1, hp2, hs⟩
  refine band_subset_hareBasin hφ ⟨hp1, hp2, ?_⟩
  have : ¬ (0 < logit p.1 + logit p.2) := by
    rw [← one_lt_sigmoid_add_sigmoid_iff, sigmoid_logit hp1, sigmoid_logit hp2]
    linarith
  linarith

/-- The open triangle `{0 < x₁ < 1, 0 < y₁ < 1 - x₁}` has area `1/2`. -/
lemma volume_lowerTriangle :
    volume (regionBetween (fun _ : ℝ => (0 : ℝ)) (fun x => 1 - x) (Ioo 0 1)) =
      ENNReal.ofReal (1 / 2) := by
  rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo (fun x hx => by linarith [hx.2])]
  congr 1
  have : ∀ y : ℝ, ((fun x : ℝ => 1 - x) - fun _ : ℝ => (0 : ℝ)) y = 1 - y := fun y => by simp
  simp only [this]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id]
  norm_num

/-- A box strictly above the anti-diagonal, inside the band `v + w ≤ 1/5`. -/
def boxAbove : Set (ℝ × ℝ) := Ioo (12 / 25 : ℝ) (1 / 2) ×ˢ Ioo (13 / 25 : ℝ) (27 / 50)

lemma boxAbove_subset_band : boxAbove ⊆
    {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ logit p.1 + logit p.2 ≤ 1 / 5} := by
  rintro p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have hx : logit p.1 ≤ 0 := by
    unfold logit
    apply Real.log_nonpos (div_nonneg (by linarith) (by linarith))
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hy : logit p.2 ≤ 1 / 5 := by
    unfold logit
    have hq : 0 < p.2 / (1 - p.2) := div_pos (by linarith) (by linarith)
    have h := Real.log_le_sub_one_of_pos hq
    have : p.2 / (1 - p.2) ≤ 6 / 5 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  linarith

/-- Remark 3.2, linear model: "In this case the containment reverses, and the risk-dominant
equilibrium attracts the majority": the basin of mutual Hare of the linear flow has Lebesgue
measure greater than `1/2`. -/
theorem hareBasin_volume_gt_half {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow game.fieldLin φ) :
    (1 / 2 : ENNReal) < volume (hareBasin φ) := by
  set T := regionBetween (fun _ : ℝ => (0 : ℝ)) (fun x => 1 - x) (Ioo 0 1)
  have hT : T ⊆ hareBasin φ := by
    rintro p ⟨hp1, hp2⟩
    exact lowerTriangle_subset_hareBasin hφ
      ⟨hp1, ⟨hp2.1, by linarith [hp1.1, hp2.2]⟩, by linarith [hp2.2]⟩
  have hB : boxAbove ⊆ hareBasin φ := boxAbove_subset_band.trans (band_subset_hareBasin hφ)
  have hdisj : Disjoint T boxAbove := by
    rw [Set.disjoint_left]
    rintro p ⟨-, hp2⟩ ⟨⟨hx1, -⟩, ⟨hy1, -⟩⟩
    linarith [hp2.2]
  have hbox : 0 < volume boxAbove :=
    (isOpen_Ioo.prod isOpen_Ioo).measure_pos volume ⟨((49 / 100 : ℝ), (53 / 100 : ℝ)),
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have half : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  calc (1 / 2 : ENNReal) = volume T := by rw [half, volume_lowerTriangle]
    _ < volume T + volume boxAbove :=
        ENNReal.lt_add_right (by rw [volume_lowerTriangle]; simp) hbox.ne'
    _ = volume (T ∪ boxAbove) :=
        (measure_union hdisj (measurableSet_Ioo.prod measurableSet_Ioo)).symm
    _ ≤ volume (hareBasin φ) := measure_mono (union_subset hT hB)

/-! ## The Folk Theorem fails for the log-linear model (Remark 3.2) -/

/-- At the log-linear rest point `y = (y†, 1 - y†)` the two pure strategies of the Stag Hunt
earn `(Ay)₁ = 5 y†` and `(Ay)₂ = 3`, and `5 y† < 3`: the agent is not indifferent. -/
theorem logRestPoint_payoffs :
    stagHunt.toMatrix.mulVec (profile wDagger) 0 = 5 * yDagger ∧
      stagHunt.toMatrix.mulVec (profile wDagger) 1 = 3 ∧ 5 * yDagger < 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, profile, stagHunt, Payoffs.toMatrix,
      yDagger]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, profile, stagHunt, Payoffs.toMatrix]
    ring
  · have := yDagger_lt_half_lt_three_fifths.1
    linarith

/-- Remark 3.2: "the Folk Theorem recalled at the opening of this section fails for the
log-linear model: its interior rest points are generically not Nash equilibria of the
underlying game". For the Stag Hunt, the log-linear interior rest point `(y†, y†)` is not a Nash
equilibrium. -/
theorem logRestPoint_not_nash :
    ¬ IsNashEquilibrium stagHunt.toMatrix stagHunt.toMatrix (profile wDagger)
      (profile wDagger) := by
  have hz : game.fieldLog (wDagger, wDagger) = 0 := (fieldLog_eq_zero_iff_eq _).mpr rfl
  have hA : game.A.Δ₀ * game.A.Δ₁ < 0 := by
    show stagHunt.Δ₀ * stagHunt.Δ₁ < 0
    rw [Δ₀_eq, Δ₁_eq]; norm_num
  intro hN
  have := (logRestPoint_isNash_iff game hA hA hz).mp hN
  exact η_eq.2 this.1

/-- The mixed Nash equilibrium of the Stag Hunt is `(3/5, 3/5)`, the linear rest point
`(w*, w*)`. -/
theorem linRestPoint_nash :
    IsNashEquilibrium stagHunt.toMatrix stagHunt.toMatrix (profile wStar) (profile wStar) :=
  (isNash_profile_iff game wStar wStar).mpr ((fieldLin_eq_zero_iff_eq _).mpr rfl)

/-- The first clause of the Folk Theorem ("every Nash equilibrium is a rest point") fails for the
log-linear model: the mixed Nash equilibrium `(3/5, 3/5)` is not a log-linear rest point. -/
theorem nash_not_logRestPoint : game.fieldLog (wStar, wStar) ≠ 0 := by
  rw [Ne, fieldLog_eq_zero_iff_eq, Prod.ext_iff]
  rintro ⟨h, -⟩
  have h' : wStar = wDagger := h
  have h1 : Real.sigmoid wStar = yDagger := by rw [h']; rfl
  rw [sigmoid_wStar] at h1
  have := yDagger_lt_half_lt_three_fifths.1
  linarith

end StagHunt

end DominanceInversion

import DominanceInversion.Characterisation

/-!
# Equilibrium displacement on `ℰ` (Remark 3.2, first part)

Remark 3.2: "While topological equivalence preserves the orbit structure, it does not preserve
the location of rest points." For an agent with `Δ₀Δ₁ < 0` the linear and the log-linear
interior nullclines sit at

* `y₁^Lin = Δ₁/(Δ₁ - Δ₀)` (`vLin_eq_zero_iff`), and
* `y₁^{-Δ₀} y₂^{-Δ₁} = 1` (`vLog_eq_zero_iff_rpow`, `uLog_eq_zero_iff_rpow`), "in the equivalent
  form `y₁^{-Δ₀} = y₂^{Δ₁}`" (`vLog_eq_zero_iff_rpow_eq`).

With `r = Δ₁/(-Δ₀) > 0` (`ratio_pos`) the linear nullcline is `r/(1 + r)` (`linNullcline_eq`);
substituted into the log-linear equation it gives `r = (1 + r)^{1 - r}`
(`uLog_linNullcline_eq_zero_iff`, through `uLog_linNullcline` and `rpow_condition_iff`). The
function `g(r) = ln r - (1 - r) ln(1 + r)` (`g`) has derivative
`g'(r) = 1/r + ln(1 + r) - (1 - r)/(1 + r)` (`hasDerivAt_g`), positive for every `r > 0`
(`deriv_g_pos`), so `g` is strictly increasing (`g_strictMonoOn`) and its only zero is `r = 1`
(`g_eq_zero_iff`). Hence the two nullclines coincide iff `Δ₀ = -Δ₁`
(`nullclines_coincide_iff`, `zeroSets_eq_iff`), the shared rest point is then the barycentre
(`barycentre`), and `Δ₀ = -Δ₁` is the zero locus of the intrinsic bias `η`
(`eta_eq_zero_iff`, `nullclines_coincide_iff_eta`).

The Folk Theorem (Section 3, opening; Remark 3.2, "Two consequences follow"): Nash equilibria of
a bimatrix game (`IsBestResponse`, `IsNashEquilibrium`); the interior Nash equilibria of a
`2 × 2` game are exactly the interior rest points of the linear model (`isNash_profile_iff`);
on the stratum where both agents have `Δ₀Δ₁ < 0`, the log-linear interior rest point is a Nash
equilibrium iff `η_A = η_B = 0` (`logRestPoint_isNash_iff`), and the interior Nash equilibrium
is a log-linear rest point iff `η_A = η_B = 0` (`nash_isLogRestPoint_iff`).

All declarations are in the namespace `DominanceInversion.Displacement`.
-/

open Set Filter Topology

namespace DominanceInversion

namespace Displacement

open Characterisation

variable {Δ₀ Δ₁ : ℝ}

lemma ne_of_mul_neg (h : Δ₀ * Δ₁ < 0) : Δ₀ ≠ Δ₁ := by
  rintro rfl
  nlinarith [mul_self_nonneg Δ₀]

lemma ne_zero_of_mul_neg (h : Δ₀ * Δ₁ < 0) : Δ₀ ≠ 0 ∧ Δ₁ ≠ 0 := by
  constructor <;> rintro rfl <;> simp at h

/-! ## The two nullclines (Remark 3.2) -/

/-- Remark 3.2: "On `ℰ`, for an agent with `Δ₀ⁱΔ₁ⁱ < 0` ..., the interior nullcline sits at
`y₁^Lin = Δ₁ⁱ/(Δ₁ⁱ - Δ₀ⁱ)` (linear)". -/
theorem vLin_eq_zero_iff (h : Δ₀ * Δ₁ < 0) (w : ℝ) :
    vLin Δ₀ Δ₁ w = 0 ↔ Real.sigmoid w = Δ₁ / (Δ₁ - Δ₀) :=
  vLin_eq_zero_iff_sigmoid_eq (ne_of_mul_neg h) w

/-- Remark 3.2, the log-linear nullcline `y₁^{-Δ₀} y₂^{-Δ₁} = 1`, in the opponent's probability
`y₁ ∈ (0, 1)` (powers are real powers; both bases are positive). It holds for every `Δ₀, Δ₁`. -/
theorem uLog_eq_zero_iff_rpow (Δ₀ Δ₁ : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    uLog Δ₀ Δ₁ y = 0 ↔ y ^ (-Δ₀) * (1 - y) ^ (-Δ₁) = 1 := by
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hp : 0 < y ^ (-Δ₀) * (1 - y) ^ (-Δ₁) :=
    mul_pos (Real.rpow_pos_of_pos hy0 _) (Real.rpow_pos_of_pos hy1 _)
  have hlog : Real.log (y ^ (-Δ₀) * (1 - y) ^ (-Δ₁)) = uLog Δ₀ Δ₁ y := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hy0 _).ne' (Real.rpow_pos_of_pos hy1 _).ne',
      Real.log_rpow hy0, Real.log_rpow hy1]
    unfold uLog
    ring
  rw [← hlog]
  constructor
  · exact Real.eq_one_of_pos_of_log_eq_zero hp
  · intro h
    rw [h, Real.log_one]

/-- Remark 3.2: "the interior nullcline sits at ... `y₁^{-Δ₀ⁱ} y₂^{-Δ₁ⁱ} = 1` (log-linear)",
with `y₁ = σ(w)`, `y₂ = 1 - σ(w)`. It holds for every `Δ₀, Δ₁`. -/
theorem vLog_eq_zero_iff_rpow (Δ₀ Δ₁ w : ℝ) :
    vLog Δ₀ Δ₁ w = 0 ↔
      Real.sigmoid w ^ (-Δ₀) * (1 - Real.sigmoid w) ^ (-Δ₁) = 1 := by
  rw [vLog_eq_uLog]
  exact uLog_eq_zero_iff_rpow Δ₀ Δ₁ ⟨Real.sigmoid_pos w, Real.sigmoid_lt_one w⟩

/-- Remark 3.2: the log-linear nullcline "in the equivalent form `y₁^{-Δ₀ⁱ} = y₂^{Δ₁ⁱ}`". -/
theorem vLog_eq_zero_iff_rpow_eq (Δ₀ Δ₁ w : ℝ) :
    vLog Δ₀ Δ₁ w = 0 ↔ Real.sigmoid w ^ (-Δ₀) = (1 - Real.sigmoid w) ^ Δ₁ := by
  have hy1 : 0 < 1 - Real.sigmoid w := by linarith [Real.sigmoid_lt_one w]
  rw [vLog_eq_zero_iff_rpow, Real.rpow_neg hy1.le,
    mul_inv_eq_one₀ (Real.rpow_pos_of_pos hy1 _).ne']

/-! ## The scalar condition `r = (1 + r)^{1 - r}` and the function `g` (Remark 3.2) -/

/-- Remark 3.2: "Write `rᵢ = Δ₁ⁱ/(-Δ₀ⁱ)`, which is strictly positive on this stratum." -/
theorem ratio_pos (h : Δ₀ * Δ₁ < 0) : 0 < Δ₁ / -Δ₀ := by
  rcases mul_neg_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact div_pos_of_neg_of_neg h1 (by linarith)
  · exact div_pos h1 (by linarith)

/-- Remark 3.2: "The linear nullcline is then `y₁^Lin = rᵢ/(1 + rᵢ)`". -/
theorem linNullcline_eq (h : Δ₀ * Δ₁ < 0) :
    Δ₁ / (Δ₁ - Δ₀) = (Δ₁ / -Δ₀) / (1 + Δ₁ / -Δ₀) := by
  have h0 : -Δ₀ ≠ 0 := neg_ne_zero.mpr (ne_zero_of_mul_neg h).1
  have hd : Δ₁ - Δ₀ ≠ 0 := sub_ne_zero.mpr (ne_of_mul_neg h).symm
  rw [one_add_div h0, div_div_div_cancel_right₀ h0]
  congr 1
  ring

/-- Remark 3.2: `g(r) = ln r - (1 - r) ln(1 + r)`. -/
noncomputable def g (r : ℝ) : ℝ := Real.log r - (1 - r) * Real.log (1 + r)

/-- Substituting the linear nullcline into the log-linear nullcline equation:
`v̇_Log(y₁^Lin) = -Δ₀ · g(r)` with `r = Δ₁/(-Δ₀)`. -/
theorem uLog_linNullcline (h : Δ₀ * Δ₁ < 0) :
    uLog Δ₀ Δ₁ (Δ₁ / (Δ₁ - Δ₀)) = -Δ₀ * g (Δ₁ / -Δ₀) := by
  have hr := ratio_pos h
  have h0 : -Δ₀ ≠ 0 := neg_ne_zero.mpr (ne_zero_of_mul_neg h).1
  set r := Δ₁ / -Δ₀ with hr_def
  have hΔ₁ : Δ₁ = r * -Δ₀ := by rw [hr_def, div_mul_cancel₀ _ h0]
  have hy1 : Δ₁ / (Δ₁ - Δ₀) = r / (1 + r) := linNullcline_eq h
  have hr1 : 0 < 1 + r := by linarith
  have hy2 : 1 - r / (1 + r) = 1 / (1 + r) := by field_simp; ring
  rw [hy1]
  unfold uLog g
  rw [hy2, Real.log_div hr.ne' hr1.ne', Real.log_div one_ne_zero hr1.ne', Real.log_one, hΔ₁]
  ring

/-- Remark 3.2: the scalar condition `r = (1 + r)^{1 - r}` is `g(r) = 0` ("after taking
logarithms"). -/
theorem rpow_condition_iff {r : ℝ} (hr : 0 < r) : r = (1 + r) ^ (1 - r) ↔ g r = 0 := by
  have hr1 : 0 < 1 + r := by linarith
  have hq : 0 < (1 + r) ^ (1 - r) := Real.rpow_pos_of_pos hr1 _
  unfold g
  rw [sub_eq_zero]
  constructor
  · intro h
    conv_lhs => rw [h]
    rw [Real.log_rpow hr1]
  · intro h
    rw [← Real.log_rpow hr1] at h
    exact Real.log_injOn_pos (mem_Ioi.mpr hr) (mem_Ioi.mpr hq) h

/-- Remark 3.2: "substituting it into the log-linear nullcline equation ... reduces after taking
logarithms to the scalar condition `rᵢ = (1 + rᵢ)^{1 - rᵢ}`". -/
theorem uLog_linNullcline_eq_zero_iff (h : Δ₀ * Δ₁ < 0) :
    uLog Δ₀ Δ₁ (Δ₁ / (Δ₁ - Δ₀)) = 0 ↔ Δ₁ / -Δ₀ = (1 + Δ₁ / -Δ₀) ^ (1 - Δ₁ / -Δ₀) := by
  rw [uLog_linNullcline h, rpow_condition_iff (ratio_pos h),
    mul_eq_zero, or_iff_right (neg_ne_zero.mpr (ne_zero_of_mul_neg h).1)]

/-- Remark 3.2: "The function `g(r) = ln r - (1 - r) ln(1 + r)` has derivative
`g'(r) = 1/r + ln(1 + r) - (1 - r)/(1 + r)`". -/
theorem hasDerivAt_g {r : ℝ} (hr : 0 < r) :
    HasDerivAt g (1 / r + Real.log (1 + r) - (1 - r) / (1 + r)) r := by
  have hr1 : (1 + r) ≠ 0 := by linarith
  have h1 : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr.ne'
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub 1
  have h3 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + r)) r := by
    have := ((hasDerivAt_id r).const_add 1).log hr1
    simpa using this
  have h := h1.sub (h2.mul h3)
  convert h using 1
  · funext x
    rfl
  · ring

/-- Remark 3.2: "`g'(r) = 1/r + ln(1 + r) - (1 - r)/(1 + r) > 0` for every `r > 0`". -/
theorem deriv_g_pos {r : ℝ} (hr : 0 < r) :
    0 < 1 / r + Real.log (1 + r) - (1 - r) / (1 + r) := by
  have hr1 : 0 < 1 + r := by linarith
  have e : 1 / r - (1 - r) / (1 + r) = (1 + r ^ 2) / (r * (1 + r)) := by
    field_simp
    ring
  have hpos : 0 < (1 + r ^ 2) / (r * (1 + r)) := by positivity
  have hlog : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  linarith

/-- Remark 3.2: "so `g` is strictly increasing" on `r > 0`. -/
theorem g_strictMonoOn : StrictMonoOn g (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun r hr => (hasDerivAt_g hr).continuousAt.continuousWithinAt) fun r hr => ?_
  rw [interior_Ioi] at hr
  rw [(hasDerivAt_g hr).deriv]
  exact deriv_g_pos hr

theorem g_one : g 1 = 0 := by
  simp [g]

/-- Remark 3.2: "its only zero is `rᵢ = 1`". -/
theorem g_eq_zero_iff {r : ℝ} (hr : 0 < r) : g r = 0 ↔ r = 1 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := g_strictMonoOn (mem_Ioi.mpr hr) (mem_Ioi.mpr one_pos) hlt
      rw [g_one, h] at this
      exact lt_irrefl _ this
    · have := g_strictMonoOn (mem_Ioi.mpr one_pos) (mem_Ioi.mpr hr) hgt
      rw [g_one, h] at this
      exact lt_irrefl _ this
  · rintro rfl
    exact g_one

/-! ## Coincidence of the nullclines (Remark 3.2) -/

/-- Both velocities vanish at `w = 0` when `Δ₀ = -Δ₁`. -/
lemma vLin_vLog_zero_of_eq_neg (h : Δ₀ = -Δ₁) : vLin Δ₀ Δ₁ 0 = 0 ∧ vLog Δ₀ Δ₁ 0 = 0 := by
  subst h
  refine ⟨?_, ?_⟩
  · unfold vLin
    rw [Real.sigmoid_zero]
    ring
  · rw [vLog_eq_splus, neg_zero]
    ring

/-- Remark 3.2: "The two models therefore place agent `i`'s interior nullcline at the same
location if and only if `Δ₀ⁱ = -Δ₁ⁱ`". -/
theorem nullclines_coincide_iff (h : Δ₀ * Δ₁ < 0) :
    (∃ w, vLin Δ₀ Δ₁ w = 0 ∧ vLog Δ₀ Δ₁ w = 0) ↔ Δ₀ = -Δ₁ := by
  constructor
  · rintro ⟨w, hlin, hlog⟩
    rw [vLin_eq_zero_iff h] at hlin
    rw [vLog_eq_uLog, hlin, uLog_linNullcline_eq_zero_iff h, rpow_condition_iff (ratio_pos h),
      g_eq_zero_iff (ratio_pos h)] at hlog
    have h0 : -Δ₀ ≠ 0 := neg_ne_zero.mpr (ne_zero_of_mul_neg h).1
    rw [div_eq_one_iff_eq h0] at hlog
    linarith
  · intro he
    exact ⟨0, vLin_vLog_zero_of_eq_neg he⟩

/-- Remark 3.2: "in which case the shared rest point is the barycentre `y₁* = 1/2`": for
`Δ₀ = -Δ₁ ≠ 0` both velocities vanish exactly at `w = 0`, i.e. at `y₁ = σ(0) = 1/2`. -/
theorem barycentre (h0 : Δ₀ ≠ 0) (he : Δ₀ = -Δ₁) :
    (∀ w, vLin Δ₀ Δ₁ w = 0 ↔ w = 0) ∧ (∀ w, vLog Δ₀ Δ₁ w = 0 ↔ w = 0) ∧
      Real.sigmoid 0 = 1 / 2 := by
  have h : Δ₀ * Δ₁ < 0 := by
    have : Δ₁ = -Δ₀ := by linarith
    rw [this]
    nlinarith [mul_self_pos.mpr h0]
  obtain ⟨hl, hg⟩ := vLin_vLog_zero_of_eq_neg he
  obtain ⟨w₁, -, u₁⟩ := existsUnique_vLin_eq_zero h
  obtain ⟨w₂, -, u₂⟩ := existsUnique_vLog_eq_zero h
  refine ⟨fun w => ⟨fun hw => (u₁ w hw).trans (u₁ 0 hl).symm, ?_⟩,
    fun w => ⟨fun hw => (u₂ w hw).trans (u₂ 0 hg).symm, ?_⟩, ?_⟩
  · rintro rfl; exact hl
  · rintro rfl; exact hg
  · rw [Real.sigmoid_zero]; norm_num

/-- Remark 3.2, as an equality of the two zero sets (each is a single point on this stratum). -/
theorem zeroSets_eq_iff (h : Δ₀ * Δ₁ < 0) :
    {w | vLin Δ₀ Δ₁ w = 0} = {w | vLog Δ₀ Δ₁ w = 0} ↔ Δ₀ = -Δ₁ := by
  rw [← nullclines_coincide_iff h]
  constructor
  · intro hs
    obtain ⟨w, hw, -⟩ := existsUnique_vLin_eq_zero h
    have : w ∈ {w | vLog Δ₀ Δ₁ w = 0} := hs ▸ hw
    exact ⟨w, hw, this⟩
  · rintro ⟨w, hlin, hlog⟩
    obtain ⟨w₁, -, u₁⟩ := existsUnique_vLin_eq_zero h
    obtain ⟨w₂, -, u₂⟩ := existsUnique_vLog_eq_zero h
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro hx
      rw [(u₁ x hx).trans (u₁ w hlin).symm]
      exact hlog
    · intro hx
      rw [(u₂ x hx).trans (u₂ w hlog).symm]
      exact hlin

/-- Remark 3.2: the coincidence set "is the zero locus of the intrinsic bias
`ηᵢ = -¼(Δ₀ⁱ + Δ₁ⁱ)`". -/
theorem eta_eq_zero_iff (a : Payoffs) : a.η = 0 ↔ a.Δ₀ = -a.Δ₁ := by
  unfold Payoffs.η
  constructor <;> intro h <;> linarith

/-- Remark 3.2: on `Δ₀Δ₁ < 0` the two nullclines of an agent coincide iff its intrinsic bias
vanishes. -/
theorem nullclines_coincide_iff_eta (a : Payoffs) (h : a.Δ₀ * a.Δ₁ < 0) :
    (∃ w, vLin a.Δ₀ a.Δ₁ w = 0 ∧ vLog a.Δ₀ a.Δ₁ w = 0) ↔ a.η = 0 := by
  rw [nullclines_coincide_iff h, eta_eq_zero_iff]

/-! ## Nash equilibria and the Folk Theorem (Section 3; Remark 3.2) -/

section Nash

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `x` is a best response to `y` for the payoff matrix `A`: no mixed strategy earns more
against `y`. -/
def IsBestResponse (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  ∀ x' ∈ closedSimplex ι, x' ⬝ᵥ A.mulVec y ≤ x ⬝ᵥ A.mulVec y

/-- A (mixed) Nash equilibrium of the bimatrix game `(A, B)`, with `B` written from B's
perspective as in Section 2.1. -/
def IsNashEquilibrium (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  x ∈ closedSimplex ι ∧ y ∈ closedSimplex κ ∧ IsBestResponse A x y ∧ IsBestResponse B y x

/-- The mixed strategy with log-odds `v`: `(σ(v), 1 - σ(v))`. -/
noncomputable def profile (v : ℝ) : Fin 2 → ℝ := ![Real.sigmoid v, 1 - Real.sigmoid v]

lemma profile_mem_openSimplex (v : ℝ) : profile v ∈ openSimplex (Fin 2) := by
  refine ⟨?_, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨Real.sigmoid_pos v, by simp [profile, Real.sigmoid_lt_one v]⟩
  · simp [profile]

lemma profile_mem_closedSimplex (v : ℝ) : profile v ∈ closedSimplex (Fin 2) :=
  ⟨fun i => ((profile_mem_openSimplex v).1 i).le, (profile_mem_openSimplex v).2⟩

/-- With two strategies, an interior mixed strategy is a best response iff the agent is
indifferent between its two pure strategies. -/
theorem isBestResponse_iff {A : Matrix (Fin 2) κ ℝ} {x : Fin 2 → ℝ}
    (hx : x ∈ openSimplex (Fin 2)) (y : κ → ℝ) :
    IsBestResponse A x y ↔ A.mulVec y 0 = A.mulVec y 1 := by
  obtain ⟨hpos, hsum⟩ := hx
  rw [Fin.sum_univ_two] at hsum
  have h0 := hpos 0
  have h1 := hpos 1
  unfold IsBestResponse
  simp only [dotProduct, Fin.sum_univ_two]
  constructor
  · intro h
    have e0 : (![1, 0] : Fin 2 → ℝ) ∈ closedSimplex (Fin 2) := by
      refine ⟨?_, ?_⟩
      · rw [Fin.forall_fin_two]; norm_num
      · simp
    have e1 : (![0, 1] : Fin 2 → ℝ) ∈ closedSimplex (Fin 2) := by
      refine ⟨?_, ?_⟩
      · rw [Fin.forall_fin_two]; norm_num
      · simp
    have k0 := h _ e0
    have k1 := h _ e1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero, zero_add] at k0 k1
    have hx0 : x 0 = 1 - x 1 := by linarith
    rw [hx0] at k0 k1
    nlinarith
  · intro h x' hx'
    obtain ⟨-, hs'⟩ := hx'
    rw [Fin.sum_univ_two] at hs'
    rw [h]
    have : x' 0 * A.mulVec y 1 + x' 1 * A.mulVec y 1 = (x' 0 + x' 1) * A.mulVec y 1 := by ring
    have h2 : x 0 * A.mulVec y 1 + x 1 * A.mulVec y 1 = (x 0 + x 1) * A.mulVec y 1 := by ring
    rw [this, h2, hs', hsum]

/-- The Folk Theorem, interior part, for `2 × 2` games (Section 3, opening): the interior Nash
equilibria are exactly the interior rest points of the linear model, in log-odds coordinates. -/
theorem isNash_profile_iff (G : Game) (v w : ℝ) :
    IsNashEquilibrium G.A.toMatrix G.B.toMatrix (profile v) (profile w) ↔
      G.fieldLin (v, w) = 0 := by
  have key : ∀ (a : Payoffs) (u : ℝ), a.toMatrix.mulVec (profile u) 0 =
      a.toMatrix.mulVec (profile u) 1 ↔ vLin a.Δ₀ a.Δ₁ u = 0 := by
    intro a u
    have := linFit_sub a (profile u)
    unfold linFit at this
    rw [← sub_eq_zero, this]
    simp [profile, vLin]
  unfold IsNashEquilibrium
  rw [isBestResponse_iff (profile_mem_openSimplex v),
    isBestResponse_iff (profile_mem_openSimplex w), key, key, fieldLin_eq_zero_iff]
  simp only [profile_mem_closedSimplex, true_and]

/-- On the stratum `Δ₀Δ₁ < 0`, a zero of `v̇_Log` is a zero of `v̇_Lin` iff `η = 0`. -/
lemma vLin_eq_zero_iff_eta_of_vLog (a : Payoffs) (h : a.Δ₀ * a.Δ₁ < 0) {w : ℝ}
    (hw : vLog a.Δ₀ a.Δ₁ w = 0) : vLin a.Δ₀ a.Δ₁ w = 0 ↔ a.η = 0 := by
  rw [← nullclines_coincide_iff_eta a h]
  constructor
  · intro hl
    exact ⟨w, hl, hw⟩
  · intro hc
    have he : a.Δ₀ = -a.Δ₁ := (nullclines_coincide_iff h).mp hc
    obtain ⟨hlin, hlog, -⟩ := barycentre (ne_zero_of_mul_neg h).1 he
    rw [(hlog w).mp hw]
    exact (hlin 0).mpr rfl

/-! DEVIATION: "generically" is formalised as an exact condition on the stratum where both
agents have `Δ₀ⁱΔ₁ⁱ < 0`: the log-linear interior rest point is a Nash equilibrium iff
`η_A = η_B = 0`, a pair of linear equations in the payoffs (the measure-zero statement itself is
not formalised). -/

/-- Remark 3.2: "the Folk Theorem recalled at the opening of this section fails for the
log-linear model: its interior rest points are generically not Nash equilibria of the
underlying game". Precisely: if both agents have `Δ₀ⁱΔ₁ⁱ < 0`, the log-linear interior rest
point is a Nash equilibrium iff `η_A = η_B = 0`. -/
theorem logRestPoint_isNash_iff (G : Game) (hA : G.A.Δ₀ * G.A.Δ₁ < 0)
    (hB : G.B.Δ₀ * G.B.Δ₁ < 0) {v w : ℝ} (hz : G.fieldLog (v, w) = 0) :
    IsNashEquilibrium G.A.toMatrix G.B.toMatrix (profile v) (profile w) ↔
      G.A.η = 0 ∧ G.B.η = 0 := by
  rw [fieldLog_eq_zero_iff] at hz
  rw [isNash_profile_iff, fieldLin_eq_zero_iff, vLin_eq_zero_iff_eta_of_vLog G.A hA hz.1,
    vLin_eq_zero_iff_eta_of_vLog G.B hB hz.2]

/-- The first clause of the Folk Theorem ("every Nash equilibrium is a rest point") fails for
the log-linear model as well: if both agents have `Δ₀ⁱΔ₁ⁱ < 0`, the interior Nash equilibrium is
a rest point of the log-linear field iff `η_A = η_B = 0`. -/
theorem nash_isLogRestPoint_iff (G : Game) (hA : G.A.Δ₀ * G.A.Δ₁ < 0)
    (hB : G.B.Δ₀ * G.B.Δ₁ < 0) {v w : ℝ}
    (hN : IsNashEquilibrium G.A.toMatrix G.B.toMatrix (profile v) (profile w)) :
    G.fieldLog (v, w) = 0 ↔ G.A.η = 0 ∧ G.B.η = 0 := by
  rw [isNash_profile_iff, fieldLin_eq_zero_iff] at hN
  have key : ∀ (a : Payoffs), a.Δ₀ * a.Δ₁ < 0 → ∀ {u : ℝ}, vLin a.Δ₀ a.Δ₁ u = 0 →
      (vLog a.Δ₀ a.Δ₁ u = 0 ↔ a.η = 0) := by
    intro a h u hu
    rw [← nullclines_coincide_iff_eta a h]
    constructor
    · intro hl
      exact ⟨u, hu, hl⟩
    · intro hc
      have he : a.Δ₀ = -a.Δ₁ := (nullclines_coincide_iff h).mp hc
      obtain ⟨hlin, hlog, -⟩ := barycentre (ne_zero_of_mul_neg h).1 he
      rw [(hlin u).mp hu]
      exact (hlog 0).mpr rfl
  rw [fieldLog_eq_zero_iff, key G.A hA hN.1, key G.B hB hN.2]

end Nash

end Displacement

end DominanceInversion

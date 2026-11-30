import DominanceInversion.Defs
import DominanceInversion.Softplus
import DominanceInversion.Asymptotics
import DominanceInversion.Flow
import DominanceInversion.LimitTransport
import DominanceInversion.Reduction
import DominanceInversion.Symmetry

/-!
# Appendix A, Part I: the sign limits, global sign opposition, and the main branch

This file checks the first half of the necessity proof of Theorem 3.1 (Appendix A, Part I) up
to the end of the "main branch" case. Everything is in log-odds coordinates: `v`
is Agent A's log-odds, `w` Agent B's, `x₁ = σ(v)`, `y₁ = σ(w)`, `y₂ = 1 - σ(w)` (so `y₂ → 0` is
`w → +∞`), and the velocities are `vLin`, `vLog` of `Defs.lean`. Auxiliary lemmas are in the
namespace `DominanceInversion.NecessityStrict`. The two strict-dominance examples of Section 3.2
and Figure 2 are in `StrictDominance.lean`.

Contents (numbers as printed in the paper).

* The displayed sign limits at the start of Appendix A, Part I,
  `sign(lim_{y₂→0} v̇_Lin) = sign(-Δ₀)`, `sign(lim_{y₂→1} v̇_Lin) = sign(-Δ₁)`,
  `sign(lim_{y₂→0} v̇_Log) = sign(Δ₁)`, `sign(lim_{y₂→1} v̇_Log) = sign(Δ₀)`, "with limits taken
  in `[-∞, +∞]`": all four hold for every `Δ₀`, `Δ₁` (`appA_display_sign_of_limit`,
  `appA_display_sign_of_limit_ereal`). "these are signs of limits, not limits of signs": the
  limit of the sign differs from the displayed value exactly when one differential vanishes and
  the other does not.
  - Limits of the velocities: `Reduction.tendsto_vLin_atTop`, `Reduction.tendsto_vLin_atBot`
    (in `Reduction.lean`); `NecessityStrict.tendsto_vLog_atTop_of_pos` and its siblings
    (`±∞` with the sign of `Δ₁` as `w → +∞` when `Δ₁ ≠ 0`, `0` when `Δ₁ = 0`; likewise at
    `w → -∞` with `Δ₀`); `NecessityStrict.tendsto_vLog_sub_atTop` ("the velocity is dominated by
    the term `-Δ₁ ln y₂`").
  - The limits of the signs, in general: `appA_sign_vLin_atTop`, `appA_sign_vLin_atBot`,
    `appA_sign_vLog_atTop`, `appA_sign_vLog_atBot`.
  - When the limit of the sign equals the displayed value: `appA_display_vLin_atTop_iff`
    and its three siblings; the four instances where it does not,
    `appA_display_vLin_atTop_limit_of_sign_fails`, ...,
    `appA_display_vLog_atBot_limit_of_sign_fails`.
  - The sentence "the boundary orientations of the two flows can only agree when `Δ₀` and `Δ₁`
    have opposite signs or both vanish; their agreement in sign, or the vanishing of one but not
    the other, is Condition `𝒫_i` (8)": `appA_boundary_orientations_agree_iff` (with the
    eventual signs of the velocities) and `appA_printed_orientations_agree_iff` (with the
    printed signs of limits).
* Global sign opposition (Appendix A, Part I), the three bullets and the sentence after
  them: `appA_sign_opposition_pos`, `appA_sign_opposition_neg`,
  `appA_sign_opposition_half_zero`, `appA_sign_opposition_half_one`,
  `appA_equal_incentives`; the characterisation of eq. (8): `condP_iff_sign_opposition`,
  `condP_iff_mul_neg`.
* The main branch of Appendix A, Part I, `Δ₀ᴬ, Δ₁ᴬ > 0`:
  - "no log-linear orbit stalls, `v` grows at least linearly, and `x₂` decays exponentially":
    `NecessityStrict.fst_log_lower`, `NecessityStrict.tendsto_fst_log`,
    `NecessityStrict.one_sub_sigmoid_fst_log_le`; "`|v̇_Lin| ≥ min(Δ₀ᴬ, Δ₁ᴬ) > 0`":
    `NecessityStrict.min_le_abs_vLin`; "linear orbits do not stall either and
    `T⁺(·, φ_Lin) ⊆ F₀`": `NecessityStrict.fst_lin_upper`, `NecessityStrict.tendsto_fst_lin`,
    `NecessityStrict.limitSet_lin_subset_faceF0`.
  - `Δ₁ᴮ ≠ 0` (vertex limit): `NecessityStrict.tendsto_snd_log_of_pos`,
    `NecessityStrict.tendsto_snd_log_of_neg`, `NecessityStrict.limitSet_log_of_pos`,
    `NecessityStrict.limitSet_log_of_neg`.
  - `Δ₁ᴮ = 0` (sweep): `NecessityStrict.snd_log_converges` (`w` converges, within
    `|Δ₀ᴮ| e^{-v₀}/c` of `w₀`), `NecessityStrict.limitSet_log_of_zero`.
  - The same for the linear flow (used for the reverse direction):
    `NecessityStrict.tendsto_snd_lin_of_pos`, `NecessityStrict.tendsto_snd_lin_of_neg`,
    `NecessityStrict.snd_lin_converges`, `NecessityStrict.limitSet_lin_of_pos`,
    `NecessityStrict.limitSet_lin_of_neg`, `NecessityStrict.limitSet_lin_of_zero`.
  - The limit sets: `appA_limitSet_log_strict` (every `T⁺(z, φ_Log)` is one point of `F₁`),
    `appA_limitSet_lin_strict` (every `T⁺(z, φ_Lin)` is one point of `F₀`).
  - `no_equiv_strict`: no vertex-preserving equivalence from `φ_Log` to `φ_Lin` on the main
    branch (Theorem 3.1, necessity); `no_equiv_strict_rev`: none from `φ_Lin` to `φ_Log` either;
    `not_equiv_rev_of_normalForms`: the reduction of `Symmetry.lean` to the two normal forms, for
    this reverse direction.
  - The phrase "an amount bounded independently of the initial logit `w₀`": the bound of
    `NecessityStrict.snd_log_converges` is uniform in `w₀`, though not in `v₀`
    (`NecessityStrict.snd_log_displacement_unbounded`,
    `NecessityStrict.not_uniform_snd_log_displacement`).

Phase flows of both fields exist and are unique for every game (`Game.existsUnique_phaseFlow_log`,
`Game.existsUnique_phaseFlow_lin` in `Flow.lean`), and interior trajectories of eq. (3) on all of
`ℝ` exist from every interior state (`NecessityStrict.exists_isLogSolution`,
`NecessityStrict.exists_isLinSolution`), so the statements about "every orbit" and "every
interior trajectory" (here and in `StrictDominance.lean`) are not vacuous.
-/

open Set Filter Topology

namespace DominanceInversion

namespace NecessityStrict

/-! ## One-variable facts about the two velocities -/

lemma tendsto_splus_atTop : Tendsto splus atTop atTop :=
  tendsto_atTop_mono (fun z => (lt_splus z).le) tendsto_id

lemma tendsto_splus_atBot : Tendsto splus atBot (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Real.tendsto_exp_atBot
    (fun z => (splus_pos z).le) splus_le_exp

lemma tendsto_splus_neg_atTop : Tendsto (fun w => splus (-w)) atTop (𝓝 0) :=
  tendsto_splus_atBot.comp tendsto_neg_atTop_atBot

/-- `σ(v) ≤ e^v`. -/
lemma sigmoid_le_exp (v : ℝ) : Real.sigmoid v ≤ Real.exp v := by
  rw [Real.sigmoid_def]
  have h1 : Real.exp (-v) ≤ 1 + Real.exp (-v) := by linarith
  calc (1 + Real.exp (-v))⁻¹ ≤ (Real.exp (-v))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
    _ = Real.exp v := by rw [Real.exp_neg, inv_inv]

/-- Exchanging the opponent's strategies, `w ↦ -w`, exchanges `Δ₀` and `Δ₁`. -/
lemma vLog_neg_arg (Δ₀ Δ₁ w : ℝ) : vLog Δ₀ Δ₁ (-w) = vLog Δ₁ Δ₀ w := by
  rw [vLog_eq_splus, vLog_eq_splus, neg_neg]; ring

lemma vLin_neg_arg (Δ₀ Δ₁ w : ℝ) : vLin Δ₀ Δ₁ (-w) = vLin Δ₁ Δ₀ w := by
  simp only [vLin, Real.sigmoid_neg]; ring

lemma vLog_neg_coeffs (Δ₀ Δ₁ w : ℝ) : vLog (-Δ₀) (-Δ₁) w = -vLog Δ₀ Δ₁ w := by
  rw [vLog_eq_splus, vLog_eq_splus]; ring

lemma vLin_neg_coeffs (Δ₀ Δ₁ w : ℝ) : vLin (-Δ₀) (-Δ₁) w = -vLin Δ₀ Δ₁ w := by
  simp only [vLin]; ring

/-- Appendix A, main branch: `v̇_Lin ≤ -min(Δ₀, Δ₁)` (a convex combination of `-Δ₀`, `-Δ₁`). -/
lemma vLin_le_neg_min (Δ₀ Δ₁ w : ℝ) :
    vLin Δ₀ Δ₁ w ≤ -min Δ₀ Δ₁ := by
  have hs0 := Real.sigmoid_nonneg w
  have hs1 := Real.sigmoid_le_one w
  simp only [vLin]
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left Δ₀ Δ₁) hs0,
    mul_le_mul_of_nonneg_right (min_le_right Δ₀ Δ₁) (sub_nonneg.2 hs1)]

/-- Appendix A, main branch: "`|v̇_Lin| ≥ min(Δ₀ᴬ, Δ₁ᴬ) > 0`". -/
lemma min_le_abs_vLin {Δ₀ Δ₁ : ℝ} (h0 : 0 ≤ Δ₀) (h1 : 0 ≤ Δ₁) (w : ℝ) :
    min Δ₀ Δ₁ ≤ |vLin Δ₀ Δ₁ w| := by
  have h := vLin_le_neg_min Δ₀ Δ₁ w
  have hm := le_min h0 h1
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- On the Harmony branch `Δ₀, Δ₁ ≤ 0`: `v̇_Log ≤ -2 ln 2 · min(-Δ₀, -Δ₁)`. -/
lemma vLog_le_of_nonpos {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ ≤ 0) (h1 : Δ₁ ≤ 0) (w : ℝ) :
    vLog Δ₀ Δ₁ w ≤ -(2 * Real.log 2 * min (-Δ₀) (-Δ₁)) := by
  have h := vLog_ge_of_nonneg (neg_nonneg.2 h0) (neg_nonneg.2 h1) w
  rw [vLog_neg_coeffs] at h
  linarith

/-- `v̇_Lin ≥ min(-Δ₀, -Δ₁)` (used on the Harmony branch `Δ₀, Δ₁ < 0`). -/
lemma min_le_vLin (Δ₀ Δ₁ w : ℝ) : min (-Δ₀) (-Δ₁) ≤ vLin Δ₀ Δ₁ w := by
  have h := vLin_le_neg_min (-Δ₀) (-Δ₁) w
  rw [vLin_neg_coeffs] at h
  linarith

lemma two_log_two_mul_min_pos {Δ₀ Δ₁ : ℝ} (h0 : 0 < Δ₀) (h1 : 0 < Δ₁) :
    0 < 2 * Real.log 2 * min Δ₀ Δ₁ :=
  mul_pos (mul_pos two_pos (Real.log_pos one_lt_two)) (lt_min h0 h1)

/-! ### Signs -/

lemma sign_vLog_of_Δ₀_eq_zero {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ = 0) (w : ℝ) :
    SignType.sign (vLog Δ₀ Δ₁ w) = SignType.sign Δ₁ := by
  rw [vLog_eq_splus, h0, zero_mul, zero_add, sign_mul, sign_pos (splus_pos w), mul_one]

lemma sign_vLog_of_Δ₁_eq_zero {Δ₀ Δ₁ : ℝ} (h1 : Δ₁ = 0) (w : ℝ) :
    SignType.sign (vLog Δ₀ Δ₁ w) = SignType.sign Δ₀ := by
  rw [vLog_eq_splus, h1, zero_mul, add_zero, sign_mul, sign_pos (splus_pos (-w)), mul_one]

lemma sign_vLin_of_Δ₀_eq_zero {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ = 0) (w : ℝ) :
    SignType.sign (vLin Δ₀ Δ₁ w) = SignType.sign (-Δ₁) := by
  have e : vLin Δ₀ Δ₁ w = -Δ₁ * (1 - Real.sigmoid w) := by simp only [vLin, h0]; ring
  rw [e, sign_mul, sign_pos (sub_pos.2 (Real.sigmoid_lt_one w)), mul_one]

lemma sign_vLin_of_Δ₁_eq_zero {Δ₀ Δ₁ : ℝ} (h1 : Δ₁ = 0) (w : ℝ) :
    SignType.sign (vLin Δ₀ Δ₁ w) = SignType.sign (-Δ₀) := by
  have e : vLin Δ₀ Δ₁ w = -Δ₀ * Real.sigmoid w := by simp only [vLin, h1]; ring
  rw [e, sign_mul, sign_pos (Real.sigmoid_pos w), mul_one]

/-- If `f → L ≠ 0`, the sign of `f` is eventually the sign of `L`. -/
lemma eventually_sign_eq_of_tendsto {α : Type*} {l : Filter α} {f : α → ℝ} {L : ℝ}
    (h : Tendsto f l (𝓝 L)) (hL : L ≠ 0) : ∀ᶠ a in l, SignType.sign (f a) = SignType.sign L := by
  rcases hL.lt_or_gt with hL | hL
  · filter_upwards [h.eventually (gt_mem_nhds hL)] with a ha
    rw [sign_neg ha, sign_neg hL]
  · filter_upwards [h.eventually (lt_mem_nhds hL)] with a ha
    rw [sign_pos ha, sign_pos hL]

/-- Two signs whose images in `ℝ` are less than `1` apart are equal. -/
lemma signType_eq_of_abs_sub_lt {a b : SignType} (h : |(a : ℝ) - b| < 1) : a = b := by
  revert h; cases a <;> cases b <;> norm_num

/-- A sign-valued function converges (in `ℝ`) iff it is eventually constant: the limit of a
sign is read as eventual equality. -/
lemma tendsto_signType_iff {α : Type*} {l : Filter α} {f : α → SignType} {s : SignType} :
    Tendsto (fun a => (f a : ℝ)) l (𝓝 (s : ℝ)) ↔ ∀ᶠ a in l, f a = s := by
  constructor
  · intro h
    filter_upwards [h.eventually (Metric.ball_mem_nhds _ one_pos)] with a ha
    exact signType_eq_of_abs_sub_lt (by simpa [Metric.mem_ball, Real.dist_eq] using ha)
  · intro h
    exact tendsto_nhds_of_eventually_eq (h.mono fun a ha => by rw [ha])

/-- If the sign of `f` is eventually `s`, its limit (in `ℝ`) is `s'` iff `s = s'`. -/
lemma tendsto_sign_iff_of_eventually {α : Type*} {l : Filter α} [NeBot l] {f : α → ℝ}
    {s s' : SignType} (h : ∀ᶠ a in l, SignType.sign (f a) = s) :
    Tendsto (fun a => (SignType.sign (f a) : ℝ)) l (𝓝 (s' : ℝ)) ↔ s = s' := by
  rw [tendsto_signType_iff]
  refine ⟨fun h' => ?_, fun e => e ▸ h⟩
  obtain ⟨a, h1, h2⟩ := (h.and h').exists
  exact h1.symm.trans h2

/-- The branches of eq. (8). -/
lemma condP_iff_cases (a : Payoffs) :
    a.CondP ↔ (0 < a.Δ₀ ∧ 0 < a.Δ₁) ∨ (a.Δ₀ < 0 ∧ a.Δ₁ < 0) ∨ (a.Δ₀ = 0 ∧ a.Δ₁ ≠ 0) ∨
      (a.Δ₁ = 0 ∧ a.Δ₀ ≠ 0) := by
  constructor
  · rintro (hpos | ⟨hz, hne⟩)
    · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases mul_eq_zero.1 hz with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨h, fun h' => hne (h.trans h'.symm)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, fun h' => hne (h'.trans h.symm)⟩))
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩)
    · exact Or.inl (mul_pos h0 h1)
    · exact Or.inl (mul_pos_of_neg_of_neg h0 h1)
    · exact Or.inr ⟨by rw [h0, zero_mul], fun h => h1 (h0 ▸ h).symm⟩
    · exact Or.inr ⟨by rw [h1, mul_zero], fun h => h0 (h1 ▸ h)⟩

/-- The complement of eq. (8): opposite non-zero signs, or full indifference. -/
lemma not_condP_iff (a : Payoffs) :
    ¬ a.CondP ↔ a.Δ₀ * a.Δ₁ < 0 ∨ (a.Δ₀ = 0 ∧ a.Δ₁ = 0) := by
  simp only [Payoffs.CondP, not_or, not_lt, not_and, not_not]
  constructor
  · rintro ⟨hle, heq⟩
    rcases hle.lt_or_eq with hlt | h0
    · exact Or.inl hlt
    · have e := heq h0
      rw [e, mul_self_eq_zero] at h0
      exact Or.inr ⟨e.trans h0, h0⟩
  · rintro (h | ⟨h0, h1⟩)
    · exact ⟨h.le, fun h' => absurd h' h.ne⟩
    · exact ⟨by rw [h0, zero_mul], fun _ => h0.trans h1.symm⟩

end NecessityStrict

open NecessityStrict

/-! ## Global sign opposition (Appendix A, Part I) -/

/-- **Appendix A, Part I, global sign opposition, first bullet**. "if `Δ₀ⁱ, Δ₁ⁱ > 0`,
then `v̇_Log` is a sum of two positive terms (every `ln y_k < 0` on the open simplex) whilst
`v̇_Lin` is a sum of two negative terms, so `v̇_Log > 0 > v̇_Lin` everywhere".

Here `v̇_Log = -Δ₀ ln y₁ - Δ₁ ln y₂` and `v̇_Lin = -Δ₀ y₁ - Δ₁ y₂` at `y₁ = σ(w)`, `y₂ = 1 - σ(w)`,
for every `w ∈ ℝ` (every interior opponent strategy). -/
theorem appA_sign_opposition_pos {Δ₀ Δ₁ : ℝ} (h0 : 0 < Δ₀) (h1 : 0 < Δ₁) (w : ℝ) :
    (0 < -Δ₀ * Real.log (Real.sigmoid w) ∧ 0 < -Δ₁ * Real.log (1 - Real.sigmoid w)) ∧
    (-Δ₀ * Real.sigmoid w < 0 ∧ -Δ₁ * (1 - Real.sigmoid w) < 0) ∧
    0 < vLog Δ₀ Δ₁ w ∧ vLin Δ₀ Δ₁ w < 0 := by
  have hs0 := Real.sigmoid_pos w
  have hs1 := sub_pos.2 (Real.sigmoid_lt_one w)
  have hl0 : Real.log (Real.sigmoid w) < 0 := Real.log_neg hs0 (Real.sigmoid_lt_one w)
  have hl1 : Real.log (1 - Real.sigmoid w) < 0 :=
    Real.log_neg hs1 (by linarith [Real.sigmoid_pos w])
  have a1 : 0 < -Δ₀ * Real.log (Real.sigmoid w) := by nlinarith
  have a2 : 0 < -Δ₁ * Real.log (1 - Real.sigmoid w) := by nlinarith
  have b1 : -Δ₀ * Real.sigmoid w < 0 := by nlinarith
  have b2 : -Δ₁ * (1 - Real.sigmoid w) < 0 := by nlinarith
  refine ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ?_, ?_⟩
  · simp only [vLog]; linarith
  · simp only [vLin]; linarith

/-- **Appendix A, Part I, global sign opposition, second bullet**. "if `Δ₀ⁱ, Δ₁ⁱ < 0`,
then symmetrically `v̇_Log < 0 < v̇_Lin` everywhere". -/
theorem appA_sign_opposition_neg {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) (h1 : Δ₁ < 0) (w : ℝ) :
    vLog Δ₀ Δ₁ w < 0 ∧ 0 < vLin Δ₀ Δ₁ w := by
  have h := (appA_sign_opposition_pos (neg_pos.2 h0) (neg_pos.2 h1) w).2.2
  rw [vLog_neg_coeffs, vLin_neg_coeffs] at h
  constructor <;> linarith [h.1, h.2]

/-! DEVIATION (weaker hypothesis): the paper assumes `Δ₀ = 0 ≠ Δ₁`; the two identities and the
two signs hold for `Δ₀ = 0` alone. Likewise for `appA_sign_opposition_half_one`. -/

/-- **Appendix A, Part I, global sign opposition, third bullet**. "if `Δ₀ⁱ = 0 ≠ Δ₁ⁱ`,
then `v̇_Log = -Δ₁ⁱ ln y₂` carries the sign of `Δ₁ⁱ` whilst `v̇_Lin = -Δ₁ⁱ y₂` carries the sign of
`-Δ₁ⁱ`".

The hypothesis `Δ₁ ≠ 0` is not needed for these identities (for `Δ₁ = 0` all signs are `0`); it
is what makes the two signs non-zero, hence opposite. -/
theorem appA_sign_opposition_half_zero {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ = 0) (w : ℝ) :
    vLog Δ₀ Δ₁ w = -Δ₁ * Real.log (1 - Real.sigmoid w) ∧
    vLin Δ₀ Δ₁ w = -Δ₁ * (1 - Real.sigmoid w) ∧
    SignType.sign (vLog Δ₀ Δ₁ w) = SignType.sign Δ₁ ∧
    SignType.sign (vLin Δ₀ Δ₁ w) = -SignType.sign Δ₁ := by
  refine ⟨by simp only [vLog, h0]; ring, by simp only [vLin, h0]; ring,
    sign_vLog_of_Δ₀_eq_zero h0 w, ?_⟩
  rw [sign_vLin_of_Δ₀_eq_zero h0 w, Left.sign_neg]

/-- **Appendix A, Part I, global sign opposition, third bullet, mirrored**:
"(symmetrically when `Δ₁ⁱ = 0 ≠ Δ₀ⁱ`)": `v̇_Log = -Δ₀ ln y₁` has the sign of `Δ₀`, and
`v̇_Lin = -Δ₀ y₁` the sign of `-Δ₀`. -/
theorem appA_sign_opposition_half_one {Δ₀ Δ₁ : ℝ} (h1 : Δ₁ = 0) (w : ℝ) :
    vLog Δ₀ Δ₁ w = -Δ₀ * Real.log (Real.sigmoid w) ∧
    vLin Δ₀ Δ₁ w = -Δ₀ * Real.sigmoid w ∧
    SignType.sign (vLog Δ₀ Δ₁ w) = SignType.sign Δ₀ ∧
    SignType.sign (vLin Δ₀ Δ₁ w) = -SignType.sign Δ₀ := by
  refine ⟨by simp only [vLog, h1]; ring, by simp only [vLin, h1]; ring,
    sign_vLog_of_Δ₁_eq_zero h1 w, ?_⟩
  rw [sign_vLin_of_Δ₁_eq_zero h1 w, Left.sign_neg]

/-- **Appendix A, Part I**: "Games with equal non-zero incentives (`Δ₀ⁱ = Δ₁ⁱ ≠ 0`) fall
under the first two branches." -/
theorem appA_equal_incentives {Δ₀ Δ₁ : ℝ} (h : Δ₀ = Δ₁) (hne : Δ₀ ≠ 0) :
    (0 < Δ₀ ∧ 0 < Δ₁) ∨ (Δ₀ < 0 ∧ Δ₁ < 0) := by
  subst h
  rcases hne.lt_or_gt with h | h
  · exact Or.inr ⟨h, h⟩
  · exact Or.inl ⟨h, h⟩

/-! DEVIATION (stronger conclusion): the paper states the direction "`𝒫_i` ⇒ constant, opposite
signs"; `condP_iff_sign_opposition` and `condP_iff_mul_neg` prove the equivalence. -/

/-- **Appendix A, Part I, global sign opposition**: "On every branch of `𝒫_i`, the two
scalar velocities have constant, opposite signs on the entire interior", and conversely: the
velocities of one agent have constant, opposite, non-zero signs on all of `ℝ` (every interior
opponent strategy) **iff** that agent satisfies `𝒫_i` (eq. (8)). -/
theorem condP_iff_sign_opposition (a : Payoffs) :
    a.CondP ↔ ∃ s : SignType, s ≠ 0 ∧
      ∀ w, SignType.sign (vLog a.Δ₀ a.Δ₁ w) = s ∧ SignType.sign (vLin a.Δ₀ a.Δ₁ w) = -s := by
  constructor
  · intro h
    rcases (condP_iff_cases a).1 h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩
    · refine ⟨1, one_ne_zero, fun w => ?_⟩
      have := (appA_sign_opposition_pos h0 h1 w).2.2
      exact ⟨sign_pos this.1, sign_neg this.2⟩
    · refine ⟨-1, by decide, fun w => ?_⟩
      have := appA_sign_opposition_neg h0 h1 w
      rw [neg_neg]
      exact ⟨sign_neg this.1, sign_pos this.2⟩
    · exact ⟨SignType.sign a.Δ₁, sign_ne_zero.2 h1, fun w =>
        ⟨(appA_sign_opposition_half_zero h0 w).2.2.1, (appA_sign_opposition_half_zero h0 w).2.2.2⟩⟩
    · exact ⟨SignType.sign a.Δ₀, sign_ne_zero.2 h0, fun w =>
        ⟨(appA_sign_opposition_half_one h1 w).2.2.1, (appA_sign_opposition_half_one h1 w).2.2.2⟩⟩
  · rintro ⟨s, hs, hw⟩
    by_contra hP
    rcases (not_condP_iff a).1 hP with hneg | ⟨h0, h1⟩
    · -- `v̇_Lin` tends to `-Δ₀` at one end and to `-Δ₁` at the other: it changes sign
      have h0 : a.Δ₀ ≠ 0 := fun h => by rw [h, zero_mul] at hneg; exact lt_irrefl _ hneg
      have h1 : a.Δ₁ ≠ 0 := fun h => by rw [h, mul_zero] at hneg; exact lt_irrefl _ hneg
      obtain ⟨w₁, hw₁⟩ := (eventually_sign_eq_of_tendsto (Reduction.tendsto_vLin_atTop a.Δ₀ a.Δ₁)
        (neg_ne_zero.2 h0)).exists
      obtain ⟨w₂, hw₂⟩ := (eventually_sign_eq_of_tendsto (Reduction.tendsto_vLin_atBot a.Δ₀ a.Δ₁)
        (neg_ne_zero.2 h1)).exists
      rw [(hw w₁).2, Left.sign_neg] at hw₁
      rw [(hw w₂).2, Left.sign_neg] at hw₂
      have hm := sign_mul a.Δ₀ a.Δ₁
      rw [sign_neg hneg, ← neg_inj.1 hw₁, ← neg_inj.1 hw₂] at hm
      revert hm hs; cases s <;> decide
    · have := (hw 0).1
      rw [vLog_eq_splus, h0, h1] at this
      simp at this
      exact hs this.symm

/-! ## The sign limits displayed at the start of Appendix A, Part I

The paper displays `sign(lim_{y₂→0} v̇_Lin) = sign(-Δ₀)`, `sign(lim_{y₂→1} v̇_Lin) = sign(-Δ₁)`,
`sign(lim_{y₂→0} v̇_Log) = sign(Δ₁)`, `sign(lim_{y₂→1} v̇_Log) = sign(Δ₀)`, "with limits taken
in `[-∞, +∞]`". In log-odds coordinates `y₂ → 0` is `w → +∞` (`atTop`) and `y₂ → 1` is
`w → -∞` (`atBot`). For the limits of the signs, which the paper contrasts with these: a sign
takes the three values `-1, 0, 1`, so its limit (in `ℝ`) exists iff it is eventually constant
(`NecessityStrict.tendsto_signType_iff`). -/

namespace NecessityStrict

/-- `v̇_Log → +∞` as `y₂ → 0` (`w → +∞`) when `Δ₁ > 0`. -/
theorem tendsto_vLog_atTop_of_pos {Δ₀ Δ₁ : ℝ} (h1 : 0 < Δ₁) :
    Tendsto (vLog Δ₀ Δ₁) atTop atTop :=
  ((tendsto_splus_neg_atTop.const_mul Δ₀).add_atTop
    (tendsto_splus_atTop.const_mul_atTop h1)).congr fun w => (vLog_eq_splus Δ₀ Δ₁ w).symm

/-- `v̇_Log → -∞` as `y₂ → 0` (`w → +∞`) when `Δ₁ < 0`. -/
theorem tendsto_vLog_atTop_of_neg {Δ₀ Δ₁ : ℝ} (h1 : Δ₁ < 0) :
    Tendsto (vLog Δ₀ Δ₁) atTop atBot :=
  ((tendsto_splus_neg_atTop.const_mul Δ₀).add_atBot
    (tendsto_splus_atTop.const_mul_atTop_of_neg h1)).congr fun w => (vLog_eq_splus Δ₀ Δ₁ w).symm

/-- `v̇_Log → 0` as `y₂ → 0` (`w → +∞`) when `Δ₁ = 0`; it keeps the sign of `Δ₀` throughout
(`sign_vLog_of_Δ₁_eq_zero`). -/
theorem tendsto_vLog_atTop_of_zero {Δ₀ Δ₁ : ℝ} (h1 : Δ₁ = 0) :
    Tendsto (vLog Δ₀ Δ₁) atTop (𝓝 0) := by
  have h := tendsto_splus_neg_atTop.const_mul Δ₀
  rw [mul_zero] at h
  exact h.congr fun w => by rw [vLog_eq_splus, h1, zero_mul, add_zero]

/-- Appendix A, Part I: "As `y₂ → 0`, `y₁ → 1`, which forces `ln y₁ → 0` and
`ln y₂ → -∞`: the velocity is dominated by the term `-Δ₁ⁱ ln y₂`". Precisely, the difference
`v̇_Log - (-Δ₁ ln y₂) = -Δ₀ ln y₁` tends to `0`. -/
theorem tendsto_vLog_sub_atTop (Δ₀ Δ₁ : ℝ) :
    Tendsto (fun w => vLog Δ₀ Δ₁ w - (-Δ₁ * Real.log (1 - Real.sigmoid w))) atTop (𝓝 0) := by
  have h := tendsto_splus_neg_atTop.const_mul Δ₀
  rw [mul_zero] at h
  refine h.congr fun w => ?_
  rw [vLog_eq_splus, log_one_sub_sigmoid]; ring

/-- `v̇_Log → +∞` as `y₂ → 1` (`w → -∞`) when `Δ₀ > 0`. -/
theorem tendsto_vLog_atBot_of_pos {Δ₀ Δ₁ : ℝ} (h0 : 0 < Δ₀) :
    Tendsto (vLog Δ₀ Δ₁) atBot atTop := by
  rw [← Asymp.tendsto_comp_neg_atTop_iff]
  simp only [vLog_neg_arg]
  exact tendsto_vLog_atTop_of_pos h0

/-- `v̇_Log → -∞` as `y₂ → 1` (`w → -∞`) when `Δ₀ < 0`. -/
theorem tendsto_vLog_atBot_of_neg {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ < 0) :
    Tendsto (vLog Δ₀ Δ₁) atBot atBot := by
  rw [← Asymp.tendsto_comp_neg_atTop_iff]
  simp only [vLog_neg_arg]
  exact tendsto_vLog_atTop_of_neg h0

/-- `v̇_Log → 0` as `y₂ → 1` (`w → -∞`) when `Δ₀ = 0`. -/
theorem tendsto_vLog_atBot_of_zero {Δ₀ Δ₁ : ℝ} (h0 : Δ₀ = 0) :
    Tendsto (vLog Δ₀ Δ₁) atBot (𝓝 0) := by
  rw [← Asymp.tendsto_comp_neg_atTop_iff]
  simp only [vLog_neg_arg]
  exact tendsto_vLog_atTop_of_zero h0

/-- `sign(Δ₀) = -sign(Δ₁)` is the complement of eq. (8). -/
lemma not_condP_iff_sign (a : Payoffs) :
    ¬ a.CondP ↔ SignType.sign a.Δ₀ = -SignType.sign a.Δ₁ := by
  constructor
  · intro h
    rcases (not_condP_iff a).1 h with hneg | ⟨h0, h1⟩
    · have hm := sign_mul a.Δ₀ a.Δ₁
      rw [sign_neg hneg] at hm
      have key : ∀ x y : SignType, -1 = x * y → x = -y := by decide
      exact key _ _ hm
    · rw [h0, h1, sign_zero, neg_zero]
  · intro h hP
    rcases (condP_iff_cases a).1 hP with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [sign_pos h0, sign_pos h1] at h; exact absurd h (by decide)
    · rw [sign_neg h0, sign_neg h1] at h; exact absurd h (by decide)
    · rw [h0, sign_zero, eq_comm, SignType.neg_eq_zero_iff, sign_eq_zero_iff] at h; exact h1 h
    · rw [h1, sign_zero, neg_zero, sign_eq_zero_iff] at h; exact h0 h

end NecessityStrict

/-! The four displays at the start of Appendix A, Part I, `sign(lim_{y₂→0} v̇_Lin) = sign(-Δ₀ⁱ)`
and its three siblings, are signs of limits, with the limit of the velocity taken in `[-∞, ∞]`;
all four hold for every `Δ₀ⁱ`, `Δ₁ⁱ` (`appA_display_sign_of_limit`,
`appA_display_sign_of_limit_ereal`). The paper adds: "When one differential is zero and the
other is not, the velocity tends to zero at the corresponding end while keeping the sign of the
other differential near it, so these are signs of limits, not limits of signs." Accordingly, the
limit of the sign equals the displayed value iff the "leading" differential is non-zero or both
vanish (`appA_display_vLin_atTop_iff` and its siblings), and differs from it exactly when one
differential vanishes and the other does not (`appA_display_vLin_atTop_limit_of_sign_fails` and
its siblings). `appA_sign_vLin_atTop`, `appA_sign_vLin_atBot`, `appA_sign_vLog_atTop`,
`appA_sign_vLog_atBot` give the limits of the signs in every case. The conclusion the paper
draws next holds with either (`appA_boundary_orientations_agree_iff`,
`appA_printed_orientations_agree_iff`). -/

/-- **Appendix A, Part I, the displays as signs of limits**: "evaluating the
scalar velocity `v̇_Lin = -Δ₀ⁱ y₁ - Δ₁ⁱ y₂` at the boundaries (`y₂ → 0 ⟹ y₁ → 1`) yields direct
algebraic limits"; for the log-linear velocity, as `y₂ → 0` "the velocity is dominated by the
term `-Δ₁ⁱ ln y₂`, which diverges with the sign of `Δ₁ⁱ` (and vanishes with it when `Δ₁ⁱ = 0`).
Symmetrically, as `y₂ → 1` the term `-Δ₀ⁱ ln y₁` dominates."

For all `Δ₀`, `Δ₁`: `v̇_Lin → -Δ₀` as `y₂ → 0` (`w → +∞`) and `v̇_Lin → -Δ₁` as `y₂ → 1`
(`w → -∞`); `v̇_Log → +∞`, `-∞` or `0` as `y₂ → 0` according as `Δ₁ > 0`, `Δ₁ < 0` or
`Δ₁ = 0`, and likewise as `y₂ → 1` with `Δ₀`. So the sign of each limit is the printed value
(`appA_display_sign_of_limit_ereal`). -/
theorem appA_display_sign_of_limit (Δ₀ Δ₁ : ℝ) :
    Tendsto (vLin Δ₀ Δ₁) atTop (𝓝 (-Δ₀)) ∧ Tendsto (vLin Δ₀ Δ₁) atBot (𝓝 (-Δ₁)) ∧
    (0 < Δ₁ → Tendsto (vLog Δ₀ Δ₁) atTop atTop) ∧
    (Δ₁ < 0 → Tendsto (vLog Δ₀ Δ₁) atTop atBot) ∧
    (Δ₁ = 0 → Tendsto (vLog Δ₀ Δ₁) atTop (𝓝 0)) ∧
    (0 < Δ₀ → Tendsto (vLog Δ₀ Δ₁) atBot atTop) ∧
    (Δ₀ < 0 → Tendsto (vLog Δ₀ Δ₁) atBot atBot) ∧
    (Δ₀ = 0 → Tendsto (vLog Δ₀ Δ₁) atBot (𝓝 0)) :=
  ⟨Reduction.tendsto_vLin_atTop Δ₀ Δ₁, Reduction.tendsto_vLin_atBot Δ₀ Δ₁,
    tendsto_vLog_atTop_of_pos, tendsto_vLog_atTop_of_neg, tendsto_vLog_atTop_of_zero,
    tendsto_vLog_atBot_of_pos, tendsto_vLog_atBot_of_neg, tendsto_vLog_atBot_of_zero⟩

/-- A real function whose limit along `l` is `+∞`, `-∞` or `0` according to the sign of `d` has
a limit in `[-∞, ∞]` whose sign is `sign d`. -/
lemma NecessityStrict.exists_ereal_limit_sign {l : Filter ℝ} {f : ℝ → ℝ} {d : ℝ}
    (hpos : 0 < d → Tendsto f l atTop) (hneg : d < 0 → Tendsto f l atBot)
    (hzero : d = 0 → Tendsto f l (𝓝 0)) :
    ∃ L : EReal, Tendsto (fun w => (f w : EReal)) l (𝓝 L) ∧
      SignType.sign L = SignType.sign d := by
  rcases lt_trichotomy d 0 with h | h | h
  · exact ⟨⊥, EReal.tendsto_coe_nhds_bot_iff.2 (hneg h), by rw [EReal.sign_bot, sign_neg h]⟩
  · refine ⟨((0 : ℝ) : EReal), EReal.tendsto_coe.2 (hzero h), ?_⟩
    rw [EReal.sign_coe, h]
  · exact ⟨⊤, EReal.tendsto_coe_nhds_top_iff.2 (hpos h), by rw [EReal.sign_top, sign_pos h]⟩

/-- **Appendix A, Part I, the four displays as printed**:
`sign(lim_{y₂→0} v̇_Lin) = sign(-Δ₀ⁱ)`, `sign(lim_{y₂→1} v̇_Lin) = sign(-Δ₁ⁱ)`,
`sign(lim_{y₂→0} v̇_Log) = sign(Δ₁ⁱ)`, `sign(lim_{y₂→1} v̇_Log) = sign(Δ₀ⁱ)`, "with limits taken
in `[-∞, +∞]`". For all `Δ₀`, `Δ₁`
each velocity has a limit `L` in `[-∞, ∞]` (unique, as `[-∞, ∞]` is Hausdorff) as `y₂ → 0`
(`w → +∞`) and as `y₂ → 1` (`w → -∞`), and `sign L` is the printed value. -/
theorem appA_display_sign_of_limit_ereal (Δ₀ Δ₁ : ℝ) :
    (∃ L : EReal, Tendsto (fun w => (vLin Δ₀ Δ₁ w : EReal)) atTop (𝓝 L) ∧
      SignType.sign L = SignType.sign (-Δ₀)) ∧
    (∃ L : EReal, Tendsto (fun w => (vLin Δ₀ Δ₁ w : EReal)) atBot (𝓝 L) ∧
      SignType.sign L = SignType.sign (-Δ₁)) ∧
    (∃ L : EReal, Tendsto (fun w => (vLog Δ₀ Δ₁ w : EReal)) atTop (𝓝 L) ∧
      SignType.sign L = SignType.sign Δ₁) ∧
    (∃ L : EReal, Tendsto (fun w => (vLog Δ₀ Δ₁ w : EReal)) atBot (𝓝 L) ∧
      SignType.sign L = SignType.sign Δ₀) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := appA_display_sign_of_limit Δ₀ Δ₁
  exact ⟨⟨((-Δ₀ : ℝ) : EReal), EReal.tendsto_coe.2 h1, EReal.sign_coe _⟩,
    ⟨((-Δ₁ : ℝ) : EReal), EReal.tendsto_coe.2 h2, EReal.sign_coe _⟩,
    NecessityStrict.exists_ereal_limit_sign h3 h4 h5,
    NecessityStrict.exists_ereal_limit_sign h6 h7 h8⟩

/-- **Appendix A, Part I, the limit of the sign of `v̇_Lin` as `y₂ → 0`** (the display is the
sign of the limit, `appA_display_sign_of_limit`). As `y₂ → 0` (`w → +∞`) the sign of `v̇_Lin`
is eventually `sign(-Δ₀)` when `Δ₀ ≠ 0`, and `sign(-Δ₁)` when `Δ₀ = 0` (then `v̇_Lin = -Δ₁ y₂`
has the sign of `-Δ₁` throughout). -/
theorem appA_sign_vLin_atTop (Δ₀ Δ₁ : ℝ) :
    ∀ᶠ w in atTop, SignType.sign (vLin Δ₀ Δ₁ w) =
      if Δ₀ = 0 then SignType.sign (-Δ₁) else SignType.sign (-Δ₀) := by
  split_ifs with h0
  · exact Eventually.of_forall (sign_vLin_of_Δ₀_eq_zero h0)
  · exact eventually_sign_eq_of_tendsto (Reduction.tendsto_vLin_atTop Δ₀ Δ₁) (neg_ne_zero.2 h0)

/-- **Appendix A, Part I, the limit of the sign of `v̇_Lin` as `y₂ → 1`**. As `y₂ → 1`
(`w → -∞`) the sign of `v̇_Lin` is eventually `sign(-Δ₁)` when `Δ₁ ≠ 0`, and `sign(-Δ₀)` when
`Δ₁ = 0`. -/
theorem appA_sign_vLin_atBot (Δ₀ Δ₁ : ℝ) :
    ∀ᶠ w in atBot, SignType.sign (vLin Δ₀ Δ₁ w) =
      if Δ₁ = 0 then SignType.sign (-Δ₀) else SignType.sign (-Δ₁) := by
  split_ifs with h1
  · exact Eventually.of_forall (sign_vLin_of_Δ₁_eq_zero h1)
  · exact eventually_sign_eq_of_tendsto (Reduction.tendsto_vLin_atBot Δ₀ Δ₁) (neg_ne_zero.2 h1)

/-- **Appendix A, Part I, the limit of the sign of `v̇_Log` as `y₂ → 0`**. As `y₂ → 0`
(`w → +∞`) the sign of `v̇_Log` is eventually `sign(Δ₁)` when `Δ₁ ≠ 0`, and `sign(Δ₀)` when
`Δ₁ = 0` (then `v̇_Log = -Δ₀ ln y₁` has the sign of `Δ₀` throughout). -/
theorem appA_sign_vLog_atTop (Δ₀ Δ₁ : ℝ) :
    ∀ᶠ w in atTop, SignType.sign (vLog Δ₀ Δ₁ w) =
      if Δ₁ = 0 then SignType.sign Δ₀ else SignType.sign Δ₁ := by
  split_ifs with h1
  · exact Eventually.of_forall (sign_vLog_of_Δ₁_eq_zero h1)
  · rcases Ne.lt_or_gt h1 with h1 | h1
    · filter_upwards [(tendsto_vLog_atTop_of_neg (Δ₀ := Δ₀) h1).eventually_lt_atBot 0] with w hw
      rw [sign_neg hw, sign_neg h1]
    · filter_upwards [(tendsto_vLog_atTop_of_pos (Δ₀ := Δ₀) h1).eventually_gt_atTop 0] with w hw
      rw [sign_pos hw, sign_pos h1]

/-- **Appendix A, Part I, the limit of the sign of `v̇_Log` as `y₂ → 1`**. As `y₂ → 1`
(`w → -∞`) the sign of `v̇_Log` is eventually `sign(Δ₀)` when `Δ₀ ≠ 0`, and `sign(Δ₁)` when
`Δ₀ = 0`. -/
theorem appA_sign_vLog_atBot (Δ₀ Δ₁ : ℝ) :
    ∀ᶠ w in atBot, SignType.sign (vLog Δ₀ Δ₁ w) =
      if Δ₀ = 0 then SignType.sign Δ₁ else SignType.sign Δ₀ := by
  split_ifs with h0
  · exact Eventually.of_forall (sign_vLog_of_Δ₀_eq_zero h0)
  · rcases Ne.lt_or_gt h0 with h0 | h0
    · filter_upwards [(tendsto_vLog_atBot_of_neg (Δ₁ := Δ₁) h0).eventually_lt_atBot 0] with w hw
      rw [sign_neg hw, sign_neg h0]
    · filter_upwards [(tendsto_vLog_atBot_of_pos (Δ₁ := Δ₁) h0).eventually_gt_atTop 0] with w hw
      rw [sign_pos hw, sign_pos h0]

/-- **Appendix A, Part I**, the display `sign(lim_{y₂→0} v̇_Lin) = sign(-Δ₀ⁱ)` with the limit
(in `ℝ`) of the sign in place of the sign of the limit: this holds **iff** `Δ₀ ≠ 0` or `Δ₁ = 0`,
and fails exactly when `Δ₀ = 0 ≠ Δ₁`. The display itself, a sign of a limit, always holds
(`appA_display_sign_of_limit`). -/
theorem appA_display_vLin_atTop_iff (Δ₀ Δ₁ : ℝ) :
    Tendsto (fun w => (SignType.sign (vLin Δ₀ Δ₁ w) : ℝ)) atTop (𝓝 (SignType.sign (-Δ₀) : ℝ)) ↔
      Δ₀ ≠ 0 ∨ Δ₁ = 0 := by
  rw [tendsto_sign_iff_of_eventually (appA_sign_vLin_atTop Δ₀ Δ₁)]
  split_ifs with h <;> simp [h, sign_eq_zero_iff]

/-- **Appendix A, Part I**, the display `sign(lim_{y₂→1} v̇_Lin) = sign(-Δ₁ⁱ)` with the limit
of the sign in place of the sign of the limit: this holds **iff** `Δ₁ ≠ 0` or `Δ₀ = 0`, and
fails exactly when `Δ₁ = 0 ≠ Δ₀`. -/
theorem appA_display_vLin_atBot_iff (Δ₀ Δ₁ : ℝ) :
    Tendsto (fun w => (SignType.sign (vLin Δ₀ Δ₁ w) : ℝ)) atBot (𝓝 (SignType.sign (-Δ₁) : ℝ)) ↔
      Δ₁ ≠ 0 ∨ Δ₀ = 0 := by
  rw [tendsto_sign_iff_of_eventually (appA_sign_vLin_atBot Δ₀ Δ₁)]
  split_ifs with h <;> simp [h, sign_eq_zero_iff]

/-- **Appendix A, Part I**, the display `sign(lim_{y₂→0} v̇_Log) = sign(Δ₁ⁱ)` with the limit
of the sign in place of the sign of the limit: this holds **iff** `Δ₁ ≠ 0` or `Δ₀ = 0`, and
fails exactly when `Δ₁ = 0 ≠ Δ₀`: the dominant term `-Δ₁ ln y₂` "vanishes with" `Δ₁`, and so
does the limit of `v̇_Log`, but the sign of `v̇_Log` itself is then that of `Δ₀`, not `0`. -/
theorem appA_display_vLog_atTop_iff (Δ₀ Δ₁ : ℝ) :
    Tendsto (fun w => (SignType.sign (vLog Δ₀ Δ₁ w) : ℝ)) atTop (𝓝 (SignType.sign Δ₁ : ℝ)) ↔
      Δ₁ ≠ 0 ∨ Δ₀ = 0 := by
  rw [tendsto_sign_iff_of_eventually (appA_sign_vLog_atTop Δ₀ Δ₁)]
  split_ifs with h <;> simp [h, sign_eq_zero_iff]

/-- **Appendix A, Part I**, the display `sign(lim_{y₂→1} v̇_Log) = sign(Δ₀ⁱ)` with the limit
of the sign in place of the sign of the limit: this holds **iff** `Δ₀ ≠ 0` or `Δ₁ = 0`, and
fails exactly when `Δ₀ = 0 ≠ Δ₁`. -/
theorem appA_display_vLog_atBot_iff (Δ₀ Δ₁ : ℝ) :
    Tendsto (fun w => (SignType.sign (vLog Δ₀ Δ₁ w) : ℝ)) atBot (𝓝 (SignType.sign Δ₀ : ℝ)) ↔
      Δ₀ ≠ 0 ∨ Δ₁ = 0 := by
  rw [tendsto_sign_iff_of_eventually (appA_sign_vLog_atBot Δ₀ Δ₁)]
  split_ifs with h <;> simp [h, sign_eq_zero_iff]

/-- **Signs of limits, not limits of signs** (Appendix A, Part I), for the display
`sign(lim_{y₂→0} v̇_Lin) = sign(-Δ₀ⁱ)` with `(Δ₀, Δ₁) = (0, 1)` (Agent i has a weakly dominant
Strategy 2, a game in `𝒟`): `sign(v̇_Lin) = -1` at every interior point, so the limit of the sign
is `-1`, while `sign(-Δ₀) = 0`. The sign of the limit is as displayed: `v̇_Lin → -Δ₀ = 0`
(`appA_display_sign_of_limit`). -/
theorem appA_display_vLin_atTop_limit_of_sign_fails :
    (∀ w, SignType.sign (vLin 0 1 w) = -1) ∧ SignType.sign (-(0 : ℝ)) = 0 ∧
      ¬ Tendsto (fun w => (SignType.sign (vLin 0 1 w) : ℝ)) atTop
        (𝓝 (SignType.sign (-(0 : ℝ)) : ℝ)) := by
  refine ⟨fun w => ?_, by simp, by rw [appA_display_vLin_atTop_iff]; norm_num⟩
  rw [sign_vLin_of_Δ₀_eq_zero rfl, sign_neg (by norm_num)]

/-- **Signs of limits, not limits of signs**, for the display
`sign(lim_{y₂→1} v̇_Lin) = sign(-Δ₁ⁱ)` with `(Δ₀, Δ₁) = (1, 0)`: `sign(v̇_Lin) = -1` everywhere,
while `sign(-Δ₁) = 0`. The sign of the limit is as displayed: `v̇_Lin → -Δ₁ = 0`. -/
theorem appA_display_vLin_atBot_limit_of_sign_fails :
    (∀ w, SignType.sign (vLin 1 0 w) = -1) ∧ SignType.sign (-(0 : ℝ)) = 0 ∧
      ¬ Tendsto (fun w => (SignType.sign (vLin 1 0 w) : ℝ)) atBot
        (𝓝 (SignType.sign (-(0 : ℝ)) : ℝ)) := by
  refine ⟨fun w => ?_, by simp, by rw [appA_display_vLin_atBot_iff]; norm_num⟩
  rw [sign_vLin_of_Δ₁_eq_zero rfl, sign_neg (by norm_num)]

/-- **Signs of limits, not limits of signs**, for the display
`sign(lim_{y₂→0} v̇_Log) = sign(Δ₁ⁱ)` with `(Δ₀, Δ₁) = (1, 0)`: `sign(v̇_Log) = 1` everywhere,
while `sign(Δ₁) = 0`. The sign of the limit is as displayed: `v̇_Log → 0` ("vanishes with it
when `Δ₁ⁱ = 0`"). -/
theorem appA_display_vLog_atTop_limit_of_sign_fails :
    (∀ w, SignType.sign (vLog 1 0 w) = 1) ∧ SignType.sign (0 : ℝ) = 0 ∧
      ¬ Tendsto (fun w => (SignType.sign (vLog 1 0 w) : ℝ)) atTop
        (𝓝 (SignType.sign (0 : ℝ) : ℝ)) := by
  refine ⟨fun w => ?_, sign_zero, by rw [appA_display_vLog_atTop_iff]; norm_num⟩
  rw [sign_vLog_of_Δ₁_eq_zero rfl, sign_pos one_pos]

/-- **Signs of limits, not limits of signs**, for the display
`sign(lim_{y₂→1} v̇_Log) = sign(Δ₀ⁱ)` with `(Δ₀, Δ₁) = (0, 1)`: `sign(v̇_Log) = 1` everywhere,
while `sign(Δ₀) = 0`. The sign of the limit is as displayed: `v̇_Log → 0`. -/
theorem appA_display_vLog_atBot_limit_of_sign_fails :
    (∀ w, SignType.sign (vLog 0 1 w) = 1) ∧ SignType.sign (0 : ℝ) = 0 ∧
      ¬ Tendsto (fun w => (SignType.sign (vLog 0 1 w) : ℝ)) atBot
        (𝓝 (SignType.sign (0 : ℝ) : ℝ)) := by
  refine ⟨fun w => ?_, sign_zero, by rw [appA_display_vLog_atBot_iff]; norm_num⟩
  rw [sign_vLog_of_Δ₀_eq_zero rfl, sign_pos one_pos]

/-- **Appendix A, Part I**: "the boundary orientations of the two flows can only agree
when `Δ₀ⁱ` and `Δ₁ⁱ` have opposite signs or both vanish; their agreement in sign, or the
vanishing of one but not the other, is Condition `𝒫_i` (8)."

With the eventual signs (`appA_sign_vLin_atTop` and siblings): the signs of `v̇_Log` and `v̇_Lin`
agree near both boundaries `y₂ → 0` and `y₂ → 1` **iff** `𝒫_i` fails, i.e. iff `Δ₀Δ₁ < 0` or
`Δ₀ = Δ₁ = 0` (`not_condP_iff`). The case "both vanish" is full indifference, where both
velocities vanish identically. -/
theorem appA_boundary_orientations_agree_iff (a : Payoffs) :
    ((∀ᶠ w in atTop, SignType.sign (vLog a.Δ₀ a.Δ₁ w) = SignType.sign (vLin a.Δ₀ a.Δ₁ w)) ∧
      (∀ᶠ w in atBot, SignType.sign (vLog a.Δ₀ a.Δ₁ w) = SignType.sign (vLin a.Δ₀ a.Δ₁ w))) ↔
      ¬ a.CondP := by
  constructor
  · rintro ⟨htop, -⟩ hP
    obtain ⟨s, hs, hw⟩ := (condP_iff_sign_opposition a).1 hP
    obtain ⟨w, hw'⟩ := htop.exists
    rw [(hw w).1, (hw w).2] at hw'
    have key : ∀ s : SignType, s ≠ 0 → s ≠ -s := by decide
    exact key s hs hw'
  · intro hP
    have hs := (not_condP_iff_sign a).1 hP
    rcases (not_condP_iff a).1 hP with hneg | ⟨h0, h1⟩
    · have h0 : a.Δ₀ ≠ 0 := fun h => by rw [h, zero_mul] at hneg; exact lt_irrefl _ hneg
      have h1 : a.Δ₁ ≠ 0 := fun h => by rw [h, mul_zero] at hneg; exact lt_irrefl _ hneg
      constructor
      · filter_upwards [appA_sign_vLog_atTop a.Δ₀ a.Δ₁, appA_sign_vLin_atTop a.Δ₀ a.Δ₁]
          with w e1 e2
        rw [e1, e2, ite_eq_right h1, ite_eq_right h0, Left.sign_neg, hs, neg_neg]
      · filter_upwards [appA_sign_vLog_atBot a.Δ₀ a.Δ₁, appA_sign_vLin_atBot a.Δ₀ a.Δ₁]
          with w e1 e2
        rw [e1, e2, ite_eq_right h0, ite_eq_right h1, Left.sign_neg, hs]
    · refine ⟨Eventually.of_forall fun w => ?_, Eventually.of_forall fun w => ?_⟩ <;>
        rw [sign_vLog_of_Δ₀_eq_zero h0, sign_vLin_of_Δ₀_eq_zero h0, h1, neg_zero]

/-- **Appendix A, Part I, global sign opposition**, pointwise form: an agent satisfies `𝒫_i`
(eq. (8)) iff its two velocities have strictly opposite signs at every interior opponent
strategy. -/
theorem condP_iff_mul_neg (a : Payoffs) :
    a.CondP ↔ ∀ w, vLog a.Δ₀ a.Δ₁ w * vLin a.Δ₀ a.Δ₁ w < 0 := by
  constructor
  · intro h w
    obtain ⟨s, hs, hw⟩ := (condP_iff_sign_opposition a).1 h
    have e := sign_mul (vLog a.Δ₀ a.Δ₁ w) (vLin a.Δ₀ a.Δ₁ w)
    rw [(hw w).1, (hw w).2] at e
    refine sign_eq_neg_one_iff.1 (e.trans ?_)
    revert hs; cases s <;> decide
  · intro h
    by_contra hP
    -- without `𝒫_i` the two signs agree near `y₂ = 0`
    obtain ⟨w, hw⟩ := ((appA_boundary_orientations_agree_iff a).2 hP).1.exists
    have e := sign_mul (vLog a.Δ₀ a.Δ₁ w) (vLin a.Δ₀ a.Δ₁ w)
    rw [sign_neg (h w), hw] at e
    have key : ∀ x : SignType, -1 ≠ x * x := by decide
    exact key _ e

/-- **Appendix A, Part I**, the same sentence with the signs of limits as printed
(`sign(-Δ₀)` against `sign(Δ₁)` at `y₂ → 0`, `sign(-Δ₁)` against `sign(Δ₀)` at `y₂ → 1`): they
agree at both ends iff `𝒫_i` fails. So the conclusion of the sentence holds both with the
displayed signs of limits and with the eventual signs. -/
theorem appA_printed_orientations_agree_iff (a : Payoffs) :
    (SignType.sign (-a.Δ₀) = SignType.sign a.Δ₁ ∧ SignType.sign (-a.Δ₁) = SignType.sign a.Δ₀) ↔
      ¬ a.CondP := by
  rw [not_condP_iff_sign, Left.sign_neg, Left.sign_neg]
  have key : ∀ x y : SignType, ((-x = y ∧ -y = x) ↔ x = -y) := by decide
  exact key _ _

/-! ## The main branch of Appendix A, Part I: `Δ₀ᴬ, Δ₁ᴬ > 0`

"On the main branch (`Δ₀ᴬΔ₁ᴬ > 0`), the positive function `-Δ₀ᴬ ln y₁ - Δ₁ᴬ ln y₂` diverges at
both endpoints of the opponent's simplex and is therefore bounded below by a positive constant:
no log-linear orbit stalls, `v` grows at least linearly, and `x₂` decays exponentially along every
orbit. Likewise `|v̇_Lin| ≥ min(Δ₀ᴬ, Δ₁ᴬ) > 0`, so linear orbits do not stall either and
`T⁺(·, φ_Lin) ⊆ F₀`."

The constant is `c = 2 ln 2 · min(Δ₀ᴬ, Δ₁ᴬ)` (`vLog_ge_of_nonneg` in `Softplus.lean`); the
divergence at both endpoints is `tendsto_vLog_atTop_of_pos`, `tendsto_vLog_atBot_of_pos`. -/

namespace NecessityStrict

section Orbits

variable {a b : ℝ → ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}

/-- Along an orbit of `v̇ = a(w)`, `ẇ = b(v)` with `a ≥ c`: `v(t) ≥ v₀ + c t` for `t ≥ 0`. -/
lemma fst_lower (hφ : IsPhaseFlow (decoupled a b) φ) {c : ℝ} (ha : ∀ w, c ≤ a w)
    (z : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) : z.1 + c * t ≤ (φ z t).1 := by
  have h := Asymp.add_mul_le_of_le_deriv (f := fun s => (φ z s).1) (f' := fun s => a (φ z s).2)
    (fun s _ => hφ.hasDerivAt_fst z s) (fun s _ => ha _) t ht
  rw [(hφ z).1, sub_zero] at h
  exact h

/-- Along an orbit of `v̇ = a(w)`, `ẇ = b(v)` with `a ≤ -c`: `v(t) ≤ v₀ - c t` for `t ≥ 0`. -/
lemma fst_upper (hφ : IsPhaseFlow (decoupled a b) φ) {c : ℝ} (ha : ∀ w, a w ≤ -c)
    (z : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) : (φ z t).1 ≤ z.1 - c * t := by
  have h := Asymp.le_add_mul_of_deriv_le (f := fun s => (φ z s).1) (f' := fun s => a (φ z s).2)
    (fun s _ => hφ.hasDerivAt_fst z s) (fun s _ => ha _) t ht
  rw [(hφ z).1, sub_zero] at h
  linarith

lemma tendsto_fst_atTop (hφ : IsPhaseFlow (decoupled a b) φ) {c : ℝ} (hc : 0 < c)
    (ha : ∀ w, c ≤ a w) (z : ℝ × ℝ) : Tendsto (fun t => (φ z t).1) atTop atTop :=
  Asymp.tendsto_atTop_of_deriv_ge (t₁ := 0) hc (fun s _ => hφ.hasDerivAt_fst z s)
    (fun _ _ => ha _)

lemma tendsto_fst_atBot (hφ : IsPhaseFlow (decoupled a b) φ) {c : ℝ} (hc : 0 < c)
    (ha : ∀ w, a w ≤ -c) (z : ℝ × ℝ) : Tendsto (fun t => (φ z t).1) atTop atBot :=
  Asymp.tendsto_atBot_of_deriv_le (t₁ := 0) hc (fun s _ => hφ.hasDerivAt_fst z s)
    (fun _ _ => ha _)

lemma tendsto_snd_atTop (hφ : IsPhaseFlow (decoupled a b) φ) {c : ℝ} (hc : 0 < c)
    (hb : ∀ v, c ≤ b v) (z : ℝ × ℝ) : Tendsto (fun t => (φ z t).2) atTop atTop :=
  Asymp.tendsto_atTop_of_deriv_ge (t₁ := 0) hc (fun s _ => hφ.hasDerivAt_snd z s)
    (fun _ _ => hb _)

lemma tendsto_snd_atBot (hφ : IsPhaseFlow (decoupled a b) φ) {c : ℝ} (hc : 0 < c)
    (hb : ∀ v, b v ≤ -c) (z : ℝ × ℝ) : Tendsto (fun t => (φ z t).2) atTop atBot :=
  Asymp.tendsto_atBot_of_deriv_le (t₁ := 0) hc (fun s _ => hφ.hasDerivAt_snd z s)
    (fun _ _ => hb _)

/-- Along an orbit of `v̇ = a(w)`, `ẇ = b(v)`: if `ẇ = b(v(t)) → +∞`, then `w → +∞`. -/
lemma tendsto_snd_atTop_of_tendsto (hφ : IsPhaseFlow (decoupled a b) φ) (z : ℝ × ℝ)
    (hb : Tendsto (fun t => b (φ z t).1) atTop atTop) :
    Tendsto (fun t => (φ z t).2) atTop atTop := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hb.eventually_ge_atTop 1)
  exact Asymp.tendsto_atTop_of_deriv_ge (t₁ := t₁) one_pos (fun s _ => hφ.hasDerivAt_snd z s) ht₁

/-- If `b(v(t)) → -∞`, then `w → -∞`. -/
lemma tendsto_snd_atBot_of_tendsto (hφ : IsPhaseFlow (decoupled a b) φ) (z : ℝ × ℝ)
    (hb : Tendsto (fun t => b (φ z t).1) atTop atBot) :
    Tendsto (fun t => (φ z t).2) atTop atBot := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hb.eventually_le_atBot (-1))
  exact Asymp.tendsto_atBot_of_deriv_le (t₁ := t₁) one_pos (fun s _ => hφ.hasDerivAt_snd z s) ht₁

/-- If `b(v(t)) → L > 0`, then `w → +∞`. -/
lemma tendsto_snd_atTop_of_tendsto_pos (hφ : IsPhaseFlow (decoupled a b) φ) (z : ℝ × ℝ) {L : ℝ}
    (hL : 0 < L) (hb : Tendsto (fun t => b (φ z t).1) atTop (𝓝 L)) :
    Tendsto (fun t => (φ z t).2) atTop atTop := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hb.eventually (lt_mem_nhds (half_lt_self hL)))
  exact Asymp.tendsto_atTop_of_deriv_ge (t₁ := t₁) (half_pos hL)
    (fun s _ => hφ.hasDerivAt_snd z s) (fun s hs => (ht₁ s hs).le)

/-- If `b(v(t)) → L < 0`, then `w → -∞`. -/
lemma tendsto_snd_atBot_of_tendsto_neg (hφ : IsPhaseFlow (decoupled a b) φ) (z : ℝ × ℝ) {L : ℝ}
    (hL : L < 0) (hb : Tendsto (fun t => b (φ z t).1) atTop (𝓝 L)) :
    Tendsto (fun t => (φ z t).2) atTop atBot := by
  have hL2 : L < L / 2 := by linarith
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds hL2))
  exact Asymp.tendsto_atBot_of_deriv_le (t₁ := t₁) (c := -(L / 2)) (by linarith)
    (fun s _ => hφ.hasDerivAt_snd z s) (fun s hs => by linarith [ht₁ s hs])

end Orbits

variable (G : Game) (h0 : 0 < G.A.Δ₀) (h1 : 0 < G.A.Δ₁) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
include h0 h1

/-- Appendix A, main branch: "`v` grows at least linearly" along every log-linear orbit:
`v(t) ≥ v₀ + c t` for `t ≥ 0`, with `c = 2 ln 2 · min(Δ₀ᴬ, Δ₁ᴬ)`. -/
theorem fst_log_lower (hLog : IsPhaseFlow G.fieldLog φLog) (z : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    z.1 + 2 * Real.log 2 * min G.A.Δ₀ G.A.Δ₁ * t ≤ (φLog z t).1 :=
  fst_lower (a := vLog G.A.Δ₀ G.A.Δ₁) (b := vLog G.B.Δ₀ G.B.Δ₁) hLog
    (vLog_ge_of_nonneg h0.le h1.le) z ht

/-- Appendix A, main branch: "no log-linear orbit stalls": `v → +∞` along every orbit. -/
theorem tendsto_fst_log (hLog : IsPhaseFlow G.fieldLog φLog) (z : ℝ × ℝ) :
    Tendsto (fun t => (φLog z t).1) atTop atTop :=
  tendsto_fst_atTop (a := vLog G.A.Δ₀ G.A.Δ₁) (b := vLog G.B.Δ₀ G.B.Δ₁) hLog
    (two_log_two_mul_min_pos h0 h1) (vLog_ge_of_nonneg h0.le h1.le) z

/-- Appendix A, main branch: "`x₂` decays exponentially along every orbit":
`x₂(t) = 1 - σ(v(t)) ≤ e^{-v₀} e^{-c t}` for `t ≥ 0`. -/
theorem one_sub_sigmoid_fst_log_le (hLog : IsPhaseFlow G.fieldLog φLog) (z : ℝ × ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    1 - Real.sigmoid (φLog z t).1 ≤
      Real.exp (-z.1) * Real.exp (-(2 * Real.log 2 * min G.A.Δ₀ G.A.Δ₁ * t)) := by
  rw [← Real.sigmoid_neg, ← Real.exp_add]
  refine (sigmoid_le_exp _).trans (Real.exp_le_exp.2 ?_)
  linarith [fst_log_lower G h0 h1 hLog z ht]

omit h0 h1 in
/-- Appendix A, main branch: along every linear orbit `v(t) ≤ v₀ - min(Δ₀ᴬ, Δ₁ᴬ) t` (this holds
in every game). -/
theorem fst_lin_upper (hLin : IsPhaseFlow G.fieldLin φLin) (z : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (φLin z t).1 ≤ z.1 - min G.A.Δ₀ G.A.Δ₁ * t :=
  fst_upper (a := vLin G.A.Δ₀ G.A.Δ₁) (b := vLin G.B.Δ₀ G.B.Δ₁) hLin
    (vLin_le_neg_min G.A.Δ₀ G.A.Δ₁) z ht

/-- Appendix A, main branch: "linear orbits do not stall either": `v → -∞`. -/
theorem tendsto_fst_lin (hLin : IsPhaseFlow G.fieldLin φLin) (z : ℝ × ℝ) :
    Tendsto (fun t => (φLin z t).1) atTop atBot :=
  tendsto_fst_atBot (a := vLin G.A.Δ₀ G.A.Δ₁) (b := vLin G.B.Δ₀ G.B.Δ₁) hLin (lt_min h0 h1)
    (vLin_le_neg_min G.A.Δ₀ G.A.Δ₁) z

/-- Appendix A, main branch: "`T⁺(·, φ_Lin) ⊆ F₀`". -/
theorem limitSet_lin_subset_faceF0 (hLin : IsPhaseFlow G.fieldLin φLin) (z : ℝ × ℝ) :
    limitSet cemb φLin atTop z ⊆ faceF0 :=
  LimitTransport.limitSet_subset_faceF0 (tendsto_fst_lin G h0 h1 hLin z)

/-- Appendix A, main branch: every forward limit point of a log-linear orbit lies on `F₁`. -/
theorem limitSet_log_subset_faceF1 (hLog : IsPhaseFlow G.fieldLog φLog) (z : ℝ × ℝ) :
    limitSet cemb φLog atTop z ⊆ faceF1 :=
  LimitTransport.limitSet_subset_faceF1 (tendsto_fst_log G h0 h1 hLog z)

/-- Appendix A, main branch, case `Δ₁ᴮ > 0`: "As `x₁ → 1` the opponent's velocity
`ẇ → -Δ₁ᴮ ln x₂` diverges with the fixed sign of `Δ₁ᴮ`, so `w → ±∞`": here `w → +∞`. -/
theorem tendsto_snd_log_of_pos (hB : 0 < G.B.Δ₁) (hLog : IsPhaseFlow G.fieldLog φLog)
    (z : ℝ × ℝ) : Tendsto (fun t => (φLog z t).2) atTop atTop :=
  tendsto_snd_atTop_of_tendsto (a := vLog G.A.Δ₀ G.A.Δ₁) (b := vLog G.B.Δ₀ G.B.Δ₁) hLog z
    ((tendsto_vLog_atTop_of_pos hB).comp (tendsto_fst_log G h0 h1 hLog z))

/-- Appendix A, main branch, case `Δ₁ᴮ < 0`: `w → -∞`. -/
theorem tendsto_snd_log_of_neg (hB : G.B.Δ₁ < 0) (hLog : IsPhaseFlow G.fieldLog φLog)
    (z : ℝ × ℝ) : Tendsto (fun t => (φLog z t).2) atTop atBot :=
  tendsto_snd_atBot_of_tendsto (a := vLog G.A.Δ₀ G.A.Δ₁) (b := vLog G.B.Δ₀ G.B.Δ₁) hLog z
    ((tendsto_vLog_atTop_of_neg hB).comp (tendsto_fst_log G h0 h1 hLog z))

/-- Appendix A, main branch, case `Δ₁ᴮ > 0`: "every log-linear orbit converges to a vertex of
`F₁`", here `(x₁, y₁) = (1, 1)`: `T⁺(z, φ_Log) = {(+∞, +∞)}`. -/
theorem limitSet_log_of_pos (hB : 0 < G.B.Δ₁) (hLog : IsPhaseFlow G.fieldLog φLog)
    (z : ℝ × ℝ) : limitSet cemb φLog atTop z = {((⊤ : EReal), (⊤ : EReal))} :=
  LimitTransport.limitSet_eq_singleton_cemb
    (EReal.tendsto_coe_nhds_top_iff.2 (tendsto_fst_log G h0 h1 hLog z))
    (EReal.tendsto_coe_nhds_top_iff.2 (tendsto_snd_log_of_pos G h0 h1 hB hLog z))

/-- Appendix A, main branch, case `Δ₁ᴮ < 0`: every log-linear orbit converges to the vertex
`(x₁, y₁) = (1, 0)`: `T⁺(z, φ_Log) = {(+∞, -∞)}`. -/
theorem limitSet_log_of_neg (hB : G.B.Δ₁ < 0) (hLog : IsPhaseFlow G.fieldLog φLog)
    (z : ℝ × ℝ) : limitSet cemb φLog atTop z = {((⊤ : EReal), (⊥ : EReal))} :=
  LimitTransport.limitSet_eq_singleton_cemb
    (EReal.tendsto_coe_nhds_top_iff.2 (tendsto_fst_log G h0 h1 hLog z))
    (EReal.tendsto_coe_nhds_bot_iff.2 (tendsto_snd_log_of_neg G h0 h1 hB hLog z))

/-- Appendix A, main branch, case `Δ₁ᴮ = 0`: "Now `|ẇ| = |Δ₀ᴮ| |ln x₁|` decays exponentially
along each orbit, `w` converges, and the orbit converges to a point `(1, y_∞) ∈ F₁` whose logit
differs from the initial one by an amount bounded independently of the initial logit `w₀`."

Precisely: `|ẇ(t)| ≤ |Δ₀ᴮ| e^{-v₀} e^{-c t}`, so `w → w_∞` with
`|w_∞ - w₀| ≤ |Δ₀ᴮ| e^{-v₀} / c`, `c = 2 ln 2 · min(Δ₀ᴬ, Δ₁ᴬ)`. The bound is uniform in the
initial logit `w₀` of the opponent (and in `v₀` bounded below), which is the uniformity the
sweep uses; it is not uniform in `v₀` (`snd_log_displacement_unbounded`). -/
theorem snd_log_converges (hB : G.B.Δ₁ = 0) (hLog : IsPhaseFlow G.fieldLog φLog)
    (z : ℝ × ℝ) : ∃ L : ℝ, Tendsto (fun t => (φLog z t).2) atTop (𝓝 L) ∧
      |L - z.2| ≤ |G.B.Δ₀| * Real.exp (-z.1) / (2 * Real.log 2 * min G.A.Δ₀ G.A.Δ₁) := by
  set c := 2 * Real.log 2 * min G.A.Δ₀ G.A.Δ₁ with hc_def
  have hc : 0 < c := two_log_two_mul_min_pos h0 h1
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun s => (φLog z s).2) (vLog G.B.Δ₀ G.B.Δ₁ (φLog z t).1) t :=
    fun t _ => IsPhaseFlow.hasDerivAt_snd (a := vLog G.A.Δ₀ G.A.Δ₁) hLog z t
  have hbound : ∀ t, 0 ≤ t → |vLog G.B.Δ₀ G.B.Δ₁ (φLog z t).1| ≤
      (|G.B.Δ₀| * Real.exp (-z.1)) * Real.exp (-c * t) := by
    intro t ht
    rw [vLog_eq_splus, hB, zero_mul, add_zero, abs_mul, abs_of_pos (splus_pos _)]
    have e1 := splus_le_exp (-(φLog z t).1)
    have e2 := fst_log_lower G h0 h1 hLog z ht
    have e3 : Real.exp (-(φLog z t).1) ≤ Real.exp (-z.1) * Real.exp (-c * t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc |G.B.Δ₀| * splus (-(φLog z t).1) ≤ |G.B.Δ₀| * Real.exp (-(φLog z t).1) :=
          mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
      _ ≤ |G.B.Δ₀| * (Real.exp (-z.1) * Real.exp (-c * t)) :=
          mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
      _ = |G.B.Δ₀| * Real.exp (-z.1) * Real.exp (-c * t) := by ring
  obtain ⟨L, hL, hLb⟩ := Asymp.tendsto_of_abs_deriv_le_exp hc hd hbound
  refine ⟨L, hL, ?_⟩
  rw [(hLog z).1, mul_zero, Real.exp_zero, mul_one] at hLb
  exact hLb

/-- Appendix A, main branch, case `Δ₁ᴮ = 0`: every log-linear orbit converges to a point
`(+∞, w_∞)` of `F₁`, with `|w_∞ - w₀| ≤ |Δ₀ᴮ| e^{-v₀} / c`. -/
theorem limitSet_log_of_zero (hB : G.B.Δ₁ = 0) (hLog : IsPhaseFlow G.fieldLog φLog)
    (z : ℝ × ℝ) : ∃ L : ℝ,
      |L - z.2| ≤ |G.B.Δ₀| * Real.exp (-z.1) / (2 * Real.log 2 * min G.A.Δ₀ G.A.Δ₁) ∧
      limitSet cemb φLog atTop z = {((⊤ : EReal), (L : EReal))} := by
  obtain ⟨L, hL, hLb⟩ := snd_log_converges G h0 h1 hB hLog z
  exact ⟨L, hLb, LimitTransport.limitSet_eq_singleton_cemb
    (EReal.tendsto_coe_nhds_top_iff.2 (tendsto_fst_log G h0 h1 hLog z)) (EReal.tendsto_coe.2 hL)⟩

end NecessityStrict

open NecessityStrict

/-- **Appendix A, Part I, main branch: the forward limit sets of `φ_Log`**. For
`Δ₀ᴬ, Δ₁ᴬ > 0`, every log-linear orbit converges in `[-∞, ∞]²` to a point of the face
`F₁ = {x₁ = 1}`: `T⁺(z, φ_Log)` is a single point of `F₁` (a vertex when `Δ₁ᴮ ≠ 0`). -/
theorem appA_limitSet_log_strict (G : Game) (h0 : 0 < G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φLog : ℝ × ℝ → ℝ → ℝ × ℝ} (hLog : IsPhaseFlow G.fieldLog φLog) (z : ℝ × ℝ) :
    ∃ p ∈ faceF1, limitSet cemb φLog atTop z = {p} := by
  rcases lt_trichotomy G.B.Δ₁ 0 with hB | hB | hB
  · exact ⟨_, rfl, limitSet_log_of_neg G h0 h1 hB hLog z⟩
  · obtain ⟨L, -, hL⟩ := limitSet_log_of_zero G h0 h1 hB hLog z
    exact ⟨_, rfl, hL⟩
  · exact ⟨_, rfl, limitSet_log_of_pos G h0 h1 hB hLog z⟩

/-- **Theorem 3.1, necessity, main branch** (Appendix A, Part I). For a game with
`Δ₀ᴬ, Δ₁ᴬ > 0` (Agent A has the strictly dominant pure Strategy 2; the normal form of the branch
`Δ₀ᴬΔ₁ᴬ > 0` of eq. (8)), the log-linear phase flow is not topologically equivalent to the linear
one in the vertex-preserving sense of Definition 3.1.

The proof follows the paper. Linear orbits have `v → -∞`, so `T⁺(·, φ_Lin) ⊆ F₀`. If `Δ₁ᴮ ≠ 0`,
every log-linear orbit converges to the vertex `(1, 1)` or `(1, 0)` of `F₁` ("vertex limit"). If
`Δ₁ᴮ = 0`, the log-linear orbit from `(0, n)` converges to `(1, σ(w_∞(n)))` with
`|w_∞(n) - n| ≤ |Δ₀ᴮ| / c`; these limit points accumulate at the vertex `(1, 1)`, which is not in
the closed face `F₀` ("sweep, with the closed face `F₀`"). -/
theorem no_equiv_strict (G : Game) (h0 : 0 < G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ) (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) : ¬ TopologicallyEquivalent cemb corners φLog φLin := by
  have hψ : ∀ z, Continuous (φLin z) := LimitTransport.continuous_of_isPhaseFlow hLin
  have hlin : ∀ z', limitSet cemb φLin atTop z' ⊆ faceF0 :=
    limitSet_lin_subset_faceF0 G h0 h1 hLin
  have hnot : ∀ p : EReal × EReal, p.1 = ⊤ → ∀ z', p ∉ limitSet cemb φLin atTop z' := by
    intro p hp z' hz'
    have h := hlin z' hz'
    simp only [faceF0, mem_ofPred_eq, hp] at h
    exact top_ne_bot h
  rcases lt_trichotomy G.B.Δ₁ 0 with hB | hB | hB
  · -- vertex limit at `(1, 0)`
    refine not_topEquiv_cemb_of_vertex_limit hψ LimitTransport.top_bot_mem_corners (z := 0) ?_
      (hnot _ rfl)
    rw [limitSet_log_of_neg G h0 h1 hB hLog 0]
    exact mem_singleton _
  · -- sweep towards `(1, 1)`, with the closed face `F₀`
    choose L hL hLb using fun n : ℕ => snd_log_converges G h0 h1 hB hLog ((0 : ℝ), (n : ℝ))
    set B := |G.B.Δ₀| * Real.exp (-(0 : ℝ)) / (2 * Real.log 2 * min G.A.Δ₀ G.A.Δ₁)
    refine not_topEquiv_cemb_of_sweep hψ LimitTransport.isClosed_faceF0 hlin
      LimitTransport.top_top_mem_corners (by simp [faceF0]) ?_
    refine LimitTransport.mem_closure_of_seq_limitSet
      (fun n => ((⊤ : EReal), ((L n : ℝ) : EReal))) (fun n => ((0 : ℝ), (n : ℝ)))
      (fun n => LimitTransport.mem_limitSet_cemb
        (EReal.tendsto_coe_nhds_top_iff.2 (tendsto_fst_log G h0 h1 hLog _))
        (EReal.tendsto_coe.2 (hL n)))
      (fun n => LimitTransport.faceF1_subset_boundary rfl) ?_
    refine tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe_nhds_top_iff.2 ?_)
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right atTop (-B) tendsto_natCast_atTop_atTop)
    have := (abs_le.1 (hLb n)).1
    change -B ≤ L n - (n : ℝ) at this
    linarith
  · -- vertex limit at `(1, 1)`
    refine not_topEquiv_cemb_of_vertex_limit hψ LimitTransport.top_top_mem_corners (z := 0) ?_
      (hnot _ rfl)
    rw [limitSet_log_of_pos G h0 h1 hB hLog 0]
    exact mem_singleton _

/-! ## The main branch with the roles of the two flows exchanged

Definition 3.1 defines "`(𝓜, 𝒳_Log)` is topologically equivalent to `(𝓜, 𝒳_Lin)`"; it is
directional, and the relation is not symmetric in general
(`Symmetry.definition_3_1_not_symmetric`). Theorem 3.1 is stated in the direction of the
definition; on the main branch both directions fail. The
same two mechanisms apply with the roles exchanged: along linear orbits `v → -∞` and
`ẇ_Lin = v̇_Lin(Δ₀ᴮ, Δ₁ᴮ; v) → -Δ₁ᴮ`. -/

namespace NecessityStrict

variable (G : Game) (h0 : 0 < G.A.Δ₀) (h1 : 0 < G.A.Δ₁) {φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
include h0 h1

/-- Main branch, linear flow, `Δ₁ᴮ > 0`: `ẇ → -Δ₁ᴮ < 0`, so `w → -∞`. -/
theorem tendsto_snd_lin_of_pos (hB : 0 < G.B.Δ₁) (hLin : IsPhaseFlow G.fieldLin φLin)
    (z : ℝ × ℝ) : Tendsto (fun t => (φLin z t).2) atTop atBot :=
  tendsto_snd_atBot_of_tendsto_neg (a := vLin G.A.Δ₀ G.A.Δ₁) (b := vLin G.B.Δ₀ G.B.Δ₁) hLin z
    (neg_neg_of_pos hB)
    ((Reduction.tendsto_vLin_atBot G.B.Δ₀ G.B.Δ₁).comp (tendsto_fst_lin G h0 h1 hLin z))

/-- Main branch, linear flow, `Δ₁ᴮ < 0`: `ẇ → -Δ₁ᴮ > 0`, so `w → +∞`. -/
theorem tendsto_snd_lin_of_neg (hB : G.B.Δ₁ < 0) (hLin : IsPhaseFlow G.fieldLin φLin)
    (z : ℝ × ℝ) : Tendsto (fun t => (φLin z t).2) atTop atTop :=
  tendsto_snd_atTop_of_tendsto_pos (a := vLin G.A.Δ₀ G.A.Δ₁) (b := vLin G.B.Δ₀ G.B.Δ₁) hLin z
    (neg_pos.2 hB)
    ((Reduction.tendsto_vLin_atBot G.B.Δ₀ G.B.Δ₁).comp (tendsto_fst_lin G h0 h1 hLin z))

/-- Main branch, linear flow, `Δ₁ᴮ = 0`: `|ẇ| = |Δ₀ᴮ| x₁ ≤ |Δ₀ᴮ| e^{v₀} e^{-m t}` with
`m = min(Δ₀ᴬ, Δ₁ᴬ)`, so `w → w_∞` with `|w_∞ - w₀| ≤ |Δ₀ᴮ| e^{v₀} / m`. -/
theorem snd_lin_converges (hB : G.B.Δ₁ = 0) (hLin : IsPhaseFlow G.fieldLin φLin)
    (z : ℝ × ℝ) : ∃ L : ℝ, Tendsto (fun t => (φLin z t).2) atTop (𝓝 L) ∧
      |L - z.2| ≤ |G.B.Δ₀| * Real.exp z.1 / min G.A.Δ₀ G.A.Δ₁ := by
  set m := min G.A.Δ₀ G.A.Δ₁ with hm_def
  have hm : 0 < m := lt_min h0 h1
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun s => (φLin z s).2) (vLin G.B.Δ₀ G.B.Δ₁ (φLin z t).1) t :=
    fun t _ => IsPhaseFlow.hasDerivAt_snd (a := vLin G.A.Δ₀ G.A.Δ₁) hLin z t
  have hbound : ∀ t, 0 ≤ t → |vLin G.B.Δ₀ G.B.Δ₁ (φLin z t).1| ≤
      (|G.B.Δ₀| * Real.exp z.1) * Real.exp (-m * t) := by
    intro t ht
    have e0 : vLin G.B.Δ₀ G.B.Δ₁ (φLin z t).1 = -G.B.Δ₀ * Real.sigmoid (φLin z t).1 := by
      simp only [vLin, hB]; ring
    rw [e0, abs_mul, abs_neg, abs_of_pos (Real.sigmoid_pos _)]
    have e1 := sigmoid_le_exp (φLin z t).1
    have e2 := fst_lin_upper G hLin z ht
    have e3 : Real.exp (φLin z t).1 ≤ Real.exp z.1 * Real.exp (-m * t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc |G.B.Δ₀| * Real.sigmoid (φLin z t).1 ≤ |G.B.Δ₀| * Real.exp (φLin z t).1 :=
          mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
      _ ≤ |G.B.Δ₀| * (Real.exp z.1 * Real.exp (-m * t)) :=
          mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
      _ = |G.B.Δ₀| * Real.exp z.1 * Real.exp (-m * t) := by ring
  obtain ⟨L, hL, hLb⟩ := Asymp.tendsto_of_abs_deriv_le_exp hm hd hbound
  refine ⟨L, hL, ?_⟩
  rw [(hLin z).1, mul_zero, Real.exp_zero, mul_one] at hLb
  exact hLb

/-- Main branch, linear flow, `Δ₁ᴮ > 0`: every linear orbit converges to the vertex
`(x₁, y₁) = (0, 0)`: `T⁺(z, φ_Lin) = {(-∞, -∞)}`. -/
theorem limitSet_lin_of_pos (hB : 0 < G.B.Δ₁) (hLin : IsPhaseFlow G.fieldLin φLin)
    (z : ℝ × ℝ) : limitSet cemb φLin atTop z = {((⊥ : EReal), (⊥ : EReal))} :=
  LimitTransport.limitSet_eq_singleton_cemb
    (EReal.tendsto_coe_nhds_bot_iff.2 (tendsto_fst_lin G h0 h1 hLin z))
    (EReal.tendsto_coe_nhds_bot_iff.2 (tendsto_snd_lin_of_pos G h0 h1 hB hLin z))

/-- Main branch, linear flow, `Δ₁ᴮ < 0`: every linear orbit converges to the vertex
`(x₁, y₁) = (0, 1)`: `T⁺(z, φ_Lin) = {(-∞, +∞)}`. -/
theorem limitSet_lin_of_neg (hB : G.B.Δ₁ < 0) (hLin : IsPhaseFlow G.fieldLin φLin)
    (z : ℝ × ℝ) : limitSet cemb φLin atTop z = {((⊥ : EReal), (⊤ : EReal))} :=
  LimitTransport.limitSet_eq_singleton_cemb
    (EReal.tendsto_coe_nhds_bot_iff.2 (tendsto_fst_lin G h0 h1 hLin z))
    (EReal.tendsto_coe_nhds_top_iff.2 (tendsto_snd_lin_of_neg G h0 h1 hB hLin z))

/-- Main branch, linear flow, `Δ₁ᴮ = 0`: every linear orbit converges to a point `(-∞, w_∞)` of
`F₀`. -/
theorem limitSet_lin_of_zero (hB : G.B.Δ₁ = 0) (hLin : IsPhaseFlow G.fieldLin φLin)
    (z : ℝ × ℝ) : ∃ L : ℝ, |L - z.2| ≤ |G.B.Δ₀| * Real.exp z.1 / min G.A.Δ₀ G.A.Δ₁ ∧
      limitSet cemb φLin atTop z = {((⊥ : EReal), (L : EReal))} := by
  obtain ⟨L, hL, hLb⟩ := snd_lin_converges G h0 h1 hB hLin z
  exact ⟨L, hLb, LimitTransport.limitSet_eq_singleton_cemb
    (EReal.tendsto_coe_nhds_bot_iff.2 (tendsto_fst_lin G h0 h1 hLin z)) (EReal.tendsto_coe.2 hL)⟩

end NecessityStrict

/-! DEVIATION (stronger conclusion): the paper states `T⁺(·, φ_Lin) ⊆ F₀`
(`NecessityStrict.limitSet_lin_subset_faceF0`); here every `T⁺(z, φ_Lin)` is a single point of
`F₀`. -/

/-- **Appendix A, Part I, main branch: the forward limit sets of `φ_Lin`** ("`T⁺(·, φ_Lin)
⊆ F₀`", sharpened). For `Δ₀ᴬ, Δ₁ᴬ > 0`, every linear orbit converges in `[-∞, ∞]²` to a point of
the face `F₀ = {x₁ = 0}` (a vertex when `Δ₁ᴮ ≠ 0`). -/
theorem appA_limitSet_lin_strict (G : Game) (h0 : 0 < G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φLin : ℝ × ℝ → ℝ → ℝ × ℝ} (hLin : IsPhaseFlow G.fieldLin φLin) (z : ℝ × ℝ) :
    ∃ p ∈ faceF0, limitSet cemb φLin atTop z = {p} := by
  rcases lt_trichotomy G.B.Δ₁ 0 with hB | hB | hB
  · exact ⟨_, rfl, limitSet_lin_of_neg G h0 h1 hB hLin z⟩
  · obtain ⟨L, -, hL⟩ := limitSet_lin_of_zero G h0 h1 hB hLin z
    exact ⟨_, rfl, hL⟩
  · exact ⟨_, rfl, limitSet_lin_of_pos G h0 h1 hB hLin z⟩

/-! Definition 3.1 and Lemma A.1 are stated from `(𝓜, 𝒳_Log)` to `(𝓜, 𝒳_Lin)` only;
`no_equiv_strict_rev` is the statement with the roles exchanged, which the paper does not state
separately. -/

/-- **Theorem 3.1, necessity, main branch, the reverse direction of Definition 3.1.** For a game
with `Δ₀ᴬ, Δ₁ᴬ > 0`, the linear phase flow is not topologically equivalent to the log-linear one
either (Definition 3.1 with the roles of `φ_Log` and `φ_Lin` exchanged).

Proof: log-linear orbits have `v → +∞`, so `T⁺(·, φ_Log) ⊆ F₁`. If `Δ₁ᴮ ≠ 0`, every linear orbit
converges to the vertex `(0, 0)` or `(0, 1)` of `F₀` (vertex limit). If `Δ₁ᴮ = 0`, the linear orbit
from `(0, n)` converges to `(0, σ(w_∞(n)))` with `|w_∞(n) - n| ≤ |Δ₀ᴮ| / min(Δ₀ᴬ, Δ₁ᴬ)`; these
limit points accumulate at the vertex `(0, 1)`, which is not in the closed face `F₁` (sweep). -/
theorem no_equiv_strict_rev (G : Game) (h0 : 0 < G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ) (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) : ¬ TopologicallyEquivalent cemb corners φLin φLog := by
  have hψ : ∀ z, Continuous (φLog z) := LimitTransport.continuous_of_isPhaseFlow hLog
  have hlog : ∀ z', limitSet cemb φLog atTop z' ⊆ faceF1 :=
    limitSet_log_subset_faceF1 G h0 h1 hLog
  have hnot : ∀ p : EReal × EReal, p.1 = ⊥ → ∀ z', p ∉ limitSet cemb φLog atTop z' := by
    intro p hp z' hz'
    have h := hlog z' hz'
    simp only [faceF1, mem_ofPred_eq, hp] at h
    exact bot_ne_top h
  rcases lt_trichotomy G.B.Δ₁ 0 with hB | hB | hB
  · -- vertex limit at `(0, 1)`
    refine not_topEquiv_cemb_of_vertex_limit hψ LimitTransport.bot_top_mem_corners (z := 0) ?_
      (hnot _ rfl)
    rw [limitSet_lin_of_neg G h0 h1 hB hLin 0]
    exact mem_singleton _
  · -- sweep towards `(0, 1)`, with the closed face `F₁`
    choose L hL hLb using fun n : ℕ => snd_lin_converges G h0 h1 hB hLin ((0 : ℝ), (n : ℝ))
    set B := |G.B.Δ₀| * Real.exp (0 : ℝ) / min G.A.Δ₀ G.A.Δ₁
    refine not_topEquiv_cemb_of_sweep hψ LimitTransport.isClosed_faceF1 hlog
      LimitTransport.bot_top_mem_corners (by simp [faceF1]) ?_
    refine LimitTransport.mem_closure_of_seq_limitSet
      (fun n => ((⊥ : EReal), ((L n : ℝ) : EReal))) (fun n => ((0 : ℝ), (n : ℝ)))
      (fun n => LimitTransport.mem_limitSet_cemb
        (EReal.tendsto_coe_nhds_bot_iff.2 (tendsto_fst_lin G h0 h1 hLin _))
        (EReal.tendsto_coe.2 (hL n)))
      (fun n => LimitTransport.faceF0_subset_boundary rfl) ?_
    refine tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe_nhds_top_iff.2 ?_)
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right atTop (-B) tendsto_natCast_atTop_atTop)
    have := (abs_le.1 (hLb n)).1
    change -B ≤ L n - (n : ℝ) at this
    linarith
  · -- vertex limit at `(0, 0)`
    refine not_topEquiv_cemb_of_vertex_limit hψ LimitTransport.bot_bot_mem_corners (z := 0) ?_
      (hnot _ rfl)
    rw [limitSet_lin_of_pos G h0 h1 hB hLin 0]
    exact mem_singleton _

/-- The reduction of `Symmetry.lean` (`not_equiv_of_normalForms`, Appendix A, Part I:
"Relabelling strategies or agents as necessary, ...") for the reverse direction of
Definition 3.1: if no equivalence from `φ_Lin` to `φ_Log` exists in the two normal forms
`Δ₀ᴬ, Δ₁ᴬ > 0` (`hstrict`, e.g. `no_equiv_strict_rev`) and `Δ₀ᴬ = 0 < Δ₁ᴬ` (`hhalf`), then none
exists for any game in `𝒟`. -/
theorem not_equiv_rev_of_normalForms
    (hstrict : ∀ G : Game, 0 < G.A.Δ₀ → 0 < G.A.Δ₁ → ∀ φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ,
      IsPhaseFlow G.fieldLog φLog → IsPhaseFlow G.fieldLin φLin →
      ¬ TopologicallyEquivalent cemb corners φLin φLog)
    (hhalf : ∀ G : Game, G.A.Δ₀ = 0 → 0 < G.A.Δ₁ → ∀ φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ,
      IsPhaseFlow G.fieldLog φLog → IsPhaseFlow G.fieldLin φLin →
      ¬ TopologicallyEquivalent cemb corners φLin φLog)
    (G : Game) (hG : G.InD) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLin φLog := by
  let NE : Game → Prop := fun G => ∀ φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ,
    IsPhaseFlow G.fieldLog φLog → IsPhaseFlow G.fieldLin φLin →
      ¬ TopologicallyEquivalent cemb corners φLin φLog
  have exA : ∀ G : Game, NE G.exchangeAgents → NE G := fun _ h _ _ hLog hLin hE =>
    h _ _ (isPhaseFlow_exchangeAgents_log hLog) (isPhaseFlow_exchangeAgents_lin hLin)
      ((topologicallyEquivalent_swapVW_iff _ _).1 hE)
  have relA : ∀ G : Game, NE G.relabelA → NE G := fun _ h _ _ hLog hLin hE =>
    h _ _ (isPhaseFlow_relabelA_log hLog) (isPhaseFlow_relabelA_lin hLin)
      ((topologicallyEquivalent_negV_iff _ _).1 hE)
  have relB : ∀ G : Game, NE G.relabelB → NE G := fun _ h _ _ hLog hLin hE =>
    h _ _ (isPhaseFlow_relabelB_log hLog) (isPhaseFlow_relabelB_lin hLin)
      ((topologicallyEquivalent_negW_iff _ _).1 hE)
  have half : ∀ G : Game, G.A.Δ₀ = 0 → G.A.Δ₁ ≠ 0 → NE G := by
    intro G h0 h1
    rcases h1.lt_or_gt with h1 | h1
    · exact relA G (hhalf G.relabelA (by simp [Game.relabelA, h0])
        (by simp only [Game.relabelA, Payoffs.Δ₁_exchangeRows]; linarith))
    · exact hhalf G h0 h1
  have key : ∀ G : Game, G.A.CondP → NE G := by
    intro G hA
    rcases (condP_iff_cases G.A).1 hA with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact hstrict G h0 h1
    · exact relA G (hstrict G.relabelA
        (by simp only [Game.relabelA, Payoffs.Δ₀_exchangeRows]; linarith)
        (by simp only [Game.relabelA, Payoffs.Δ₁_exchangeRows]; linarith))
    · exact half G h0 h1
    · exact relB G (half G.relabelB (by simp [Game.relabelB, h1])
        (by simp only [Game.relabelB, Payoffs.Δ₁_exchangeCols]; exact h0))
  rcases hG with hA | hB
  · exact key G hA φLog φLin hLog hLin
  · exact exA G (key G.exchangeAgents hB) φLog φLin hLog hLin

/-! ## "Bounded independently of the initial logit": what uniformity holds

In the case `Δ₁ᴮ = 0` the paper says that the orbit "converges to a point `(1, y_∞) ∈ F₁` whose
logit differs from the initial one by an amount bounded independently of the initial logit
`w₀`. Letting the initial logit diverge, the limit points accumulate at a vertex of `F₁`".
`snd_log_converges` gives the bound `|w_∞ - w₀| ≤ |Δ₀ᴮ| e^{-v₀} / c`: uniform in the initial
logit `w₀` of the opponent, and in `v₀` bounded below. That is all the sweep needs (the proof
of `no_equiv_strict` starts every orbit at `v₀ = 0`). The bound is not uniform over all initial
states: when `Δ₀ᴮ > 0`, orbits started far to the left (`v₀ ≪ 0`) displace `w` by arbitrarily
large amounts. -/

namespace NecessityStrict

/-- On the main branch with `Δ₁ᴮ = 0 < Δ₀ᴮ`, the displacement `w_∞ - w₀` of the opponent's
log-odds along log-linear orbits is unbounded over the initial states: for every `D` there is an
orbit, starting at `(v₀, w₀) = (-N, 0)` for a large `N`, along which `w` converges to some `w_∞`
(`snd_log_converges`) and every such limit satisfies `w_∞ - w₀ > D`. -/
theorem snd_log_displacement_unbounded (G : Game) (h0 : 0 < G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB : G.B.Δ₁ = 0) (hB0 : 0 < G.B.Δ₀) {φLog : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (D : ℝ) :
    ∃ z : ℝ × ℝ, (∃ L : ℝ, Tendsto (fun t => (φLog z t).2) atTop (𝓝 L)) ∧
      ∀ L : ℝ, Tendsto (fun t => (φLog z t).2) atTop (𝓝 L) → D < L - z.2 := by
  set D' := max D 0 with hD'
  have hD'0 : 0 ≤ D' := le_max_right _ _
  set K := |G.A.Δ₀| + |G.A.Δ₁| with hK_def
  have hK : 0 < K := by have := abs_pos.2 h0.ne'; positivity
  set M := K * (D' + Real.log 2) with hM_def
  have hM : 0 < M := mul_pos hK (by linarith [Real.log_pos one_lt_two])
  set β := G.B.Δ₀ with hβ
  set N := max 1 (4 * M * (D' + 1) / β) with hN_def
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN3 : 4 * M * (D' + 1) ≤ β * N := by
    have := le_max_right 1 (4 * M * (D' + 1) / β)
    rw [← hN_def, div_le_iff₀ hB0] at this
    linarith
  set z : ℝ × ℝ := (-N, 0) with hz
  refine ⟨z, ⟨_, (snd_log_converges G h0 h1 hB hLog z).choose_spec.1⟩, fun L hL => ?_⟩
  by_contra hcon
  have hLD : L ≤ D' := by
    have : L - z.2 ≤ D := not_lt.1 hcon
    simp only [hz, sub_zero] at this
    linarith [le_max_left D 0]
  set v : ℝ → ℝ := fun t => (φLog z t).1 with hv
  set w : ℝ → ℝ := fun t => (φLog z t).2 with hw
  have hv0 : v 0 = -N := by show (φLog z 0).1 = -N; rw [(hLog z).1]
  have hw0 : w 0 = 0 := by show (φLog z 0).2 = 0; rw [(hLog z).1]
  have hvd : ∀ t, HasDerivAt v (vLog G.A.Δ₀ G.A.Δ₁ (w t)) t := fun t =>
    IsPhaseFlow.hasDerivAt_fst (b := vLog G.B.Δ₀ G.B.Δ₁) hLog z t
  have hwd : ∀ t, HasDerivAt w (vLog G.B.Δ₀ G.B.Δ₁ (v t)) t := fun t =>
    IsPhaseFlow.hasDerivAt_snd (a := vLog G.A.Δ₀ G.A.Δ₁) hLog z t
  have hwB : ∀ u, vLog G.B.Δ₀ G.B.Δ₁ u = β * splus (-u) := fun u => by
    rw [vLog_eq_splus, hB, zero_mul, add_zero]
  -- `w` increases to its limit `L ≤ D'`, so `|w| ≤ D'` on `[0, ∞)`
  have hmono : MonotoneOn w (Ici 0) := Asymp.monotoneOn_Ici_of_deriv_nonneg
    (fun t _ => hwd t) (fun t _ => by rw [hwB]; exact (mul_pos hB0 (splus_pos _)).le)
  have hle : ∀ t, 0 ≤ t → w t ≤ L := Asymp.le_lim_of_monotoneOn hmono hL
  have hwabs : ∀ t, 0 ≤ t → |w t| ≤ D' := by
    intro t ht
    have hge : w 0 ≤ w t := hmono self_mem_Ici ht ht
    rw [abs_of_nonneg (by linarith)]
    linarith [hle t ht]
  -- hence `v̇ ≤ M` on `[0, ∞)` and `v(t) ≤ -N + M t`
  have hvdle : ∀ t, 0 ≤ t → vLog G.A.Δ₀ G.A.Δ₁ (w t) ≤ M := by
    intro t ht
    calc vLog G.A.Δ₀ G.A.Δ₁ (w t) ≤ |vLog G.A.Δ₀ G.A.Δ₁ (w t)| := le_abs_self _
      _ ≤ K * (|w t| + Real.log 2) := abs_vLog_le _ _ _
      _ ≤ M := mul_le_mul_of_nonneg_left (by linarith [hwabs t ht]) hK.le
  have hvup : ∀ t, 0 ≤ t → v t ≤ -N + M * t := by
    intro t ht
    have h := Asymp.le_add_mul_of_deriv_le (f := v) (f' := fun s => vLog G.A.Δ₀ G.A.Δ₁ (w s))
      (fun s _ => hvd s) hvdle t ht
    rw [hv0, sub_zero] at h
    exact h
  -- on `[0, T]`, `T = N/(2M)`: `v ≤ -N/2`, so `ẇ ≥ β N/2`
  set T := N / (2 * M) with hT_def
  have hT : 0 ≤ T := div_nonneg (by linarith) (by linarith)
  have hMT : M * T = N / 2 := by rw [hT_def]; field_simp
  have hwd_lower : ∀ t ∈ Icc 0 T, β * (N / 2) ≤ vLog G.B.Δ₀ G.B.Δ₁ (v t) := by
    intro t ht
    rw [hwB]
    have e1 : v t ≤ -N / 2 := by
      have := hvup t ht.1
      have : M * t ≤ M * T := mul_le_mul_of_nonneg_left ht.2 hM.le
      linarith
    have e2 : N / 2 ≤ splus (-(v t)) := by linarith [lt_splus (-(v t))]
    exact mul_le_mul_of_nonneg_left e2 hB0.le
  have hg : MonotoneOn (fun t => w t - β * (N / 2) * t) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun t => vLog G.B.Δ₀ G.B.Δ₁ (v t) - β * (N / 2)) ?_ ?_ ?_
    · exact fun t _ => ((hwd t).continuousAt.sub (continuousAt_const.mul
        continuousAt_id)).continuousWithinAt
    · intro t _
      have := (hwd t).sub ((hasDerivAt_id t).const_mul (β * (N / 2)))
      simp only [mul_one] at this
      exact this.hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      linarith [hwd_lower t (Ioo_subset_Icc_self ht)]
  have hwT : β * (N / 2) * T ≤ w T := by
    have := hg ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    simp only [hw0, mul_zero, sub_zero] at this
    linarith
  -- `β (N/2) T = β N² / (4M) ≥ D' + 1`
  have hkey : D' + 1 ≤ β * (N / 2) * T := by
    have e : β * (N / 2) * T = β * N * N / (4 * M) := by rw [hT_def]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    have hβN : 0 ≤ β * N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hN1 hβN]
  linarith [hle T hT]

/-- On the main branch with `Δ₁ᴮ = 0 < Δ₀ᴮ`, no bound on `|w_∞ - w₀|` holds uniformly over all
initial states `(v₀, w₀)`. -/
theorem not_uniform_snd_log_displacement (G : Game) (h0 : 0 < G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB : G.B.Δ₁ = 0) (hB0 : 0 < G.B.Δ₀) {φLog : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) :
    ¬ ∃ C : ℝ, ∀ z : ℝ × ℝ, ∀ L : ℝ, Tendsto (fun t => (φLog z t).2) atTop (𝓝 L) →
      |L - z.2| ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨z, ⟨L, hL⟩, hz⟩ := snd_log_displacement_unbounded G h0 h1 hB hB0 hLog C
  linarith [hz L hL, le_abs_self (L - z.2), hC z L hL]

/-- Non-vacuity of the statements about interior trajectories in the simplex: for every game and
every interior initial state there is an interior trajectory of the log-linear dynamics eq. (3),
eq. (5), defined for all real times (the image of an orbit of the log-linear phase flow under
`v ↦ (σ(v), 1 - σ(v))`). -/
theorem exists_isLogSolution (G : Game) (z : ℝ × ℝ) : ∃ x y : ℝ → Fin 2 → ℝ,
    IsLogSolution G.A.toMatrix G.B.toMatrix univ x y ∧ x 0 = LogOdds.sig z.1 ∧
      y 0 = LogOdds.sig z.2 := by
  obtain ⟨φ, hφ, -⟩ := G.existsUnique_phaseFlow_log
  refine ⟨fun t => LogOdds.sig (φ z t).1, fun t => LogOdds.sig (φ z t).2, ?_, by
    simp [(hφ z).1], by simp [(hφ z).1]⟩
  rw [Reduction.isLogSolution_sig_iff]
  exact fun t _ => ⟨(IsPhaseFlow.hasDerivAt_fst (b := vLog G.B.Δ₀ G.B.Δ₁) hφ z t).hasDerivWithinAt,
    (IsPhaseFlow.hasDerivAt_snd (a := vLog G.A.Δ₀ G.A.Δ₁) hφ z t).hasDerivWithinAt⟩

/-- Non-vacuity, linear model: interior trajectories of eq. (3), eq. (4) on all of `ℝ` exist from
every interior initial state. -/
theorem exists_isLinSolution (G : Game) (z : ℝ × ℝ) : ∃ x y : ℝ → Fin 2 → ℝ,
    IsLinSolution G.A.toMatrix G.B.toMatrix univ x y ∧ x 0 = LogOdds.sig z.1 ∧
      y 0 = LogOdds.sig z.2 := by
  obtain ⟨φ, hφ, -⟩ := G.existsUnique_phaseFlow_lin
  refine ⟨fun t => LogOdds.sig (φ z t).1, fun t => LogOdds.sig (φ z t).2, ?_, by
    simp [(hφ z).1], by simp [(hφ z).1]⟩
  rw [Reduction.isLinSolution_sig_iff]
  exact fun t _ => ⟨(IsPhaseFlow.hasDerivAt_fst (b := vLin G.B.Δ₀ G.B.Δ₁) hφ z t).hasDerivWithinAt,
    (IsPhaseFlow.hasDerivAt_snd (a := vLin G.A.Δ₀ G.A.Δ₁) hφ z t).hasDerivWithinAt⟩

end NecessityStrict

end DominanceInversion

import DominanceInversion.Hamiltonian

/-!
# The Hessian of the Hamiltonian and the linearisation at rest points (Section 3.4)

In log-odds coordinates `(v, w)`, `x₁ = σ(v)`, `y₁ = σ(w)`. `Hessian.muHat a z = μ + η s̃'(z)` is
the effective interaction curvature of Section 3.4, evaluated at an arbitrary point `z` (the
paper evaluates it at a rest point).

* `muHat_eq_half`, `hasDerivAt_vLog_muHat`: "`μ̂_A = ½(Δ₁ᴬ y₁* - Δ₀ᴬ y₂*)`", `g_A'' = 2μ̂_A`.
* `Game.hasFDerivAt_hamLog`, `Game.hessian_hamLog`, `Game.hessian_hamLog_partials`: "The Hessian
  of `H` ... is the diagonal matrix `diag(-2μ̂_B, 2μ̂_A)`" (at every point).
* `muHat_terms_pos_of_coord`, `muHat_terms_neg_of_anti`, `sign_muHat_of_E`,
  `Hessian.of_not_condP`, `sign_muHat_of_not_condP`: the sign of `μ̂` on `ℰ`;
  `muHat_mul_pos_of_matching`, `muHat_mul_neg_of_mixed`, `muHat_mul_ne_zero_of_E`.
* `Hessian.quadForm_indefinite`, `Hessian.quadForm_definite`: the first two bullets (the
  signature of the Hessian), as algebra; tied to `H`: `Hessian.hessForm` (the second-order form
  of `H`, from the derivative of its gradient), `Hessian.hessForm_eq`,
  `Game.hessForm_hamLog_indefinite`, `Game.hessForm_hamLog_definite`, and in terms of the agents'
  types `Game.hessForm_hamLog_types` (matching types: indefinite; mixed types: definite).
* `negEntropy_neg`, `fully_indifferent_of_singular`, `entropy_condition_of_singular`,
  `entropy_condition_not_required`, `Game.singular_hessian_at_rest`,
  `Game.rest_line_of_indifferent`: the third bullet.
* `Payoffs.condP_of_equal`, `vLog_ne_zero_of_equal`, `Game.no_rest_of_equal`: "Games with
  non-zero equal incentives (`Δ₀ = Δ₁ ≠ 0`) satisfy condition `𝒫_i` (8) and have no interior fixed
  point".
* `Game.jacobian_fieldLog_muHat`, `jacobian_eq_symplectic_mul_hessian`,
  `Hessian.charpoly_offDiag`, `Hessian.hasEigenvalue_offDiag_iff`, `Hessian.eigen_saddle`,
  `Hessian.eigen_centre`, `Hessian.eigen_re_or_im_zero`, `Game.rest_point_linearisation_trichotomy`:
  "interior rest points can only be centres or saddles" (Conclusion), for the linearisation.
* `Hessian.degenerate_rest_points`: the Conclusion's exception, "except in games with a fully
  indifferent agent, whose interior rest points are not isolated" (a line of rest points with
  nilpotent Jacobian).

Auxiliary definitions and lemmas are in the namespace `Hessian`.
-/

open Set Filter Topology Polynomial

namespace DominanceInversion

namespace Hessian

/-- Section 3.4: the *effective interaction curvature* `μ̂ = μ + η s̃'(z)`, `s̃'(z) = y₂ - y₁`,
at the point `z` of the opponent's log-odds. -/
noncomputable def muHat (a : Payoffs) (z : ℝ) : ℝ :=
  a.μ + a.η * ((1 - Real.sigmoid z) - Real.sigmoid z)

/-- A coordination-type agent: `Δ₀ < 0 < Δ₁` (Section 3.4). -/
def IsCoord (a : Payoffs) : Prop := a.Δ₀ < 0 ∧ 0 < a.Δ₁

/-- An anti-coordination agent: `Δ₀ > 0 > Δ₁` (Section 3.4). -/
def IsAnti (a : Payoffs) : Prop := 0 < a.Δ₀ ∧ a.Δ₁ < 0

end Hessian

open Hessian Hamiltonian

/-! ## The effective curvature and the Hessian -/

/-- Section 3.4: "substituting (10) gives `μ̂_A = ½(Δ₁ᴬ y₁* - Δ₀ᴬ y₂*)`" (at every point). -/
theorem muHat_eq_half (a : Payoffs) (z : ℝ) :
    muHat a z = (a.Δ₁ * Real.sigmoid z - a.Δ₀ * (1 - Real.sigmoid z)) / 2 := by
  unfold muHat Payoffs.μ Payoffs.η; ring

/-- Section 3.4: `g_A''(w) = 2μ̂_A(w)`, the derivative of `v̇_Log = g_A'`. -/
theorem hasDerivAt_vLog_muHat (a : Payoffs) (z : ℝ) :
    HasDerivAt (vLog a.Δ₀ a.Δ₁) (2 * muHat a z) z := by
  have h := hasDerivAt_vLog a.Δ₀ a.Δ₁ z
  rw [muHat_eq_half]
  exact h.congr_deriv (by ring)

namespace Hessian

/-- The gradient of `H` at `z` as a linear form: `(dv, dw) ↦ (∂H/∂v) dv + (∂H/∂w) dw` with
`∂H/∂v = -ẇ`, `∂H/∂w = v̇`. -/
noncomputable def gradH (G : Game) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (-(G.fieldLog z).2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (G.fieldLog z).1 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The coefficient vector `(∂H/∂v, ∂H/∂w) = (-ẇ, v̇)` of the gradient. -/
noncomputable def gradVec (G : Game) (z : ℝ × ℝ) : ℝ × ℝ := (-(G.fieldLog z).2, (G.fieldLog z).1)

/-- The diagonal linear map `(dv, dw) ↦ (p dv, q dw)`. -/
noncomputable def diagCLM (p q : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (q • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `gradVec G z` is the coefficient vector of the linear form `gradH G z`. -/
lemma gradH_apply (G : Game) (z x : ℝ × ℝ) :
    gradH G z x = (gradVec G z).1 * x.1 + (gradVec G z).2 * x.2 := by
  simp [gradH, gradVec]

lemma toMatrix_diagCLM (p q : ℝ) :
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (diagCLM p q).toLinearMap = !![p, 0; 0, q] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, diagCLM]

end Hessian

/-- Section 3.4: `H` is differentiable on the log-odds plane with gradient
`(∂H/∂v, ∂H/∂w) = (-ẇ, v̇)` (the canonical equations of Proposition 3.3 as a Fréchet
derivative). -/
theorem Game.hasFDerivAt_hamLog (G : Game) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => G.hamLog z.1 z.2) (gradH G z) z := by
  have h1 := (hasDerivAt_gPot G.A z.2).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have h2 := (hasDerivAt_gPot G.B z.1).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have h := h1.sub h2
  have e : (fun z : ℝ × ℝ => G.hamLog z.1 z.2) =
      fun x => (gPot G.A ∘ Prod.snd) x - (gPot G.B ∘ Prod.fst) x := by
    funext x; simp [Game.hamLog_eq_gPot]
  rw [e]
  refine h.congr_fderiv ?_
  ext <;> simp [gradH, Game.fieldLog, decoupled]

/-- Section 3.4: "The Hessian of `H` at an interior fixed point `(v*, w*)` is the diagonal matrix
`diag(-2μ̂_B, 2μ̂_A)`, where `μ̂_A = μ_A + η_A s̃'(w*)` and `μ̂_B = μ_B + η_B s̃'(v*)`". The
gradient map `z ↦ (∂H/∂v, ∂H/∂w)(z)` (`Game.hasFDerivAt_hamLog`) has at `(v, w)` the derivative
with matrix `diag(-2μ̂_B(v), 2μ̂_A(w))`. This holds at every point of the log-odds plane, not
only at rest points. -/
theorem Game.hessian_hamLog (G : Game) (v w : ℝ) :
    HasFDerivAt (gradVec G) (diagCLM (-2 * muHat G.B v) (2 * muHat G.A w)) (v, w) ∧
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (diagCLM (-2 * muHat G.B v) (2 * muHat G.A w)).toLinearMap =
      !![-2 * muHat G.B v, 0; 0, 2 * muHat G.A w] := by
  refine ⟨?_, toMatrix_diagCLM _ _⟩
  have h1 := ((hasDerivAt_vLog_muHat G.B v).neg).comp_hasFDerivAt (v, w)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (v, w)))
  have h2 := (hasDerivAt_vLog_muHat G.A w).comp_hasFDerivAt (v, w)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (v, w)))
  have h := h1.prodMk h2
  rw [show -2 * muHat G.B v = -(2 * muHat G.B v) by ring]
  exact h

/-- Section 3.4, the Hessian entry by entry, as derivatives of the partial derivatives
`∂H/∂v = -ẇ` and `∂H/∂w = v̇` (Proposition 3.3): `∂²H/∂v² = -2μ̂_B(v)`,
`∂²H/∂w∂v = ∂²H/∂v∂w = 0`, `∂²H/∂w² = 2μ̂_A(w)`, at every point `(v, w)`. -/
theorem Game.hessian_hamLog_partials (G : Game) (v w : ℝ) :
    HasDerivAt (fun v' => -(G.fieldLog (v', w)).2) (-2 * muHat G.B v) v ∧
    HasDerivAt (fun w' => -(G.fieldLog (v, w')).2) 0 w ∧
    HasDerivAt (fun v' => (G.fieldLog (v', w)).1) 0 v ∧
    HasDerivAt (fun w' => (G.fieldLog (v, w')).1) (2 * muHat G.A w) w := by
  refine ⟨?_, hasDerivAt_const (x := w) (-vLog G.B.Δ₀ G.B.Δ₁ v),
    hasDerivAt_const (x := v) (vLog G.A.Δ₀ G.A.Δ₁ w), hasDerivAt_vLog_muHat G.A w⟩
  have := (hasDerivAt_vLog_muHat G.B v).neg
  rw [show -(2 * muHat G.B v) = -2 * muHat G.B v by ring] at this
  exact this

/-! ## The sign of `μ̂` on `ℰ` -/

/-- Section 3.4: "On the complement set `ℰ` (where `Δ₀ᴬΔ₁ᴬ < 0`), for a coordination-type agent
(`Δ₀ᴬ < 0 < Δ₁ᴬ`), both terms in `μ̂_A` are positive", at every point. -/
theorem muHat_terms_pos_of_coord (a : Payoffs) (h : IsCoord a) (z : ℝ) :
    0 < a.Δ₁ * Real.sigmoid z ∧ 0 < -(a.Δ₀ * (1 - Real.sigmoid z)) ∧ 0 < muHat a z := by
  have hs := Real.sigmoid_pos z
  have hs1 := sub_pos.mpr (Real.sigmoid_lt_one z)
  have t1 : 0 < a.Δ₁ * Real.sigmoid z := mul_pos h.2 hs
  have t2 : 0 < -(a.Δ₀ * (1 - Real.sigmoid z)) := by
    have := mul_neg_of_neg_of_pos h.1 hs1; linarith
  refine ⟨t1, t2, ?_⟩
  rw [muHat_eq_half]; linarith

/-- Section 3.4: "For an anti-coordination agent (`Δ₀ᴬ > 0 > Δ₁ᴬ`), both terms are negative". -/
theorem muHat_terms_neg_of_anti (a : Payoffs) (h : IsAnti a) (z : ℝ) :
    a.Δ₁ * Real.sigmoid z < 0 ∧ -(a.Δ₀ * (1 - Real.sigmoid z)) < 0 ∧ muHat a z < 0 := by
  have hs := Real.sigmoid_pos z
  have hs1 := sub_pos.mpr (Real.sigmoid_lt_one z)
  have t1 : a.Δ₁ * Real.sigmoid z < 0 := mul_neg_of_neg_of_pos h.2 hs
  have t2 : -(a.Δ₀ * (1 - Real.sigmoid z)) < 0 := by
    have := mul_pos h.1 hs1; linarith
  refine ⟨t1, t2, ?_⟩
  rw [muHat_eq_half]; linarith

/-- On `ℰ` every agent is of coordination or anti-coordination type. -/
theorem Hessian.coord_or_anti_of_E (a : Payoffs) (h : a.Δ₀ * a.Δ₁ < 0) : IsCoord a ∨ IsAnti a := by
  rcases mul_neg_iff.mp h with h' | h'
  · exact Or.inr ⟨h'.1, h'.2⟩
  · exact Or.inl ⟨h'.1, h'.2⟩

/-- Section 3.4: "Consequently, `μ̂_A` shares the sign of `Δ₁ᴬ - Δ₀ᴬ` on `ℰ`. The bias `η`
alters the magnitude of the effective curvature but cannot invert its sign": for
`Δ₀Δ₁ < 0`, `sign μ̂(z) = sign(Δ₁ - Δ₀) = sign μ`, and all three are non-zero, at every `z`. -/
theorem sign_muHat_of_E (a : Payoffs) (h : a.Δ₀ * a.Δ₁ < 0) (z : ℝ) :
    SignType.sign (muHat a z) = SignType.sign (a.Δ₁ - a.Δ₀) ∧
    SignType.sign (muHat a z) = SignType.sign a.μ ∧ muHat a z ≠ 0 := by
  rcases Hessian.coord_or_anti_of_E a h with hc | hc
  · have hm := (muHat_terms_pos_of_coord a hc z).2.2
    have h1 : 0 < a.Δ₁ - a.Δ₀ := by linarith [hc.1, hc.2]
    have h2 : 0 < a.μ := by unfold Payoffs.μ; linarith
    exact ⟨by rw [sign_pos hm, sign_pos h1], by rw [sign_pos hm, sign_pos h2], hm.ne'⟩
  · have hm := (muHat_terms_neg_of_anti a hc z).2.2
    have h1 : a.Δ₁ - a.Δ₀ < 0 := by linarith [hc.1, hc.2]
    have h2 : a.μ < 0 := by unfold Payoffs.μ; linarith
    exact ⟨by rw [sign_neg hm, sign_neg h1], by rw [sign_neg hm, sign_neg h2], hm.ne⟩

/-- An agent that fails `𝒫_i` (eq. (8)), as both agents of a game of `ℰ` do, has `Δ₀Δ₁ < 0` or
is fully indifferent (`Δ₀ = Δ₁ = 0`): Section 3.4, "for an agent with `Δ₀ᴬΔ₁ᴬ < 0` (the other
agents in `ℰ` are fully indifferent, and appear in the third case below)". -/
theorem Hessian.of_not_condP (a : Payoffs) (h : ¬ a.CondP) :
    a.Δ₀ * a.Δ₁ < 0 ∨ (a.Δ₀ = 0 ∧ a.Δ₁ = 0) := by
  unfold Payoffs.CondP at h
  push Not at h
  rcases h.1.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · right
    have he := h.2 h1
    rw [he] at h1 ⊢
    have := mul_self_eq_zero.mp h1
    exact ⟨this, this⟩

/-- Section 3.4, "`μ̂_A` shares the sign of `Δ₁ᴬ - Δ₀ᴬ` on `ℰ`", on the whole of `ℰ`: for every
agent that fails `𝒫_i` (eq. (8)), including a fully indifferent one (where both signs are `0`). -/
theorem sign_muHat_of_not_condP (a : Payoffs) (h : ¬ a.CondP) (z : ℝ) :
    SignType.sign (muHat a z) = SignType.sign (a.Δ₁ - a.Δ₀) := by
  rcases Hessian.of_not_condP a h with h' | ⟨h0, h1⟩
  · exact (sign_muHat_of_E a h' z).1
  · rw [muHat_eq_half, h0, h1]; simp

/-- Section 3.4: "matching coordination types strictly yield a saddle (`μ̂_A μ̂_B > 0`)":
if both agents are of coordination type, or both of anti-coordination type, then
`μ̂_A(w) μ̂_B(v) > 0` at every point. -/
theorem muHat_mul_pos_of_matching (G : Game)
    (h : (IsCoord G.A ∧ IsCoord G.B) ∨ (IsAnti G.A ∧ IsAnti G.B)) (v w : ℝ) :
    0 < muHat G.A w * muHat G.B v := by
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact mul_pos (muHat_terms_pos_of_coord _ hA w).2.2 (muHat_terms_pos_of_coord _ hB v).2.2
  · exact mul_pos_of_neg_of_neg (muHat_terms_neg_of_anti _ hA w).2.2
      (muHat_terms_neg_of_anti _ hB v).2.2

/-- Section 3.4: "and mixed types strictly yield a centre (`μ̂_A μ̂_B < 0`)". -/
theorem muHat_mul_neg_of_mixed (G : Game)
    (h : (IsCoord G.A ∧ IsAnti G.B) ∨ (IsAnti G.A ∧ IsCoord G.B)) (v w : ℝ) :
    muHat G.A w * muHat G.B v < 0 := by
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact mul_neg_of_pos_of_neg (muHat_terms_pos_of_coord _ hA w).2.2
      (muHat_terms_neg_of_anti _ hB v).2.2
  · exact mul_neg_of_neg_of_pos (muHat_terms_neg_of_anti _ hA w).2.2
      (muHat_terms_pos_of_coord _ hB v).2.2

/-- Section 3.4: in a game of `ℰ` (both agents with `Δ₀Δ₁ < 0`) the Hessian is non-singular:
`μ̂_A(w) μ̂_B(v) ≠ 0` at every point, in particular at an interior rest point. -/
theorem muHat_mul_ne_zero_of_E (G : Game) (hA : G.A.Δ₀ * G.A.Δ₁ < 0)
    (hB : G.B.Δ₀ * G.B.Δ₁ < 0) (v w : ℝ) : muHat G.A w * muHat G.B v ≠ 0 :=
  mul_ne_zero (sign_muHat_of_E G.A hA w).2.2 (sign_muHat_of_E G.B hB v).2.2

/-! ## The signature of the Hessian (the first two bullets of Section 3.4) -/

namespace Hessian

/-- The quadratic form of the Hessian `diag(-2μ̂_B, 2μ̂_A)`. -/
def quadForm (mA mB : ℝ) (x : ℝ × ℝ) : ℝ := -2 * mB * x.1 ^ 2 + 2 * mA * x.2 ^ 2

/-- Section 3.4, first bullet: "`μ̂_A μ̂_B > 0` ...: The Hessian is indefinite." -/
theorem quadForm_indefinite {mA mB : ℝ} (h : 0 < mA * mB) :
    (∃ x, 0 < quadForm mA mB x) ∧ ∃ x, quadForm mA mB x < 0 := by
  unfold quadForm
  rcases mul_pos_iff.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact ⟨⟨(0, 1), by simp; linarith⟩, ⟨(1, 0), by simp; linarith⟩⟩
  · exact ⟨⟨(1, 0), by simp; linarith⟩, ⟨(0, 1), by simp; linarith⟩⟩

/-- Section 3.4, second bullet: "`μ̂_A μ̂_B < 0` ...: The Hessian is definite." -/
theorem quadForm_definite {mA mB : ℝ} (h : mA * mB < 0) :
    (∀ x : ℝ × ℝ, x ≠ 0 → 0 < quadForm mA mB x) ∨ (∀ x : ℝ × ℝ, x ≠ 0 → quadForm mA mB x < 0) := by
  unfold quadForm
  have key : ∀ x : ℝ × ℝ, x ≠ 0 → 0 < x.1 ^ 2 + x.2 ^ 2 := by
    intro x hx
    by_contra hc
    apply hx
    have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    exact Prod.ext h1 h2
  rcases mul_neg_iff.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · left
    intro x hx
    have := key x hx
    rcases (sq_nonneg x.1).lt_or_eq with h1 | h1
    · nlinarith [sq_nonneg x.2]
    · nlinarith [sq_nonneg x.2]
  · right
    intro x hx
    have := key x hx
    rcases (sq_nonneg x.1).lt_or_eq with h1 | h1
    · nlinarith [sq_nonneg x.2]
    · nlinarith [sq_nonneg x.2]

end Hessian

namespace Hessian

/-- The second-order form of `H` at `z`: `x ↦ ⟨x, D(∇H)(z) x⟩`, where `D(∇H)(z)` is the derivative
at `z` of the gradient map `z ↦ (∂H/∂v, ∂H/∂w)(z)` (`gradVec`, `Game.hasFDerivAt_hamLog`). -/
noncomputable def hessForm (G : Game) (z x : ℝ × ℝ) : ℝ :=
  x.1 * (fderiv ℝ (gradVec G) z x).1 + x.2 * (fderiv ℝ (gradVec G) z x).2

/-- The second-order form of `H` at `(v, w)` is `(a, b) ↦ -2μ̂_B(v) a² + 2μ̂_A(w) b²`, the quadratic
form of the Hessian `diag(-2μ̂_B, 2μ̂_A)` of `Game.hessian_hamLog`. -/
theorem hessForm_eq (G : Game) (v w : ℝ) (x : ℝ × ℝ) :
    hessForm G (v, w) x = quadForm (muHat G.A w) (muHat G.B v) x := by
  rw [hessForm, (G.hessian_hamLog v w).1.fderiv, quadForm]
  simp only [diagCLM, ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

lemma hessForm_zero (G : Game) (v w : ℝ) : hessForm G (v, w) 0 = 0 := by
  rw [hessForm_eq, quadForm]; simp

/-- A form that vanishes at `0` cannot be both indefinite and definite. -/
lemma not_indefinite_and_definite {f : ℝ × ℝ → ℝ} (h0 : f 0 = 0)
    (hi : (∃ x, 0 < f x) ∧ ∃ x, f x < 0)
    (hd : (∀ x : ℝ × ℝ, x ≠ 0 → 0 < f x) ∨ ∀ x : ℝ × ℝ, x ≠ 0 → f x < 0) : False := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hi
  rcases hd with hd | hd
  · have hy0 : y ≠ 0 := by rintro rfl; rw [h0] at hy; exact lt_irrefl 0 hy
    exact lt_asymm hy (hd y hy0)
  · have hx0 : x ≠ 0 := by rintro rfl; rw [h0] at hx; exact lt_irrefl 0 hx
    exact lt_asymm hx (hd x hx0)

end Hessian

/-- **Section 3.4, first bullet**: "`μ̂_A μ̂_B > 0` (every Stag Hunt, Chicken): The
Hessian is indefinite." At every point `(v, w)` of the log-odds plane, in particular at an
interior rest point, if `μ̂_A(w) μ̂_B(v) > 0` then the second-order form of `H` (`hessForm`, the
form of the Hessian of `Game.hessian_hamLog`) takes both signs. -/
theorem Game.hessForm_hamLog_indefinite (G : Game) (v w : ℝ)
    (h : 0 < muHat G.A w * muHat G.B v) :
    (∃ x, 0 < hessForm G (v, w) x) ∧ ∃ x, hessForm G (v, w) x < 0 := by
  simp only [hessForm_eq]
  exact quadForm_indefinite h

/-- **Section 3.4, second bullet**: "`μ̂_A μ̂_B < 0` (every Matching Pennies): The Hessian
is definite." At every point `(v, w)`, in particular at an interior rest point, if
`μ̂_A(w) μ̂_B(v) < 0` then the second-order form of `H` is positive definite or negative
definite. -/
theorem Game.hessForm_hamLog_definite (G : Game) (v w : ℝ)
    (h : muHat G.A w * muHat G.B v < 0) :
    (∀ x : ℝ × ℝ, x ≠ 0 → 0 < hessForm G (v, w) x) ∨
      ∀ x : ℝ × ℝ, x ≠ 0 → hessForm G (v, w) x < 0 := by
  simp only [hessForm_eq]
  exact quadForm_definite h

/-- **Section 3.4**, the two bullets in terms of the agents' types: "matching
coordination types strictly yield a saddle (`μ̂_A μ̂_B > 0`) and mixed types strictly yield a
centre (`μ̂_A μ̂_B < 0`)"; "`μ̂_A μ̂_B > 0` (every Stag Hunt, Chicken): The Hessian is
indefinite"; "`μ̂_A μ̂_B < 0` (every Matching Pennies): The Hessian is definite." For a game in
which both agents have `Δ₀Δ₁ < 0` (each is of coordination or of anti-coordination type,
`Hessian.coord_or_anti_of_E`), at every point `(v, w)`, in particular at the interior rest
point: the second-order form of `H` is indefinite iff the types match, and definite iff they are
mixed. -/
theorem Game.hessForm_hamLog_types (G : Game) (hA : G.A.Δ₀ * G.A.Δ₁ < 0)
    (hB : G.B.Δ₀ * G.B.Δ₁ < 0) (v w : ℝ) :
    (((∃ x, 0 < hessForm G (v, w) x) ∧ ∃ x, hessForm G (v, w) x < 0) ↔
      (IsCoord G.A ∧ IsCoord G.B) ∨ (IsAnti G.A ∧ IsAnti G.B)) ∧
    (((∀ x : ℝ × ℝ, x ≠ 0 → 0 < hessForm G (v, w) x) ∨
        ∀ x : ℝ × ℝ, x ≠ 0 → hessForm G (v, w) x < 0) ↔
      (IsCoord G.A ∧ IsAnti G.B) ∨ (IsAnti G.A ∧ IsCoord G.B)) := by
  have h0 := hessForm_zero G v w
  have hmatch : (IsCoord G.A ∧ IsCoord G.B) ∨ (IsAnti G.A ∧ IsAnti G.B) →
      (∃ x, 0 < hessForm G (v, w) x) ∧ ∃ x, hessForm G (v, w) x < 0 := fun h =>
    G.hessForm_hamLog_indefinite v w (muHat_mul_pos_of_matching G h v w)
  have hmix : (IsCoord G.A ∧ IsAnti G.B) ∨ (IsAnti G.A ∧ IsCoord G.B) →
      (∀ x : ℝ × ℝ, x ≠ 0 → 0 < hessForm G (v, w) x) ∨
        ∀ x : ℝ × ℝ, x ≠ 0 → hessForm G (v, w) x < 0 := fun h =>
    G.hessForm_hamLog_definite v w (muHat_mul_neg_of_mixed G h v w)
  have hcases : ((IsCoord G.A ∧ IsCoord G.B) ∨ (IsAnti G.A ∧ IsAnti G.B)) ∨
      ((IsCoord G.A ∧ IsAnti G.B) ∨ (IsAnti G.A ∧ IsCoord G.B)) := by
    rcases Hessian.coord_or_anti_of_E G.A hA with a | a <;>
      rcases Hessian.coord_or_anti_of_E G.B hB with b | b
    · exact Or.inl (Or.inl ⟨a, b⟩)
    · exact Or.inr (Or.inl ⟨a, b⟩)
    · exact Or.inr (Or.inr ⟨a, b⟩)
    · exact Or.inl (Or.inr ⟨a, b⟩)
  refine ⟨⟨fun hi => ?_, hmatch⟩, ⟨fun hd => ?_, hmix⟩⟩
  · rcases hcases with hm | hm
    · exact hm
    · exact (not_indefinite_and_definite h0 hi (hmix hm)).elim
  · rcases hcases with hm | hm
    · exact (not_indefinite_and_definite h0 (hmatch hm) hd).elim
    · exact hm

/-! ## A singular Hessian (the third bullet of Section 3.4) -/

/-- Section 3.4: "the negative entropy is strictly less than zero everywhere on the open
simplex": `y₁ ln y₁ + y₂ ln y₂ < 0` for `y₁ = σ(w)`, `y₂ = 1 - σ(w)`. -/
theorem negEntropy_neg (w : ℝ) :
    Real.sigmoid w * Real.log (Real.sigmoid w) +
      (1 - Real.sigmoid w) * Real.log (1 - Real.sigmoid w) < 0 := by
  have hs := Real.sigmoid_pos w
  have hs1 := Real.sigmoid_lt_one w
  have h1 : Real.sigmoid w * Real.log (Real.sigmoid w) < 0 :=
    mul_neg_of_pos_of_neg hs (Real.log_neg hs hs1)
  have h2 : (1 - Real.sigmoid w) * Real.log (1 - Real.sigmoid w) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hs1) (Real.log_neg (sub_pos.mpr hs1) (by linarith))
  linarith

namespace Hessian

/-- The two linear identities behind the third bullet: if `-Δ₀ ln y₁ - Δ₁ ln y₂ = 0` and
`Δ₁ y₁ - Δ₀ y₂ = 0`, then `Δ₀ D = 0` and `Δ₁ D = 0` with `D = y₁ ln y₁ + y₂ ln y₂`. -/
lemma mul_negEntropy_eq_zero {Δ₀ Δ₁ w : ℝ} (hv : vLog Δ₀ Δ₁ w = 0)
    (hm : Δ₁ * Real.sigmoid w - Δ₀ * (1 - Real.sigmoid w) = 0) :
    Δ₀ * (Real.sigmoid w * Real.log (Real.sigmoid w) +
      (1 - Real.sigmoid w) * Real.log (1 - Real.sigmoid w)) = 0 ∧
    Δ₁ * (Real.sigmoid w * Real.log (Real.sigmoid w) +
      (1 - Real.sigmoid w) * Real.log (1 - Real.sigmoid w)) = 0 := by
  unfold vLog at hv
  constructor
  · linear_combination (-Real.sigmoid w) * hv - Real.log (1 - Real.sigmoid w) * hm
  · linear_combination (-(1 - Real.sigmoid w)) * hv + Real.log (Real.sigmoid w) * hm

end Hessian

/-- Section 3.4, third bullet: "`μ̂_A = ½(Δ₁ᴬ y₁* - Δ₀ᴬ y₂*)`. For this to equal zero at an
interior equilibrium (where the velocity `-Δ₀ᴬ ln y₁* - Δ₁ᴬ ln y₂* = 0`) ... A singular Hessian
therefore arises only in the fully degenerate case `Δ₀ = Δ₁ = 0`": if the velocity and `μ̂`
vanish at the same `w`, the agent is fully indifferent. -/
theorem fully_indifferent_of_singular {Δ₀ Δ₁ w : ℝ} (hv : vLog Δ₀ Δ₁ w = 0)
    (hm : Δ₁ * Real.sigmoid w - Δ₀ * (1 - Real.sigmoid w) = 0) : Δ₀ = 0 ∧ Δ₁ = 0 := by
  obtain ⟨h0, h1⟩ := Hessian.mul_negEntropy_eq_zero hv hm
  have hD := (negEntropy_neg w).ne
  exact ⟨(mul_eq_zero.mp h0).resolve_right hD, (mul_eq_zero.mp h1).resolve_right hD⟩

/-- Section 3.4, third bullet, the intermediate step "it requires the condition
`y₁* ln y₁* + y₂* ln y₂* = 0`", which holds when the agent is not fully indifferent. -/
theorem entropy_condition_of_singular {Δ₀ Δ₁ w : ℝ} (hv : vLog Δ₀ Δ₁ w = 0)
    (hm : Δ₁ * Real.sigmoid w - Δ₀ * (1 - Real.sigmoid w) = 0) (hne : Δ₀ ≠ 0 ∨ Δ₁ ≠ 0) :
    Real.sigmoid w * Real.log (Real.sigmoid w) +
      (1 - Real.sigmoid w) * Real.log (1 - Real.sigmoid w) = 0 := by
  obtain ⟨h0, h1⟩ := Hessian.mul_negEntropy_eq_zero hv hm
  rcases hne with hne | hne
  · exact (mul_eq_zero.mp h0).resolve_left hne
  · exact (mul_eq_zero.mp h1).resolve_left hne

/-- Section 3.4, third bullet: the hypothesis "If `(Δ₀ᴬ, Δ₁ᴬ) ≠ (0, 0)`" of the step "the velocity
condition then requires `y₁* ln y₁* + y₂* ln y₂* = 0`" cannot be dropped: for a fully indifferent
agent, with `Δ₀ = Δ₁ = 0` and `w = 0`, the velocity and `μ̂` vanish but
`y₁ ln y₁ + y₂ ln y₂ = -ln 2 ≠ 0`. -/
theorem entropy_condition_not_required :
    vLog 0 0 0 = 0 ∧ (0 : ℝ) * Real.sigmoid 0 - 0 * (1 - Real.sigmoid 0) = 0 ∧
    Real.sigmoid 0 * Real.log (Real.sigmoid 0) +
      (1 - Real.sigmoid 0) * Real.log (1 - Real.sigmoid 0) ≠ 0 :=
  ⟨Hamiltonian.vLog_zero_zero 0, by ring, (negEntropy_neg 0).ne⟩

/-- Section 3.4, third bullet: "A singular Hessian therefore arises only in the fully degenerate
case `Δ₀ = Δ₁ = 0` for at least one agent": at a rest point `(v*, w*)` of eq. (9) the determinant
`-4 μ̂_A μ̂_B` of the Hessian `diag(-2μ̂_B, 2μ̂_A)` vanishes only if agent A or agent B is fully
indifferent. -/
theorem Game.singular_hessian_at_rest (G : Game) {v w : ℝ} (hrest : G.fieldLog (v, w) = 0)
    (hsing : (!![-2 * muHat G.B v, 0; 0, 2 * muHat G.A w] : Matrix (Fin 2) (Fin 2) ℝ).det = 0) :
    (G.A.Δ₀ = 0 ∧ G.A.Δ₁ = 0) ∨ (G.B.Δ₀ = 0 ∧ G.B.Δ₁ = 0) := by
  rw [Matrix.det_fin_two_of] at hsing
  have hA : vLog G.A.Δ₀ G.A.Δ₁ w = 0 := congrArg Prod.fst hrest
  have hB : vLog G.B.Δ₀ G.B.Δ₁ v = 0 := congrArg Prod.snd hrest
  have hprod : muHat G.A w * muHat G.B v = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h
  · left
    rw [muHat_eq_half] at h
    exact fully_indifferent_of_singular hA (by linarith)
  · right
    rw [muHat_eq_half] at h
    exact fully_indifferent_of_singular hB (by linarith)

/-- Section 3.4, third bullet, "generating a continuous manifold of equilibria rather than an
isolated fixed point": if agent A is fully indifferent then `μ̂_A ≡ 0`, and the rest points through
a rest point `(v*, w*)` fill the line `{v*} × ℝ`. -/
theorem Game.rest_line_of_indifferent (G : Game) (hA : G.A.Δ₀ = 0 ∧ G.A.Δ₁ = 0) {v w : ℝ}
    (hrest : G.fieldLog (v, w) = 0) :
    (∀ z, muHat G.A z = 0) ∧ ∀ w', G.fieldLog (v, w') = 0 := by
  refine ⟨fun z => by rw [muHat_eq_half, hA.1, hA.2]; ring, fun w' => ?_⟩
  have hB : vLog G.B.Δ₀ G.B.Δ₁ v = 0 := congrArg Prod.snd hrest
  simp only [Game.fieldLog, decoupled, hA.1, hA.2, Hamiltonian.vLog_zero_zero, hB,
    Prod.mk_zero_zero]

/-! ## Equal incentives -/

/-- Section 3.4: "Games with non-zero equal incentives (`Δ₀ = Δ₁ ≠ 0`) satisfy condition `𝒫_i`
(8)". -/
theorem Payoffs.condP_of_equal (a : Payoffs) (h : a.Δ₀ = a.Δ₁) (h0 : a.Δ₀ ≠ 0) : a.CondP := by
  left
  rw [← h]
  exact mul_self_pos.mpr h0

/-- With equal non-zero incentives the log-linear velocity never vanishes:
`v̇_Log = Δ (ln(1 + e^{-w}) + ln(1 + e^w))`, `|v̇_Log| ≥ 2 ln 2 |Δ|`. -/
theorem vLog_ne_zero_of_equal {d : ℝ} (hd : d ≠ 0) (w : ℝ) : vLog d d w ≠ 0 := by
  rw [vLog_eq_splus]
  have h := two_log_two_le_splus_add w
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro h0
  have : d * (splus w + splus (-w)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact hd h'
  · linarith

/-- Section 3.4: "Games with non-zero equal incentives (`Δ₀ = Δ₁ ≠ 0`) satisfy condition `𝒫_i`
(8) and have no interior fixed point": if one agent has `Δ₀ = Δ₁ ≠ 0`, that agent satisfies
`𝒫_i` and the field of eq. (9) has no zero in the log-odds plane. -/
theorem Game.no_rest_of_equal (G : Game)
    (h : (G.A.Δ₀ = G.A.Δ₁ ∧ G.A.Δ₀ ≠ 0) ∨ (G.B.Δ₀ = G.B.Δ₁ ∧ G.B.Δ₀ ≠ 0)) :
    G.InD ∧ ∀ z, G.fieldLog z ≠ 0 := by
  rcases h with ⟨he, h0⟩ | ⟨he, h0⟩
  · refine ⟨Or.inl (G.A.condP_of_equal he h0), fun z hz => ?_⟩
    have : vLog G.A.Δ₀ G.A.Δ₁ z.2 = 0 := congrArg Prod.fst hz
    rw [← he] at this
    exact vLog_ne_zero_of_equal h0 z.2 this
  · refine ⟨Or.inr (G.B.condP_of_equal he h0), fun z hz => ?_⟩
    have : vLog G.B.Δ₀ G.B.Δ₁ z.1 = 0 := congrArg Prod.snd hz
    rw [← he] at this
    exact vLog_ne_zero_of_equal h0 z.1 this

/-! ## The linearisation at a rest point: centres or saddles -/

/-- Section 3.4: the Jacobian of `𝒳_Log` at `(v, w)` is `[[0, 2μ̂_A(w)], [2μ̂_B(v), 0]]`, i.e.
`[[0, g_A''(w)], [g_B''(v), 0]]`. -/
theorem Game.jacobian_fieldLog_muHat (G : Game) (v w : ℝ) :
    HasFDerivAt G.fieldLog (jac (2 * muHat G.A w) (2 * muHat G.B v)) (v, w) ∧
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (jac (2 * muHat G.A w) (2 * muHat G.B v)).toLinearMap =
      !![0, 2 * muHat G.A w; 2 * muHat G.B v, 0] :=
  ⟨hasFDerivAt_decoupled (hasDerivAt_vLog_muHat G.A w) (hasDerivAt_vLog_muHat G.B v),
    toMatrix_jac _ _⟩

/-- The sign bookkeeping between the Jacobian and the Hessian: `J = Ω · Hess` with
`Ω = [[0, 1], [-1, 0]]` (Hamilton's equations `v̇ = ∂H/∂w`, `ẇ = -∂H/∂v`), so
`det J = det Hess = -4 μ̂_A μ̂_B`. -/
theorem jacobian_eq_symplectic_mul_hessian (mA mB : ℝ) :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![-2 * mB, 0; 0, 2 * mA] =
      !![0, 2 * mA; 2 * mB, 0] ∧
    (!![0, 2 * mA; 2 * mB, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = -4 * (mA * mB) ∧
    (!![-2 * mB, 0; 0, 2 * mA] : Matrix (Fin 2) (Fin 2) ℝ).det = -4 * (mA * mB) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.det_fin_two_of]; ring
  · rw [Matrix.det_fin_two_of]; ring

namespace Hessian

/-- The characteristic polynomial of `[[0, a], [b, 0]]` is `λ² - ab`. -/
theorem charpoly_offDiag {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) R).charpoly = X ^ 2 - C (a * b) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  simp [sub_eq_add_neg]

/-- The complexification of the real matrix `[[0, a], [b, 0]]`. -/
lemma map_offDiag (a b : ℝ) :
    (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) =
      !![0, (a : ℂ); (b : ℂ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The complex eigenvalues of `[[0, a], [b, 0]]` (`a`, `b` real) are the roots of `λ² = ab`. -/
theorem hasEigenvalue_offDiag_iff (a b : ℝ) (lam : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))) lam ↔
      lam ^ 2 = ((a * b : ℝ) : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', map_offDiag,
    charpoly_offDiag]
  simp [sub_eq_zero]

/-- Saddle: for `ab > 0` the eigenvalues are `±√(ab)`, real and of opposite signs. -/
theorem eigen_saddle {a b : ℝ} (h : 0 < a * b) (lam : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))) lam ↔
      lam = (Real.sqrt (a * b) : ℂ) ∨ lam = -(Real.sqrt (a * b) : ℂ) := by
  rw [hasEigenvalue_offDiag_iff, ← sq_eq_sq_iff_eq_or_eq_neg]
  rw [← Complex.ofReal_pow, Real.sq_sqrt h.le]

/-- Centre: for `ab < 0` the eigenvalues are `±i√(-ab)`, purely imaginary and non-zero. -/
theorem eigen_centre {a b : ℝ} (h : a * b < 0) (lam : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))) lam ↔
      lam = (Real.sqrt (-(a * b)) : ℂ) * Complex.I ∨
        lam = -((Real.sqrt (-(a * b)) : ℂ) * Complex.I) := by
  rw [hasEigenvalue_offDiag_iff, ← sq_eq_sq_iff_eq_or_eq_neg]
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  push_cast
  ring_nf

/-- No node and no focus: every eigenvalue of `[[0, a], [b, 0]]` is real or purely imaginary,
and with `λ` also `-λ` is an eigenvalue, so the real parts of the two eigenvalues are opposite. -/
theorem eigen_re_or_im_zero (a b : ℝ) (lam : ℂ)
    (h : Module.End.HasEigenvalue
      (Matrix.toLin' ((!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))) lam) :
    (lam.re = 0 ∨ lam.im = 0) ∧
    Module.End.HasEigenvalue
      (Matrix.toLin' ((!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)))
      (-lam) := by
  rw [hasEigenvalue_offDiag_iff] at h ⊢
  refine ⟨?_, by rw [neg_sq]; exact h⟩
  have him := congrArg Complex.im h
  simp only [sq, Complex.mul_im, Complex.ofReal_im] at him
  have : lam.re * lam.im = 0 := by linarith
  exact mul_eq_zero.mp this

end Hessian

/-! DEVIATION (Conclusion, "interior rest points can only be centres or saddles"; Section 3.4,
the three bullets): only the linearisation is classified, by the eigenvalues of the Jacobian, and
the signature of the second-order form of `H` (`Game.hessForm_hamLog_indefinite`,
`Game.hessForm_hamLog_definite`, `Game.hessForm_hamLog_types`). The nonlinear statements (level
sets near the rest point are hyperbolas or ellipses, closed periodic orbits around a centre) are
not formalised. The fully degenerate case is the third alternative, the Conclusion's exception
(`Hessian.degenerate_rest_points` shows that it occurs). -/

/-- Conclusion, "The Jacobian of that system has zero trace for every payoff matrix, so interior
rest points can only be centres or saddles, except in games with a fully indifferent agent, whose
interior rest points are not isolated", for the linearisation. At a rest point `(v*, w*)` of
eq. (9) the Jacobian is `J = [[0, 2μ̂_A], [2μ̂_B, 0]]`, and one of the following holds:
* `μ̂_A μ̂_B > 0`: the complex eigenvalues of `J` are `±2√(μ̂_A μ̂_B)`, real and of opposite signs
  (a saddle);
* `μ̂_A μ̂_B < 0`: they are `±2i√(-μ̂_A μ̂_B)`, purely imaginary and non-zero (a centre of the
  linearisation);
* `μ̂_A μ̂_B = 0`: agent A or agent B is fully indifferent (`Δ₀ = Δ₁ = 0`), and the rest point
  is not isolated (`Game.rest_line_of_indifferent`).
In no case are there two eigenvalues whose real parts are non-zero and of the same sign (no node,
no focus): `Hessian.eigen_re_or_im_zero`. -/
theorem Game.rest_point_linearisation_trichotomy (G : Game) {v w : ℝ}
    (hrest : G.fieldLog (v, w) = 0) :
    (0 < muHat G.A w * muHat G.B v ∧ ∀ lam : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' ((!![0, 2 * muHat G.A w; 2 * muHat G.B v, 0] :
        Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))) lam ↔
      lam = (2 * Real.sqrt (muHat G.A w * muHat G.B v) : ℝ) ∨
        lam = -((2 * Real.sqrt (muHat G.A w * muHat G.B v) : ℝ) : ℂ)) ∨
    (muHat G.A w * muHat G.B v < 0 ∧ ∀ lam : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' ((!![0, 2 * muHat G.A w; 2 * muHat G.B v, 0] :
        Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))) lam ↔
      lam = ((2 * Real.sqrt (-(muHat G.A w * muHat G.B v)) : ℝ) : ℂ) * Complex.I ∨
        lam = -(((2 * Real.sqrt (-(muHat G.A w * muHat G.B v)) : ℝ) : ℂ) * Complex.I)) ∨
    ((G.A.Δ₀ = 0 ∧ G.A.Δ₁ = 0) ∨ (G.B.Δ₀ = 0 ∧ G.B.Δ₁ = 0)) := by
  set mA := muHat G.A w
  set mB := muHat G.B v
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rcases lt_trichotomy (mA * mB) 0 with h | h | h
  · right; left
    refine ⟨h, fun lam => ?_⟩
    have hab : (2 * mA) * (2 * mB) < 0 := by nlinarith
    rw [Hessian.eigen_centre hab]
    have e : Real.sqrt (-((2 * mA) * (2 * mB))) = 2 * Real.sqrt (-(mA * mB)) := by
      rw [show -((2 * mA) * (2 * mB)) = 4 * (-(mA * mB)) by ring,
        Real.sqrt_mul (by norm_num), hsq4]
    rw [e]
  · right; right
    have hdet : (!![-2 * mB, 0; 0, 2 * mA] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
      rw [Matrix.det_fin_two_of]; nlinarith
    exact G.singular_hessian_at_rest hrest hdet
  · left
    refine ⟨h, fun lam => ?_⟩
    have hab : 0 < (2 * mA) * (2 * mB) := by nlinarith
    rw [Hessian.eigen_saddle hab]
    have e : Real.sqrt ((2 * mA) * (2 * mB)) = 2 * Real.sqrt (mA * mB) := by
      rw [show (2 * mA) * (2 * mB) = 4 * (mA * mB) by ring, Real.sqrt_mul (by norm_num), hsq4]
    rw [e]

/-! ## The exception in the Conclusion: a fully indifferent agent -/

/-- A game with a fully indifferent agent A (`R = S = T = P = 0`) and a pure-coordination agent B
(`(R, S, T, P) = (1, 0, 0, 1)`, `Δ₀ᴮ = -1`, `Δ₁ᴮ = 1`). -/
def Hessian.degenerateGame : Game := ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩⟩

/-- Conclusion, "interior rest points can only be centres or saddles, except in games with a
fully indifferent agent, whose interior rest points are not isolated": an instance of the
exception (Section 3.4, third bullet). In `Hessian.degenerateGame` every point `(0, w)` is a
rest point (so
none is isolated), and the Jacobian there is `[[0, 0], [1, 0]]`, whose only eigenvalue is `0`:
neither a saddle (two real eigenvalues of opposite signs) nor a centre (two non-zero purely
imaginary eigenvalues). -/
theorem Hessian.degenerate_rest_points (w : ℝ) :
    degenerateGame.fieldLog (0, w) = 0 ∧
    (∀ ε > 0, ∃ z, z ≠ ((0 : ℝ), w) ∧ dist z (0, w) < ε ∧ degenerateGame.fieldLog z = 0) ∧
    (!![0, 2 * muHat degenerateGame.A w; 2 * muHat degenerateGame.B 0, 0] :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0, 0; 1, 0] ∧
    ∀ lam : ℂ, Module.End.HasEigenvalue (Matrix.toLin'
      ((!![0, 2 * muHat degenerateGame.A w; 2 * muHat degenerateGame.B 0, 0] :
        Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))) lam ↔ lam = 0 := by
  have hB : vLog degenerateGame.B.Δ₀ degenerateGame.B.Δ₁ 0 = 0 := by
    simp [degenerateGame, Payoffs.Δ₀, Payoffs.Δ₁, vLog, Real.sigmoid_zero]
    rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.log_inv]; ring
  have hA0 : degenerateGame.A.Δ₀ = 0 := by simp [degenerateGame, Payoffs.Δ₀]
  have hA1 : degenerateGame.A.Δ₁ = 0 := by simp [degenerateGame, Payoffs.Δ₁]
  have hrest : ∀ w', degenerateGame.fieldLog (0, w') = 0 := fun w' => by
    simp only [Game.fieldLog, decoupled, hA0, hA1, Hamiltonian.vLog_zero_zero, hB,
      Prod.mk_zero_zero]
  have hmA : muHat degenerateGame.A w = 0 := by rw [muHat_eq_half, hA0, hA1]; ring
  have hmB : 2 * muHat degenerateGame.B 0 = 1 := by
    rw [muHat_eq_half]
    simp [degenerateGame, Payoffs.Δ₀, Payoffs.Δ₁, Real.sigmoid_zero]
  have hJ : (!![0, 2 * muHat degenerateGame.A w; 2 * muHat degenerateGame.B 0, 0] :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0, 0; 1, 0] := by
    rw [hmA, hmB, mul_zero]
  refine ⟨hrest w, fun ε hε => ⟨(0, w + ε / 2), ?_, ?_, hrest _⟩, hJ, fun lam => ?_⟩
  · intro h
    have := congrArg Prod.snd h
    simp only at this
    linarith [half_pos hε]
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_self, abs_zero, add_sub_cancel_left]
    rw [abs_of_pos (half_pos hε)]
    exact max_lt hε (half_lt_self hε)
  · rw [Hessian.hasEigenvalue_offDiag_iff, hmA, hmB]
    simp

end DominanceInversion

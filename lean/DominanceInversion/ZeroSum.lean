import DominanceInversion.Defs
import DominanceInversion.Softplus
import DominanceInversion.ODE

/-!
# The unbiased zero-sum family: Corollary 3.2 and the zero-sum paragraphs of Section 3.4

Numbers as printed in the paper. A game is *unbiased zero-sum* when `B = -Aᵀ` (written
`G.B.toMatrix = -(G.A.toMatrix)ᵀ`, each matrix from its own agent's perspective, that is
`R_B = -R_A`, `S_B = -T_A`, `T_B = -S_A`, `P_B = -P_A`) and `η_A = η_B = 0`.

* Corollary 3.2, the parameters: `cor_3_2_mu_B` (`μ_B = -μ_A` follows from `B = -Aᵀ` alone),
  `cor_3_2_unbiased_iff` (given `B = -Aᵀ`: `η_A = η_B = 0 ↔ T_A = S_A ∧ P_A = R_A`),
  `cor_3_2_family` (the two-parameter family `A = [[R, S], [S, R]]`), `cor_3_2_mu_A`
  (`μ_A = (R_A - S_A)/2`), `cor_3_2_not_InD` (the family lies in `ℰ`).
* Corollary 3.2, the hypothesis `μ_A = (R_A - S_A)/2 ≠ 0`: `cor_3_2_degenerate`, an unbiased
  zero-sum game with `μ_A = 0` in which every point is a rest point, so it cannot be dropped.
* Corollary 3.2, with `μ_A ≠ 0`: `cor_3_2` (the harmonic oscillator, `v̈ = -4μ_A² v`, the
  rotation is the phase flow and every solution is a rotation, period `π/|μ_A|`, the return
  times of a non-constant solution are exactly the multiples of `π/|μ_A|`, the barycentre is the
  only rest point), `cor_3_2_min_period`.
* Corollary 3.2, the linear flow: `zeroSum_linear_return_time_ge` (a linear orbit through
  `(r, 0)` needs time at least `2r/|μ_A|` to return), `zeroSum_linear_periodic` (it is periodic,
  and its periods are unbounded in `r`), `cor_3_2_linear_period_unbounded` (for every bound there
  is a non-constant linear orbit all of whose periods exceed it, while every non-constant
  log-linear orbit has minimal period `π/|μ_A|`).
* Section 3.4, the Hamiltonian: `zeroSum_hamLog_eq` (`H = μ_A (v² + w²)`),
  `zeroSum_log_orbit_eq_circle` (the orbits are the circles about the barycentre).
* Section 3.4, the Kullback-Leibler sum: `zeroSum_klDiv_eq` (`D_KL[x* ‖ x] = ln cosh(v/2)`,
  exactly), `zeroSum_hamLin_eq_klSum` (`H_Lin = 4μ_A (D_KL[x* ‖ x] + D_KL[y* ‖ y]) + 8μ_A ln 2`,
  conserved by the linear flow), `zeroSum_klSum_not_const_on_circle`,
  `zeroSum_klSum_not_conserved_log`.
* Figure 3: `fig_3_matchingPennies` (`μ_A = 1`), `zeroSum_rotation_sense` (clockwise for
  `μ_A > 0` and counterclockwise for `μ_A < 0`, for both fields, with `v` horizontal).
* After Definition 3.1, conjugacy: `zeroSum_no_conjugacy`, `zeroSum_no_conjugacy_rev`,
  `zeroSum_no_conjugacy_equiv` (no conjugacy when `μ_A ≠ 0`), and `indifferent_conjugacy` (for
  two fully indifferent agents, a game of `ℰ`, the identity is a conjugacy).

The phase flows of both fields exist (`Flow.lean`); the log-linear one is given explicitly here
(`cor_3_2`), and every statement about solutions of the linear field holds for any
solution.
-/

open Real Set Filter Topology
open scoped Matrix

namespace DominanceInversion

namespace ZeroSum

/-! ## Payoffs of the family -/

/-- `B = -Aᵀ` entrywise: `R_B = -R_A`, `S_B = -T_A`, `T_B = -S_A`, `P_B = -P_A`. -/
lemma zeroSum_iff (G : Game) :
    G.B.toMatrix = -(G.A.toMatrix)ᵀ ↔
      G.B.R = -G.A.R ∧ G.B.S = -G.A.T ∧ G.B.T = -G.A.S ∧ G.B.P = -G.A.P := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [Payoffs.toMatrix] at h00 h01 h10 h11
    exact ⟨h00, h01, h10, h11⟩
  · rintro ⟨h1, h2, h3, h4⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Payoffs.toMatrix, h1, h2, h3, h4]

/-- `B = -Aᵀ` alone gives `μ_B = -μ_A`. -/
lemma mu_B_eq {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ) : G.B.μ = -G.A.μ := by
  obtain ⟨h1, h2, h3, h4⟩ := (zeroSum_iff G).mp hzs
  simp only [Payoffs.μ, Payoffs.Δ₀, Payoffs.Δ₁, h1, h2, h3, h4]
  ring

/-- Given `B = -Aᵀ`: `η_A = η_B = 0` iff `T_A = S_A` and `P_A = R_A`. -/
lemma unbiased_iff {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ) :
    (G.A.η = 0 ∧ G.B.η = 0) ↔ (G.A.T = G.A.S ∧ G.A.P = G.A.R) := by
  obtain ⟨h1, h2, h3, h4⟩ := (zeroSum_iff G).mp hzs
  simp only [Payoffs.η, Payoffs.Δ₀, Payoffs.Δ₁, h1, h2, h3, h4]
  constructor
  · rintro ⟨ha, hb⟩
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    constructor <;> rw [ha, hb] <;> ring

/-- The boundary incentives of the family: `Δ₀ᴬ = -2μ_A`, `Δ₁ᴬ = 2μ_A`, `Δ₀ᴮ = 2μ_A`,
`Δ₁ᴮ = -2μ_A`. -/
lemma deltas {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) :
    G.A.Δ₀ = -(2 * G.A.μ) ∧ G.A.Δ₁ = 2 * G.A.μ ∧ G.B.Δ₀ = 2 * G.A.μ ∧
      G.B.Δ₁ = -(2 * G.A.μ) := by
  obtain ⟨ha, hb⟩ := (unbiased_iff hzs).mp hη
  obtain ⟨h1, h2, h3, h4⟩ := (zeroSum_iff G).mp hzs
  simp only [Payoffs.μ, Payoffs.Δ₀, Payoffs.Δ₁, h1, h2, h3, h4, ha, hb]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- `μ_A = (R_A - S_A)/2` in the family. -/
lemma mu_A_eq {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) : G.A.μ = (G.A.R - G.A.S) / 2 := by
  obtain ⟨ha, hb⟩ := (unbiased_iff hzs).mp hη
  simp only [Payoffs.μ, Payoffs.Δ₀, Payoffs.Δ₁, ha, hb]
  ring

/-- `v̇_Log` in the family. -/
lemma vLog_family (μ w : ℝ) : vLog (-(2 * μ)) (2 * μ) w = 2 * μ * w := by
  rw [vLog_eq_splus]
  have := splus_eq_add_splus_neg w
  linear_combination (2 * μ) * this

lemma vLog_family' (μ v : ℝ) : vLog (2 * μ) (-(2 * μ)) v = -(2 * μ) * v := by
  rw [vLog_eq_splus]
  have := splus_eq_add_splus_neg v
  linear_combination (-(2 * μ)) * this

/-- The log-linear field of the family is the rotation field `(2μ_A w, -2μ_A v)`. -/
lemma fieldLog_eq {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (z : ℝ × ℝ) :
    G.fieldLog z = (2 * G.A.μ * z.2, -(2 * G.A.μ) * z.1) := by
  obtain ⟨h0, h1, h2, h3⟩ := deltas hzs hη
  simp only [Game.fieldLog, decoupled, h0, h1, h2, h3, vLog_family, vLog_family']

lemma vLin_family (μ w : ℝ) : vLin (-(2 * μ)) (2 * μ) w = 2 * μ * (2 * sigmoid w - 1) := by
  unfold vLin; ring

lemma vLin_family' (μ v : ℝ) :
    vLin (2 * μ) (-(2 * μ)) v = -(2 * μ) * (2 * sigmoid v - 1) := by
  unfold vLin; ring

/-- The game `A = [[R, S], [S, R]]`, `B = -Aᵀ` (each matrix from its own agent's perspective). -/
def game (R S : ℝ) : Game := ⟨⟨R, S, S, R⟩, ⟨-R, -S, -S, -R⟩⟩

/-- Matching Pennies as drawn in Figure 3: `R_A = P_A = 1`, `S_A = T_A = -1`, `B = -Aᵀ`. -/
def matchingPennies : Game := game 1 (-1)

/-- The unbiased zero-sum games are the games `game R S`. -/
lemma unbiasedZeroSum_iff_game {G : Game} :
    (G.B.toMatrix = -(G.A.toMatrix)ᵀ ∧ G.A.η = 0 ∧ G.B.η = 0) ↔ ∃ R S : ℝ, G = game R S := by
  constructor
  · rintro ⟨hzs, hη⟩
    obtain ⟨ha, hb⟩ := (unbiased_iff hzs).mp hη
    obtain ⟨h1, h2, h3, h4⟩ := (zeroSum_iff G).mp hzs
    refine ⟨G.A.R, G.A.S, ?_⟩
    obtain ⟨⟨R, S, T, P⟩, ⟨R', S', T', P'⟩⟩ := G
    simp only at ha hb h1 h2 h3 h4
    subst ha hb h1 h2 h3 h4
    rfl
  · rintro ⟨R, S, rfl⟩
    have hzs : (game R S).B.toMatrix = -((game R S).A.toMatrix)ᵀ :=
      (zeroSum_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨hzs, (unbiased_iff hzs).mpr ⟨rfl, rfl⟩⟩

/-! ## Planar curves and the mean value theorem -/

lemma hasDerivAt_fst {γ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ p t) :
    HasDerivAt (fun s => (γ s).1) p.1 t := by
  have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def] using this

lemma hasDerivAt_snd {γ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ p t) :
    HasDerivAt (fun s => (γ s).2) p.2 t := by
  have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def] using this

/-- MVT helper: a function vanishing at `0` with positive derivative on `(0, ∞)` is positive
on `(0, ∞)`. -/
lemma pos_of_deriv_pos {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (h' : ∀ x, 0 < x → 0 < f' x) {c : ℝ} (hc : 0 < c) : 0 < f c := by
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' hc
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have := h' ξ hξ.1
  rw [hξe, h0, sub_zero, sub_zero] at this
  exact (div_pos_iff_of_pos_right hc).mp this

/-- MVT: `f b < f a` if `f' < 0` on `(a, b)`. -/
lemma lt_of_deriv_neg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, f' x < 0) : f b < f a := by
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have := h ξ hξ
  rw [hξe] at this
  have := (div_neg_iff.mp this)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

/-- MVT: `|f b - f a| ≤ C (b - a)` if `|f'| ≤ C`. -/
lemma abs_sub_le_of_abs_deriv_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x, |f' x| ≤ C) : |f b - f a| ≤ C * (b - a) := by
  obtain ⟨ξ, _, hξe⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have hba : 0 < b - a := by linarith
  have e : f b - f a = f' ξ * (b - a) := by rw [hξe]; field_simp
  rw [e, abs_mul, abs_of_pos hba]
  exact mul_le_mul_of_nonneg_right (h ξ) hba.le

/-- MVT: `f b - f a ≤ C (b - a)` if `f' ≤ C` on `(a, b)`. -/
lemma sub_le_of_deriv_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, f' x ≤ C) :
    f b - f a ≤ C * (b - a) := by
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have hba : 0 < b - a := by linarith
  have e : f b - f a = f' ξ * (b - a) := by rw [hξe]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (h ξ hξ) hba.le

/-- `v² + w² > 0` off the origin. -/
lemma normSq_pos {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < z.1 ^ 2 + z.2 ^ 2 := by
  rcases ne_or_eq z.1 0 with h | h
  · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg z.2]
  · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h h2)
    have := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg z.1]

/-- A phase flow of the zero field is the identity. -/
lemma phaseFlow_const_of_field_zero {X : ℝ × ℝ → ℝ × ℝ} (hX : ∀ z, X z = 0)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow X φ) (z : ℝ × ℝ) (t : ℝ) : φ z t = z := by
  have hd : ∀ s, HasDerivAt (φ z) 0 s := fun s => by rw [← hX (φ z s)]; exact (hφ z).2 s
  rw [is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0,
    (hφ z).1]

/-! ## The rotation flow (the log-linear flow of the family) -/

noncomputable def rotFlow (μ : ℝ) (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (z.1 * cos (2 * μ * t) + z.2 * sin (2 * μ * t), z.2 * cos (2 * μ * t) - z.1 * sin (2 * μ * t))

lemma hasDerivAt_rotFlow (μ : ℝ) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (rotFlow μ z)
      (2 * μ * (rotFlow μ z t).2, -(2 * μ) * (rotFlow μ z t).1) t := by
  have hl : HasDerivAt (fun s : ℝ => 2 * μ * s) (2 * μ) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * μ)
  have hc := hl.cos
  have hs := hl.sin
  have h1 := (hc.const_mul z.1).add (hs.const_mul z.2)
  have h2 := (hc.const_mul z.2).sub (hs.const_mul z.1)
  refine (h1.prodMk h2).congr_deriv ?_
  ext <;> simp only [rotFlow] <;> ring

lemma rotFlow_zero (μ : ℝ) (z : ℝ × ℝ) : rotFlow μ z 0 = z := by
  simp [rotFlow]

/-- The rotation field `(v, w) ↦ (2μw, -2μv)`. -/
def rotField (μ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (2 * μ * z.2, -(2 * μ) * z.1)

lemma isPhaseFlow_rotFlow (μ : ℝ) : IsPhaseFlow (rotField μ) (rotFlow μ) :=
  fun z => ⟨rotFlow_zero μ z, fun t => hasDerivAt_rotFlow μ z t⟩

/-- Uniqueness: every solution of the rotation field on `ℝ` is a rotation. -/
lemma eq_rotFlow {μ : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ∀ t, HasDerivAt γ (rotField μ (γ t)) t)
    (t : ℝ) : γ t = rotFlow μ (γ 0) t := by
  set ρ := rotFlow μ (γ 0) with hρ
  set e : ℝ → ℝ := fun s => ((γ s).1 - (ρ s).1) ^ 2 + ((γ s).2 - (ρ s).2) ^ 2 with he_def
  have he : ∀ s, HasDerivAt e 0 s := by
    intro s
    have h1 := hasDerivAt_fst (hγ s)
    have h2 := hasDerivAt_snd (hγ s)
    have r1 := hasDerivAt_fst (hasDerivAt_rotFlow μ (γ 0) s)
    have r2 := hasDerivAt_snd (hasDerivAt_rotFlow μ (γ 0) s)
    have := ((h1.sub r1).pow 2).add ((h2.sub r2).pow 2)
    refine this.congr_deriv ?_
    simp only [rotField, Pi.sub_apply]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt)
    (fun s => (he s).deriv) t 0
  have h0 : e 0 = 0 := by simp [e, ρ, rotFlow_zero]
  have ht : e t = 0 := hconst.trans h0
  simp only [e] at ht
  have q1 := sq_nonneg ((γ t).1 - (ρ t).1)
  have q2 := sq_nonneg ((γ t).2 - (ρ t).2)
  have a1 : ((γ t).1 - (ρ t).1) ^ 2 = 0 := by linarith
  have a2 : ((γ t).2 - (ρ t).2) ^ 2 = 0 := by linarith
  exact Prod.ext (by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp a1])
    (by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.mp a2])

/-- `v² + w²` is conserved by rotations. -/
lemma rotFlow_normSq (μ : ℝ) (z : ℝ × ℝ) (t : ℝ) :
    (rotFlow μ z t).1 ^ 2 + (rotFlow μ z t).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  simp only [rotFlow]
  have := sin_sq_add_cos_sq (2 * μ * t)
  linear_combination (z.1 ^ 2 + z.2 ^ 2) * this

/-- Period `π/|μ|`. -/
lemma rotFlow_add_period {μ : ℝ} (hμ : μ ≠ 0) (z : ℝ × ℝ) (t : ℝ) :
    rotFlow μ z (t + π / |μ|) = rotFlow μ z t := by
  rcases lt_or_gt_of_ne hμ with h | h
  · have e : 2 * μ * (t + π / |μ|) = 2 * μ * t - 2 * π := by
      rw [abs_of_neg h]; field_simp; ring
    simp only [rotFlow, e, cos_sub_two_pi, sin_sub_two_pi]
  · have e : 2 * μ * (t + π / |μ|) = 2 * μ * t + 2 * π := by
      rw [abs_of_pos h]; field_simp
    simp only [rotFlow, e, cos_add_two_pi, sin_add_two_pi]

/-- The return times of a non-constant rotation are exactly the multiples of `π/|μ|`. -/
lemma rotFlow_eq_self_iff {μ : ℝ} (hμ : μ ≠ 0) {z : ℝ × ℝ} (hz : z ≠ 0) (T : ℝ) :
    rotFlow μ z T = z ↔ ∃ n : ℤ, T = n * (π / |μ|) := by
  have hμa : 0 < |μ| := abs_pos.mpr hμ
  constructor
  · intro h
    simp only [rotFlow, Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    set c := cos (2 * μ * T)
    set s := sin (2 * μ * T)
    have k1 : ((c - 1) ^ 2 + s ^ 2) * z.1 = 0 := by linear_combination (c - 1) * h1 - s * h2
    have k2 : ((c - 1) ^ 2 + s ^ 2) * z.2 = 0 := by linear_combination s * h1 + (c - 1) * h2
    have hq : (c - 1) ^ 2 + s ^ 2 = 0 := by
      by_contra hne
      apply hz
      exact Prod.ext ((mul_eq_zero.mp k1).resolve_left hne) ((mul_eq_zero.mp k2).resolve_left hne)
    have hc : c = 1 := by nlinarith [sq_nonneg (c - 1), sq_nonneg s]
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp hc
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · refine ⟨-n, ?_⟩
      rw [abs_of_neg hneg]
      field_simp
      push_cast
      linarith
    · refine ⟨n, ?_⟩
      rw [abs_of_pos hpos]
      field_simp
      linarith
  · rintro ⟨n, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * μ * (n * (π / |μ|)) = m * (2 * π) := by
      rcases lt_or_gt_of_ne hμ with hneg | hpos
      · refine ⟨-n, ?_⟩
        rw [abs_of_neg hneg]; push_cast; field_simp
      · refine ⟨n, ?_⟩
        rw [abs_of_pos hpos]; field_simp
    have hc : cos (2 * μ * (n * (π / |μ|))) = 1 := by rw [hm]; exact cos_int_mul_two_pi m
    have hs : sin (2 * μ * (n * (π / |μ|))) = 0 := by
      rw [hm, show (m : ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring]
      exact sin_int_mul_pi _
    simp only [rotFlow, hc, hs, mul_one, mul_zero, add_zero, sub_zero]

/-- Minimal period. -/
lemma period_le_of_rotFlow_eq_self {μ : ℝ} (hμ : μ ≠ 0) {z : ℝ × ℝ} (hz : z ≠ 0) {T : ℝ}
    (hT : 0 < T) (h : rotFlow μ z T = z) : π / |μ| ≤ T := by
  obtain ⟨n, rfl⟩ := (rotFlow_eq_self_iff hμ hz T).mp h
  have hp : 0 < π / |μ| := div_pos pi_pos (abs_pos.mpr hμ)
  have hn : (0 : ℝ) < n := by
    by_contra hle
    have hle' := not_lt.mp hle
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast hn)
  nlinarith

/-- The orbit of a point under the rotation is the whole circle through it. -/
lemma range_rotFlow {μ : ℝ} (hμ : μ ≠ 0) (z : ℝ × ℝ) :
    range (rotFlow μ z) = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = z.1 ^ 2 + z.2 ^ 2} := by
  ext p
  simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact rotFlow_normSq μ z t
  · intro hp
    by_cases hz : z = 0
    · subst hz
      have h1 : p.1 = 0 := by simp at hp; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have h2 : p.2 = 0 := by simp at hp; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact ⟨0, by simp [rotFlow, h1, h2, Prod.ext_iff]⟩
    · set ρ := z.1 ^ 2 + z.2 ^ 2 with hρ
      have hρpos : 0 < ρ := by
        rcases ne_or_eq z.1 0 with h | h
        · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg z.2]
        · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h h2)
          have := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg z.1]
      set c := (z.1 * p.1 + z.2 * p.2) / ρ
      set s := (z.2 * p.1 - z.1 * p.2) / ρ
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        simp only [c, s]
        field_simp
        linear_combination (z.1 ^ 2 + z.2 ^ 2) * hp
      set x : ℂ := ⟨c, s⟩
      have hx1 : ‖x‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk]
        rw [show c * c + s * s = 1 by nlinarith]
        simp
      have hx0 : x ≠ 0 := by
        intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
      have hcos : cos (Complex.arg x) = c := by
        rw [Complex.cos_arg hx0, hx1, div_one]
      have hsin : sin (Complex.arg x) = s := by
        rw [Complex.sin_arg, hx1, div_one]
      refine ⟨Complex.arg x / (2 * μ), ?_⟩
      have e : 2 * μ * (Complex.arg x / (2 * μ)) = Complex.arg x := by field_simp
      simp only [rotFlow, e, hcos, hsin, Prod.ext_iff]
      simp only [c, s]
      constructor
      · field_simp; ring
      · field_simp; ring


/-! ## `ln cosh` and the Kullback-Leibler sum -/

/-- `cosh (√2 c) < cosh(c)²` for `c > 0`: the fourth-order term that separates the two
invariants. -/
lemma cosh_sqrt_two_mul_lt_sq {c : ℝ} (hc : 0 < c) : cosh (√2 * c) < cosh c ^ 2 := by
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 < √2 := Real.one_lt_sqrt_two
  -- `D c = 1 + cosh (2 c) - 2 cosh (√2 c)`, `D' c = 2 sinh (2c) - 2 √2 sinh (√2 c)`
  set D : ℝ → ℝ := fun x => 1 + cosh (2 * x) - 2 * cosh (√2 * x) with hD
  set D' : ℝ → ℝ := fun x => 2 * sinh (2 * x) - 2 * √2 * sinh (√2 * x) with hD'
  set D'' : ℝ → ℝ := fun x => 4 * cosh (2 * x) - 4 * cosh (√2 * x) with hD''
  have l2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * x) 2 x := fun x => by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have ls : ∀ x : ℝ, HasDerivAt (fun x : ℝ => √2 * x) (√2) x := fun x => by
    simpa using (hasDerivAt_id x).const_mul (√2)
  have dD : ∀ x, HasDerivAt D (D' x) x := by
    intro x
    have := (((l2 x).cosh).const_add 1).sub (((ls x).cosh).const_mul 2)
    refine this.congr_deriv ?_
    simp only [D']; ring
  have dD' : ∀ x, HasDerivAt D' (D'' x) x := by
    intro x
    have := (((l2 x).sinh).const_mul 2).sub (((ls x).sinh).const_mul (2 * √2))
    refine this.congr_deriv ?_
    simp only [D'']
    have : 2 * √2 * (cosh (√2 * x) * √2) = 4 * cosh (√2 * x) := by
      rw [show 2 * √2 * (cosh (√2 * x) * √2) = 2 * (√2 * √2) * cosh (√2 * x) by ring, hs2]
      ring
    rw [this]; ring
  have hD''pos : ∀ x, 0 < x → 0 < D'' x := by
    intro x hx
    simp only [D'']
    have : cosh (√2 * x) < cosh (2 * x) := by
      rw [cosh_lt_cosh, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      nlinarith
    linarith
  have hD'pos : ∀ x, 0 < x → 0 < D' x := fun x hx =>
    pos_of_deriv_pos dD' (by simp [D']) hD''pos hx
  have hDpos := pos_of_deriv_pos dD (by simp [D]; norm_num) hD'pos hc
  simp only [D] at hDpos
  have hsq : cosh (2 * c) = 2 * cosh c ^ 2 - 1 := by
    rw [cosh_two_mul, cosh_sq]; ring
  rw [hsq] at hDpos
  linarith

/-- `splus x = x/2 + ln 2 + ln cosh(x/2)`. -/
lemma splus_eq_log_cosh (x : ℝ) : splus x = x / 2 + Real.log 2 + Real.log (cosh (x / 2)) := by
  unfold splus
  have e : 1 + Real.exp x = Real.exp (x / 2) * (2 * cosh (x / 2)) := by
    rw [cosh_eq]
    have h1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination -h1 - h2
  rw [e, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_mul (by norm_num) (cosh_pos _).ne']
  ring

/-- The linear field of the unbiased zero-sum family:
`v̇ = 2μ (2σ(w) - 1)`, `ẇ = -2μ (2σ(v) - 1)`. -/
noncomputable def linField (μ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (2 * μ * (2 * sigmoid z.2 - 1), -(2 * μ) * (2 * sigmoid z.1 - 1))

/-- `lch x = ln cosh (x/2)`. -/
noncomputable def lch (x : ℝ) : ℝ := Real.log (cosh (x / 2))

lemma lch_eq (x : ℝ) : lch x = splus x - x / 2 - Real.log 2 := by
  rw [lch, splus_eq_log_cosh]; ring

lemma hasDerivAt_lch (x : ℝ) : HasDerivAt lch (sigmoid x - 1 / 2) x := by
  have e : lch = fun x => splus x - x / 2 - Real.log 2 := funext lch_eq
  rw [e]
  have := ((hasDerivAt_splus x).sub ((hasDerivAt_id x).div_const 2)).sub_const (Real.log 2)
  simpa using this

lemma lch_le_iff {x y : ℝ} : lch x ≤ lch y ↔ |x| ≤ |y| := by
  rw [lch, lch, Real.log_le_log_iff (cosh_pos _) (cosh_pos _), cosh_le_cosh, abs_div, abs_div,
    abs_two]
  constructor
  · intro h; linarith
  · intro h; linarith

lemma lch_eq_iff {x y : ℝ} : lch x = lch y ↔ |x| = |y| := by
  constructor
  · intro h; exact le_antisymm (lch_le_iff.mp h.le) (lch_le_iff.mp h.ge)
  · intro h; exact le_antisymm (lch_le_iff.mpr h.le) (lch_le_iff.mpr h.ge)

lemma lch_zero : lch 0 = 0 := by simp [lch]

lemma lch_nonneg (x : ℝ) : 0 ≤ lch x := by
  rw [← lch_zero]; exact lch_le_iff.mpr (by simp)

/-- `lch(v) + lch(w)` is conserved by the linear field of the family. -/
lemma lch_conserved {μ : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ∀ t, HasDerivAt γ (linField μ (γ t)) t)
    (t : ℝ) : lch (γ t).1 + lch (γ t).2 = lch (γ 0).1 + lch (γ 0).2 := by
  have hd : ∀ s, HasDerivAt (fun s => lch (γ s).1 + lch (γ s).2) 0 s := by
    intro s
    have h1 := (hasDerivAt_lch (γ s).1).comp s (hasDerivAt_fst (hγ s))
    have h2 := (hasDerivAt_lch (γ s).2).comp s (hasDerivAt_snd (hγ s))
    refine (h1.add h2).congr_deriv ?_
    simp only [linField]
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- The sign of `μ (2σ(w) - 1)` is the sign of `μ w`. -/
lemma mul_two_sigmoid_sub_one_neg {μ w : ℝ} (h : μ * w < 0) : μ * (2 * sigmoid w - 1) < 0 := by
  have h0 : sigmoid 0 = 1 / 2 := by rw [sigmoid_zero]; norm_num
  rcases lt_or_gt_of_ne (show μ ≠ 0 by rintro rfl; simp at h) with hμ | hμ
  · have hw : 0 < w := by nlinarith
    have := sigmoid_lt hw
    rw [h0] at this
    nlinarith
  · have hw : w < 0 := by nlinarith
    have := sigmoid_lt hw
    rw [h0] at this
    nlinarith

lemma mul_two_sigmoid_sub_one_mono {μ x y : ℝ} (h : μ * x ≤ μ * y) :
    μ * (2 * sigmoid x - 1) ≤ μ * (2 * sigmoid y - 1) := by
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · have hxy : y ≤ x := by nlinarith
    have := sigmoid_le hxy
    nlinarith
  · simp
  · have hxy : x ≤ y := by nlinarith
    have := sigmoid_le hxy
    nlinarith

lemma abs_two_sigmoid_sub_one_le (x : ℝ) : |2 * sigmoid x - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [sigmoid_pos x, sigmoid_lt_one x]

lemma fieldLin_eq {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (z : ℝ × ℝ) : G.fieldLin z = linField G.A.μ z := by
  obtain ⟨h0, h1, h2, h3⟩ := deltas hzs hη
  simp only [Game.fieldLin, decoupled, h0, h1, h2, h3, vLin_family, vLin_family', linField]

/-- `x (2σ(x) - 1) ≥ 0`. -/
lemma mul_two_sigmoid_sub_one_nonneg (x : ℝ) : 0 ≤ x * (2 * sigmoid x - 1) := by
  have h0 : sigmoid 0 = 1 / 2 := by rw [sigmoid_zero]; norm_num
  rcases le_total 0 x with hx | hx
  · have := sigmoid_le hx; rw [h0] at this; nlinarith
  · have := sigmoid_le hx; rw [h0] at this; nlinarith

/-- `x (2σ(x) - 1) > 0` for `x ≠ 0`. -/
lemma mul_two_sigmoid_sub_one_pos {x : ℝ} (hx : x ≠ 0) : 0 < x * (2 * sigmoid x - 1) := by
  have h0 : sigmoid 0 = 1 / 2 := by rw [sigmoid_zero]; norm_num
  rcases lt_or_gt_of_ne hx with hx | hx
  · have := sigmoid_lt hx; rw [h0] at this; nlinarith
  · have := sigmoid_lt hx; rw [h0] at this; nlinarith

/-- The Kullback-Leibler divergence `D_KL[p ‖ q] = Σᵢ pᵢ ln(pᵢ/qᵢ)`. It is used below only for
probability vectors with strictly positive entries (`ofLogOdds_mem`, `barycentre_mem`), so the
convention `Real.log 0 = 0` never enters. -/
noncomputable def klDiv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

/-- The mixed strategy `(σ(v), 1 - σ(v))` with log-odds `v`. -/
noncomputable def ofLogOdds (v : ℝ) : Fin 2 → ℝ := ![sigmoid v, 1 - sigmoid v]

/-- The barycentre `(1/2, 1/2)`. -/
noncomputable def barycentre : Fin 2 → ℝ := ![1 / 2, 1 / 2]

lemma ofLogOdds_mem (v : ℝ) : ofLogOdds v ∈ openSimplex (Fin 2) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact sigmoid_pos v
    · simp only [ofLogOdds]; simp; linarith [sigmoid_lt_one v]
  · simp [ofLogOdds, Fin.sum_univ_two]

lemma barycentre_mem : barycentre ∈ openSimplex (Fin 2) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [barycentre]
  · simp [barycentre, Fin.sum_univ_two]; norm_num

lemma ofLogOdds_zero : ofLogOdds 0 = barycentre := by
  ext i
  fin_cases i <;> norm_num [ofLogOdds, barycentre, sigmoid_zero]

/-- `D_KL[x* ‖ x] = ln cosh(v/2)` for `x* = (1/2, 1/2)`, `x = (σ(v), 1 - σ(v))`. -/
lemma klDiv_barycentre (v : ℝ) :
    klDiv barycentre (ofLogOdds v) = Real.log (cosh (v / 2)) := by
  simp only [klDiv, Fin.sum_univ_two, barycentre, ofLogOdds, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hs := sigmoid_pos v
  have hs1 : 0 < 1 - sigmoid v := by linarith [sigmoid_lt_one v]
  rw [Real.log_div (by norm_num) hs.ne', Real.log_div (by norm_num) hs1.ne', log_sigmoid,
    log_one_sub_sigmoid, splus_eq_log_cosh, splus_eq_log_cosh, neg_div, cosh_neg,
    show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
  ring

/-- The Kullback-Leibler sum `D_KL[x* ‖ x] + D_KL[y* ‖ y]` to the barycentre, as a function of
the log-odds `(v, w)`. -/
noncomputable def klSum (v w : ℝ) : ℝ :=
  klDiv barycentre (ofLogOdds v) + klDiv barycentre (ofLogOdds w)

lemma klSum_eq (v w : ℝ) : klSum v w = lch v + lch w := by
  rw [klSum, klDiv_barycentre, klDiv_barycentre]; rfl

/-- On the circle of radius `r > 0` the Kullback-Leibler sum is larger at `(r/√2, r/√2)` than
at `(r, 0)`. -/
lemma klSum_axis_lt_diag {r : ℝ} (hr : 0 < r) : klSum r 0 < klSum (r / √2) (r / √2) := by
  rw [klSum_eq, klSum_eq, lch_zero, add_zero]
  set c := r / √2 / 2 with hc
  have hcpos : 0 < c := by positivity
  have hsc : √2 * c = r / 2 := by
    have : √2 ≠ 0 := by positivity
    rw [hc]; field_simp
  have key := cosh_sqrt_two_mul_lt_sq hcpos
  rw [hsc] at key
  have hl := Real.log_lt_log (cosh_pos _) key
  rw [Real.log_pow] at hl
  simp only [lch]
  rw [← hc]
  push_cast at hl
  linarith

/-! ## The linear flow of the family: return times and periodicity -/

/-- First quarter of the linear orbit through `(r, 0)`: just after time `0` the opponent
coordinate moves against the sign of `μ`, while `v > 0`. -/
lemma early_sign {μ r T : ℝ} (hμ : μ ≠ 0) (hr : 0 < r) (hT : 0 < T) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (linField μ (γ t)) t) (h0 : γ 0 = (r, 0)) :
    ∃ ε, 0 < ε ∧ ε < T ∧ (∀ t ∈ Icc 0 ε, 0 < (γ t).1) ∧ ∀ t ∈ Ioc 0 ε, μ * (γ t).2 < 0 := by
  have hv0 : 0 < (γ 0).1 := by rw [h0]; exact hr
  have hcont : ContinuousAt (fun s => (γ s).1) 0 := (hasDerivAt_fst (hγ 0)).continuousAt
  obtain ⟨δ, hδ, hδv⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (lt_mem_nhds hv0))
  refine ⟨min (δ / 2) (T / 2), by positivity, by
    have := min_le_right (δ / 2) (T / 2); linarith, ?_, ?_⟩
  · intro t ht
    apply hδv
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have := min_le_left (δ / 2) (T / 2); linarith [ht.2]
  · intro t ht
    have hpos : ∀ x ∈ Ioo 0 t, 0 < (γ x).1 := by
      intro x hx
      apply hδv
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      have := min_le_left (δ / 2) (T / 2); linarith [ht.2, hx.2]
    have hu : ∀ x, HasDerivAt (fun s => μ * (γ s).2)
        (μ * (-(2 * μ) * (2 * sigmoid (γ x).1 - 1))) x := fun x =>
      (hasDerivAt_snd (hγ x)).const_mul μ
    have := lt_of_deriv_neg ht.1 hu (fun x hx => by
      have h1 := hpos x hx
      have h2 : (1:ℝ) / 2 < sigmoid (γ x).1 := by
        have := sigmoid_lt h1; rwa [sigmoid_zero, show (2:ℝ)⁻¹ = 1 / 2 by norm_num] at this
      have h3 : 0 < μ * μ := mul_self_pos.mpr hμ
      nlinarith)
    simpa [h0] using this

/-- **The linear return time is at least `2r/|μ|`.** A solution of the linear field of the
unbiased zero-sum family through `(r, 0)`, `r > 0`, that is back at `(r, 0)` at time `T > 0`
has `T ≥ 2r/|μ|`. -/
theorem return_time_ge {μ r T : ℝ} (hμ : μ ≠ 0) (hr : 0 < r) (hT : 0 < T) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (linField μ (γ t)) t) (h0 : γ 0 = (r, 0)) (hTr : γ T = (r, 0)) :
    2 * r / |μ| ≤ T := by
  set v : ℝ → ℝ := fun s => (γ s).1 with hv_def
  set w : ℝ → ℝ := fun s => (γ s).2 with hw_def
  have hv : ∀ t, HasDerivAt v (2 * μ * (2 * sigmoid (w t) - 1)) t := fun t =>
    hasDerivAt_fst (hγ t)
  have hw : ∀ t, HasDerivAt w (-(2 * μ) * (2 * sigmoid (v t) - 1)) t := fun t =>
    hasDerivAt_snd (hγ t)
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have hcons : ∀ t, lch (v t) + lch (w t) = lch r := by
    intro t
    have := lch_conserved hγ t
    simp only [h0, lch_zero, add_zero] at this
    exact this
  obtain ⟨ε, hε, hεT, -, hεu⟩ := early_sign hμ hr hT hγ h0
  -- the first return of `w` to `0` after `ε`
  set S : Set ℝ := Icc ε T ∩ w ⁻¹' {0} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_singleton.preimage hwc)
  have hTS : T ∈ S := ⟨⟨hεT.le, le_rfl⟩, by simp [w, hTr]⟩
  have hSb : BddBelow S := ⟨ε, fun x hx => hx.1.1⟩
  set t₁ := sInf S with ht₁
  have ht₁S : t₁ ∈ S := hSc.csInf_mem ⟨T, hTS⟩ hSb
  have ht₁le : ∀ x ∈ S, t₁ ≤ x := fun x hx => csInf_le hSb hx
  have hεt₁ : ε ≤ t₁ := ht₁S.1.1
  have ht₁T : t₁ ≤ T := ht₁S.1.2
  have hwt₁ : w t₁ = 0 := ht₁S.2
  -- `μ w < 0` on `(0, t₁)`
  have hneg : ∀ t ∈ Ioo 0 t₁, μ * w t < 0 := by
    intro t ht
    rcases le_or_gt t ε with hte | hte
    · exact hεu t ⟨ht.1, hte⟩
    · by_contra hge
      have hge' : 0 ≤ μ * w t := not_lt.mp hge
      have hu_cont : ContinuousOn (fun s => μ * w s) (Icc ε t) :=
        (continuous_const.mul hwc).continuousOn
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hte.le hu_cont
        ⟨(hεu ε ⟨hε, le_rfl⟩).le, hge'⟩
      have hws : w s = 0 := by
        rcases mul_eq_zero.mp hs0 with h | h
        · exact absurd h hμ
        · exact h
      have := ht₁le s ⟨⟨hs.1, hs.2.trans (ht.2.le.trans ht₁T)⟩, hws⟩
      linarith [hs.2, ht.2]
  -- so `v` decreases on `[0, t₁]`, and `v t₁ = -r`
  have hvt₁ : v t₁ < r := by
    have := lt_of_deriv_neg (lt_of_lt_of_le hε hεt₁) hv (fun x hx => by
      have := mul_two_sigmoid_sub_one_neg (hneg x hx); linarith)
    simpa [v, h0] using this
  have hvt₁' : v t₁ = -r := by
    have h := hcons t₁
    rw [hwt₁, lch_zero, add_zero, lch_eq_iff, abs_of_pos hr] at h
    rcases abs_eq hr.le |>.mp h with h' | h'
    · linarith
    · exact h'
  have ht₁T' : t₁ < T := by
    rcases lt_or_eq_of_le ht₁T with h | h
    · exact h
    · exfalso
      have : v T = r := by simp [v, hTr]
      rw [← h] at this; linarith
  -- the speed of `v` is at most `2|μ|`
  have hspeed : ∀ t, |2 * μ * (2 * sigmoid (w t) - 1)| ≤ 2 * |μ| := by
    intro t
    rw [abs_mul, abs_mul, abs_two]
    have := abs_two_sigmoid_sub_one_le (w t)
    have : 0 ≤ |μ| := abs_nonneg μ
    nlinarith
  have e1 := abs_sub_le_of_abs_deriv_le (lt_of_lt_of_le hε hεt₁) hv hspeed
  have e2 := abs_sub_le_of_abs_deriv_le ht₁T' hv hspeed
  have hv0 : v 0 = r := by simp [v, h0]
  have hvT : v T = r := by simp [v, hTr]
  rw [hvt₁', hv0, show -r - r = -(2 * r) by ring, abs_neg, abs_of_pos (by linarith)] at e1
  rw [hvt₁', hvT, show r - -r = 2 * r by ring, abs_of_pos (by linarith)] at e2
  have hμa : 0 < |μ| := abs_pos.mpr hμ
  rw [div_le_iff₀ hμa]
  nlinarith


/-- On the orbit through `(r, 0)`, `|v| ≤ r` and `|w| ≤ r`. -/
lemma abs_le_of_conserved {μ r : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (linField μ (γ t)) t) (h0 : γ 0 = (r, 0)) (t : ℝ) :
    |(γ t).1| ≤ |r| ∧ |(γ t).2| ≤ |r| := by
  have h := lch_conserved hγ t
  rw [h0] at h
  simp only [lch_zero, add_zero] at h
  exact ⟨lch_le_iff.mp (by linarith [lch_nonneg (γ t).2]),
    lch_le_iff.mp (by linarith [lch_nonneg (γ t).1])⟩

/-- The linear orbit through `(r, 0)` reaches the axis `v = 0` on the side `μ w < 0`. -/
lemma exists_quarter_time {μ r : ℝ} (hμ : μ ≠ 0) (hr : 0 < r) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (linField μ (γ t)) t) (h0 : γ 0 = (r, 0)) :
    ∃ τ, 0 < τ ∧ (γ τ).1 = 0 ∧ μ * (γ τ).2 < 0 := by
  set v : ℝ → ℝ := fun s => (γ s).1 with hv_def
  set w : ℝ → ℝ := fun s => (γ s).2 with hw_def
  have hv : ∀ t, HasDerivAt v (2 * μ * (2 * sigmoid (w t) - 1)) t := fun t =>
    hasDerivAt_fst (hγ t)
  have hu : ∀ t, HasDerivAt (fun s => μ * w s) (μ * (-(2 * μ) * (2 * sigmoid (v t) - 1))) t :=
    fun t => (hasDerivAt_snd (hγ t)).const_mul μ
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hμμ : 0 < μ * μ := mul_self_pos.mpr hμ
  -- `μ w` decreases while `v > 0`
  have hu_neg : ∀ t, 0 < v t → μ * (-(2 * μ) * (2 * sigmoid (v t) - 1)) < 0 := by
    intro t ht
    have h2 : (1:ℝ) / 2 < sigmoid (v t) := by
      have := sigmoid_lt ht; rwa [sigmoid_zero, show (2:ℝ)⁻¹ = 1 / 2 by norm_num] at this
    nlinarith
  obtain ⟨ε, hε, -, hεv, hεu⟩ := early_sign hμ hr one_pos hγ h0
  have hvε : 0 < v ε := hεv ε ⟨hε.le, le_rfl⟩
  have huε : μ * w ε < 0 := hεu ε ⟨hε, le_rfl⟩
  set a := 2 * μ * (2 * sigmoid (w ε) - 1) with ha
  have ha_neg : a < 0 := by
    have := mul_two_sigmoid_sub_one_neg huε; simp only [a]; linarith
  set K := ε + (r + 1) / (-a) with hK
  have hεK : ε < K := by
    have : 0 < (r + 1) / (-a) := div_pos (by linarith) (by linarith)
    linarith
  -- `v` must reach `0` before `K`
  have hreach : ∃ t ∈ Icc ε K, v t ≤ 0 := by
    by_contra hno
    push Not at hno
    have hmono : ∀ t ∈ Icc ε K, μ * w t ≤ μ * w ε := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [h]
      · exact (lt_of_deriv_neg h hu (fun x hx =>
          hu_neg x (hno x ⟨hx.1.le, hx.2.le.trans ht.2⟩))).le
    have hdec := sub_le_of_deriv_le (C := a) hεK hv (fun x hx => by
      have := mul_two_sigmoid_sub_one_mono (hmono x ⟨hx.1.le, hx.2.le⟩)
      rw [ha]; linarith)
    have hvK := hno K ⟨hεK.le, le_rfl⟩
    have hvεr : v ε ≤ r := by
      have := (abs_le_of_conserved hγ h0 ε).1
      rw [abs_of_pos hr] at this
      exact (le_abs_self _).trans this
    have : a * (K - ε) = -(r + 1) := by
      have ha0 : a ≠ 0 := ha_neg.ne
      rw [hK, add_sub_cancel_left, mul_div_assoc', div_eq_iff (neg_ne_zero.mpr ha0)]
      ring
    linarith
  obtain ⟨t₂, ht₂, hvt₂⟩ := hreach
  set S : Set ℝ := Icc ε K ∩ v ⁻¹' {0} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_singleton.preimage hvc)
  have hSne : S.Nonempty := by
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht₂.1 hvc.continuousOn ⟨hvt₂, hvε.le⟩
    exact ⟨s, ⟨hs.1, hs.2.trans ht₂.2⟩, hs0⟩
  have hSb : BddBelow S := ⟨ε, fun x hx => hx.1.1⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem hSne hSb
  have hτle : ∀ x ∈ S, τ ≤ x := fun x hx => csInf_le hSb hx
  have hvτ : v τ = 0 := hτS.2
  have hετ : ε < τ := by
    rcases eq_or_lt_of_le hτS.1.1 with h | h
    · exfalso; rw [← h] at hvτ; linarith
    · exact h
  have hpos : ∀ x ∈ Ioo ε τ, 0 < v x := by
    intro x hx
    by_contra hle
    have hle' : v x ≤ 0 := not_lt.mp hle
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hx.1.le hvc.continuousOn ⟨hle', hvε.le⟩
    have := hτle s ⟨⟨hs.1, hs.2.trans (hx.2.le.trans hτS.1.2)⟩, hs0⟩
    linarith [hs.2, hx.2]
  have huτ := lt_of_deriv_neg hετ hu (fun x hx => hu_neg x (hpos x hx))
  exact ⟨τ, hε.trans hετ, hvτ, by linarith⟩

/-- The quarter turn `ρ_s(v, w) = (s w, -s v)`; for `s = 1` it is clockwise. -/
def quarter (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (s * z.2, -(s * z.1))

lemma quarter_quarter {s : ℝ} (hs : s * s = 1) (z : ℝ × ℝ) :
    quarter s (quarter s z) = -z := by
  simp only [quarter, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg]
  constructor
  · linear_combination (-z.1) * hs
  · linear_combination (-z.2) * hs

lemma two_sigmoid_mul_sub_one {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    2 * sigmoid (s * x) - 1 = s * (2 * sigmoid x - 1) := by
  rcases hs with rfl | rfl
  · simp
  · rw [neg_one_mul, sigmoid_neg]; ring

/-- The linear field of the family commutes with the quarter turns. -/
lemma linField_quarter (μ : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℝ × ℝ) :
    linField μ (quarter s z) = quarter s (linField μ z) := by
  simp only [linField, quarter, Prod.ext_iff]
  rw [show -(s * z.1) = (-s) * z.1 by ring, two_sigmoid_mul_sub_one hs,
    two_sigmoid_mul_sub_one (show -s = 1 ∨ -s = -1 by
      rcases hs with rfl | rfl
      · right; rfl
      · left; ring)]
  constructor <;> ring

lemma hasDerivAt_quarter {γ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {t : ℝ} (s : ℝ) (h : HasDerivAt γ p t) :
    HasDerivAt (fun x => quarter s (γ x)) (quarter s p) t := by
  have h1 := (hasDerivAt_snd h).const_mul s
  have h2 := ((hasDerivAt_fst h).const_mul s).neg
  exact h1.prodMk h2

lemma lipschitz_linField (μ : ℝ) : ∃ K, LipschitzWith K (linField μ) := by
  have e : linField μ = fun z => (vLin (-(2 * μ)) (2 * μ) z.2, vLin (2 * μ) (-(2 * μ)) z.1) := by
    funext z
    simp only [linField, vLin, Prod.ext_iff]
    constructor <;> ring
  rw [e]
  exact ⟨_, ((lipschitzWith_vLin _ _).comp LipschitzWith.prod_snd).prodMk
    ((lipschitzWith_vLin _ _).comp LipschitzWith.prod_fst)⟩

/-- Global uniqueness for the linear field of the family. -/
lemma linField_unique {μ : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h₁ : ∀ t, HasDerivAt γ₁ (linField μ (γ₁ t)) t)
    (h₂ : ∀ t, HasDerivAt γ₂ (linField μ (γ₂ t)) t) {t₀ : ℝ} (h : γ₁ t₀ = γ₂ t₀) :
    γ₁ = γ₂ := by
  obtain ⟨K, hK⟩ := lipschitz_linField μ
  exact ODE_solution_unique_univ (v := fun _ => linField μ) (s := fun _ => univ)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨h₁ t, trivial⟩) (fun t => ⟨h₂ t, trivial⟩) h

/-- **The linear orbit through `(r, 0)` is periodic.** -/
theorem linear_periodic {μ r : ℝ} (hμ : μ ≠ 0) (hr : 0 < r) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (linField μ (γ t)) t) (h0 : γ 0 = (r, 0)) :
    ∃ T, 0 < T ∧ ∀ t, γ (t + T) = γ t := by
  obtain ⟨τ, hτ, hvτ, huτ⟩ := exists_quarter_time hμ hr hγ h0
  set s : ℝ := if 0 < μ then 1 else -1 with hs_def
  have hs : s = 1 ∨ s = -1 := by
    by_cases h : 0 < μ
    · left; simp [s, h]
    · right; simp [s, h]
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hwτ : |(γ τ).2| = r := by
    have h := lch_conserved hγ τ
    rw [h0, hvτ] at h
    simp only [lch_zero, zero_add, add_zero] at h
    rw [← abs_of_pos hr]; exact lch_eq_iff.mp h
  have hγτ : γ τ = quarter s (γ 0) := by
    rw [h0]
    simp only [quarter, mul_zero, Prod.ext_iff]
    refine ⟨hvτ, ?_⟩
    by_cases h : 0 < μ
    · have hw : (γ τ).2 < 0 := by nlinarith
      rw [abs_of_neg hw] at hwτ
      simp only [s, h, ite_true]; linarith
    · have hμn : μ < 0 := lt_of_le_of_ne (not_lt.mp h) hμ
      have hw : 0 < (γ τ).2 := by nlinarith
      rw [abs_of_pos hw] at hwτ
      simp only [s, h, ite_false]; linarith
  have hshift : (fun t => γ (t + τ)) = fun t => quarter s (γ t) := by
    apply linField_unique (t₀ := 0)
    · intro t
      exact (hγ (t + τ)).comp_add_const t τ
    · intro t
      rw [linField_quarter μ hs]
      exact hasDerivAt_quarter s (hγ t)
    · simpa using hγτ
  have hstep : ∀ t, γ (t + τ) = quarter s (γ t) := fun t => congrFun hshift t
  refine ⟨4 * τ, by linarith, fun t => ?_⟩
  have e4 : t + 4 * τ = (((t + τ) + τ) + τ) + τ := by ring
  rw [e4, hstep, hstep, hstep, hstep, quarter_quarter hss, quarter_quarter hss, neg_neg]

end ZeroSum

open ZeroSum

/-! ## Corollary 3.2: the unbiased zero-sum family -/

/-- Corollary 3.2, "so that `μ_B = -μ_A`": this identity follows from `B = -Aᵀ` alone; it does
not need the unbiasedness. -/
theorem cor_3_2_mu_B {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ) : G.B.μ = -G.A.μ :=
  mu_B_eq hzs

/-- Corollary 3.2, "(`η_A = η_B = 0` and `B = -Aᵀ`, ...; equivalently `T_A = S_A` and
`P_A = R_A`, a two-parameter family containing Matching Pennies)": for a zero-sum game the two
biases vanish if and only if `T_A = S_A` and `P_A = R_A`. -/
theorem cor_3_2_unbiased_iff {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ) :
    (G.A.η = 0 ∧ G.B.η = 0) ↔ (G.A.T = G.A.S ∧ G.A.P = G.A.R) :=
  unbiased_iff hzs

/-- Corollary 3.2, "a two-parameter family containing Matching Pennies": the unbiased zero-sum
games are exactly the games `A = [[R, S], [S, R]]`, `B = -Aᵀ`; Matching Pennies is `R = 1`,
`S = -1`. In this family `μ_A = (R_A - S_A)/2`. -/
theorem cor_3_2_family {G : Game} :
    (G.B.toMatrix = -(G.A.toMatrix)ᵀ ∧ G.A.η = 0 ∧ G.B.η = 0) ↔ ∃ R S : ℝ, G = game R S :=
  unbiasedZeroSum_iff_game

/-- In the unbiased zero-sum family, `μ_A = (R_A - S_A)/2`, so the hypothesis
`μ_A = (R_A - S_A)/2 ≠ 0` of Corollary 3.2 is the condition `R_A ≠ S_A`. -/
theorem cor_3_2_mu_A {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) : G.A.μ = (G.A.R - G.A.S) / 2 ∧ (G.A.μ ≠ 0 ↔ G.A.R ≠ G.A.S) :=
  ⟨mu_A_eq hzs hη, by rw [mu_A_eq hzs hη]; constructor <;> intro h h' <;> apply h <;> linarith⟩

/-- After Definition 3.1, "the matching-pennies family of Corollary 3.2, where topological
equivalence holds": every unbiased zero-sum game lies in `ℰ`, the
complement of the set `𝒟` of Theorem 3.1 (for `R_A ≠ S_A` both agents have `Δ₀ Δ₁ < 0`; for
`R_A = S_A` both are fully indifferent). -/
theorem cor_3_2_not_InD {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) : ¬ G.InD := by
  obtain ⟨h0, h1, h2, h3⟩ := deltas hzs hη
  have hsq : 0 ≤ G.A.μ * G.A.μ := mul_self_nonneg _
  simp only [Game.InD, Payoffs.CondP, h0, h1, h2, h3, not_or, not_and, not_lt]
  refine ⟨⟨by nlinarith, fun h => ?_⟩, ⟨by nlinarith, fun h => ?_⟩⟩
  · have : G.A.μ = 0 := by nlinarith
    rw [this]; simp
  · have : G.A.μ = 0 := by nlinarith
    rw [this]; simp

/-- The hypothesis `μ_A = (R_A - S_A)/2 ≠ 0` of Corollary 3.2 cannot be dropped: it does not
follow from `η_A = η_B = 0` and `B = -Aᵀ`. The game `A = [[1, 1], [1, 1]]`, `B = -Aᵀ` is unbiased
and zero-sum with `μ_A = μ_B = 0`; both agents are fully indifferent, every point of `ℝ²` is a
rest point of both fields, and every phase flow of the log-linear field is the identity. So
every positive time is a period of every orbit, no orbit has a positive minimal period, and the
clause "with period `T = π/|μ_A|`" has no content (Lean reads `π/|0|` as `0`). -/
theorem cor_3_2_degenerate :
    ∃ G : Game, G.B.toMatrix = -(G.A.toMatrix)ᵀ ∧ G.A.η = 0 ∧ G.B.η = 0 ∧
      G.A.μ = 0 ∧ G.B.μ = 0 ∧ (∀ z, G.fieldLog z = 0) ∧ (∀ z, G.fieldLin z = 0) ∧
      IsPhaseFlow G.fieldLog (fun z _ => z) ∧
      ∀ φ, IsPhaseFlow G.fieldLog φ → ∀ z t, φ z t = z := by
  have hG := (unbiasedZeroSum_iff_game (G := game 1 1)).mpr ⟨1, 1, rfl⟩
  have hμ : (game 1 1).A.μ = 0 := by rw [mu_A_eq hG.1 hG.2]; simp [game]
  have hlog : ∀ z, (game 1 1).fieldLog z = 0 := by
    intro z; rw [fieldLog_eq hG.1 hG.2, hμ]; simp
  refine ⟨game 1 1, hG.1, hG.2.1, hG.2.2, hμ, by rw [mu_B_eq hG.1, hμ, neg_zero], hlog, ?_,
    ?_, ?_⟩
  · intro z; rw [fieldLin_eq hG.1 hG.2, hμ]; simp [linField]
  · intro z
    refine ⟨rfl, fun t => ?_⟩
    rw [hlog]; exact hasDerivAt_const t z
  · intro φ hφ z t
    exact phaseFlow_const_of_field_zero hlog hφ z t

/-! The hypothesis `μ_A = (R_A - S_A)/2 ≠ 0` of Corollary 3.2 is `G.A.μ ≠ 0`; by `cor_3_2_mu_A`
it is the condition `R_A ≠ S_A`, and it cannot be dropped (`cor_3_2_degenerate`). The clauses
`μ_B = -μ_A` and the equivalence with `T_A = S_A`, `P_A = R_A` hold without it
(`cor_3_2_mu_B`, `cor_3_2_unbiased_iff`). -/

/-- **Corollary 3.2** (Isochronous zero-sum cycling).
"For an unbiased zero-sum game (`η_A = η_B = 0` and `B = -Aᵀ`, so that `μ_B = -μ_A`;
equivalently `T_A = S_A` and `P_A = R_A`, a two-parameter family containing Matching Pennies)
with `μ_A = (R_A - S_A)/2 ≠ 0`, the system (9) reduces to an exact harmonic oscillator,
`v̇ = 2μ_A w`, `ẇ = -2μ_A v`, hence `v̈ = -4μ_A² v`, with period `T = π/|μ_A|` independent of
amplitude, i.e., the log-linear centre is isochronous."

Delivered: `μ_B = -μ_A ≠ 0`; `T_A = S_A`, `P_A = R_A`; `μ_A = (R_A - S_A)/2`; the field;
`v̈ = -4μ_A² v` along every solution; the rotation
`φ((v₀, w₀), t) = (v₀ cos 2μ_A t + w₀ sin 2μ_A t, w₀ cos 2μ_A t - v₀ sin 2μ_A t)` is a phase flow
and every solution on `ℝ` is of this form; every solution has period `π/|μ_A|`; along every
non-constant solution the return times are exactly the integer multiples of `π/|μ_A|` (so the
minimal period is `π/|μ_A|` for every amplitude); the only rest point is the barycentre
`(0, 0)`. -/
theorem cor_3_2 {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (hμ : G.A.μ ≠ 0) :
    (G.B.μ = -G.A.μ ∧ G.B.μ ≠ 0) ∧ (G.A.T = G.A.S ∧ G.A.P = G.A.R) ∧
    G.A.μ = (G.A.R - G.A.S) / 2 ∧
    (∀ v w, G.fieldLog (v, w) = (2 * G.A.μ * w, -(2 * G.A.μ) * v)) ∧
    (∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (G.fieldLog (γ t)) t) →
      ∀ t, HasDerivAt (deriv fun s => (γ s).1) (-4 * G.A.μ ^ 2 * (γ t).1) t) ∧
    IsPhaseFlow G.fieldLog (rotFlow G.A.μ) ∧
    (∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (G.fieldLog (γ t)) t) →
      ∀ t, γ t = rotFlow G.A.μ (γ 0) t) ∧
    (∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (G.fieldLog (γ t)) t) →
      ∀ t, γ (t + π / |G.A.μ|) = γ t) ∧
    (∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (G.fieldLog (γ t)) t) → γ 0 ≠ 0 →
      ∀ T, γ T = γ 0 ↔ ∃ n : ℤ, T = n * (π / |G.A.μ|)) ∧
    (∀ z, G.fieldLog z = 0 ↔ z = 0) := by
  have hF := fieldLog_eq hzs hη
  have hsol : ∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (G.fieldLog (γ t)) t) →
      ∀ t, γ t = rotFlow G.A.μ (γ 0) t := fun γ hγ =>
    eq_rotFlow (fun t => by have h := hγ t; rw [hF] at h; exact h)
  refine ⟨⟨mu_B_eq hzs, by rw [mu_B_eq hzs]; exact neg_ne_zero.mpr hμ⟩,
    (unbiased_iff hzs).mp hη, mu_A_eq hzs hη, fun v w => hF (v, w), ?_, ?_, hsol, ?_, ?_, ?_⟩
  · intro γ hγ t
    have hd : deriv (fun s => (γ s).1) = fun s => 2 * G.A.μ * (γ s).2 := by
      funext s
      have := hasDerivAt_fst (hγ s)
      rw [hF] at this
      exact this.deriv
    rw [hd]
    have := (hasDerivAt_snd (hγ t)).const_mul (2 * G.A.μ)
    rw [hF] at this
    refine this.congr_deriv ?_
    simp only
    ring
  · intro z
    refine ⟨rotFlow_zero _ z, fun t => ?_⟩
    rw [hF]; exact hasDerivAt_rotFlow _ z t
  · intro γ hγ t
    rw [hsol γ hγ (t + _), hsol γ hγ t, rotFlow_add_period hμ]
  · intro γ hγ h0 T
    rw [hsol γ hγ T]
    exact rotFlow_eq_self_iff hμ h0 T
  · intro z
    rw [hF]
    have h2 : (2 * G.A.μ) ≠ 0 := mul_ne_zero two_ne_zero hμ
    constructor
    · intro h
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
      have h1 : z.1 = 0 := by
        have : (2 * G.A.μ) * z.1 = 0 := by linarith [h.2]
        exact (mul_eq_zero.mp this).resolve_left h2
      exact Prod.ext h1 ((mul_eq_zero.mp h.1).resolve_left h2)
    · rintro rfl; simp

/-- Corollary 3.2, "period `T = π/|μ_A|` independent of amplitude": every non-constant solution
of the log-linear field of an unbiased zero-sum game with `μ_A ≠ 0` has minimal period
`π/|μ_A|`. -/
theorem cor_3_2_min_period {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (hμ : G.A.μ ≠ 0) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (G.fieldLog (γ t)) t) (h0 : γ 0 ≠ 0) :
    (∀ t, γ (t + π / |G.A.μ|) = γ t) ∧ ∀ T, 0 < T → γ T = γ 0 → π / |G.A.μ| ≤ T := by
  obtain ⟨-, -, -, -, -, -, hsol, hper, -, -⟩ := cor_3_2 hzs hη hμ
  refine ⟨hper γ hγ, fun T hT hTr => ?_⟩
  rw [hsol γ hγ T] at hTr
  exact period_le_of_rotFlow_eq_self hμ h0 hT hTr

/-! ## The Hamiltonian of the unbiased zero-sum family (Section 3.4) -/

/-- Section 3.4: "For unbiased zero-sum games (`B = -Aᵀ`, `η = 0`), the identity
`μ_B = -μ_A` reduces the Hamiltonian to a squared Euclidean distance in the `(v, w)` plane,
`H(v, w) ∝ ‖v - v*‖² + ‖w - w*‖²`." Here `(v*, w*) = (0, 0)` and the factor is `μ_A`; the
dilogarithm terms of `Game.hamLog` drop out because `η_A = η_B = 0`. -/
theorem zeroSum_hamLog_eq {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (v w : ℝ) : G.hamLog v w = G.A.μ * (v ^ 2 + w ^ 2) := by
  simp only [Game.hamLog, hη.1, hη.2, mu_B_eq hzs]
  ring

/-- Section 3.4: "The orbits are circles centred on the equilibrium." Along every
solution of the log-linear field of an unbiased zero-sum game, `v² + w²` is constant; for
`μ_A ≠ 0` the orbit of every point `z` under any phase flow is the whole circle through `z`
centred at the rest point `(0, 0)`. -/
theorem zeroSum_log_orbit_eq_circle {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) :
    (∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (G.fieldLog (γ t)) t) →
      ∀ t, (γ t).1 ^ 2 + (γ t).2 ^ 2 = (γ 0).1 ^ 2 + (γ 0).2 ^ 2) ∧
    (G.A.μ ≠ 0 → ∀ φ, IsPhaseFlow G.fieldLog φ →
      ∀ z, Set.range (φ z) = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = z.1 ^ 2 + z.2 ^ 2}) := by
  have hF := fieldLog_eq hzs hη
  have hsol : ∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (G.fieldLog (γ t)) t) →
      ∀ t, γ t = rotFlow G.A.μ (γ 0) t := fun γ hγ =>
    eq_rotFlow (fun t => by have h := hγ t; rw [hF] at h; exact h)
  refine ⟨fun γ hγ t => by rw [hsol γ hγ t]; exact rotFlow_normSq _ _ t, fun hμ φ hφ z => ?_⟩
  have : φ z = rotFlow G.A.μ z := by
    funext t
    rw [hsol (φ z) (hφ z).2 t, (hφ z).1]
  rw [this, range_rotFlow hμ]

/-! ## The Kullback-Leibler sum (Section 3.4) -/

/-- Section 3.4: "In log-odds coordinates the sum equals `ln cosh(v/2) + ln cosh(w/2)`".
Exactly, with no additive constant: `D_KL[x* ‖ x] = ln cosh(v/2)` for `x* = (1/2, 1/2)` and
`x = (σ(v), 1 - σ(v))`. The barycentre is the rest point of the unbiased zero-sum family. -/
theorem zeroSum_klDiv_eq (v : ℝ) :
    klDiv barycentre (ofLogOdds v) = Real.log (cosh (v / 2)) ∧ ofLogOdds 0 = barycentre ∧
    ofLogOdds v ∈ openSimplex (Fin 2) ∧ barycentre ∈ openSimplex (Fin 2) :=
  ⟨klDiv_barycentre v, ofLogOdds_zero, ofLogOdds_mem v, barycentre_mem⟩

/-- Section 3.4: the linear zero-sum replicator dynamics conserve "the sum of
Kullback-Leibler divergences to the equilibrium, `D_KL[x* ‖ x] + D_KL[y* ‖ y]`". For the
unbiased zero-sum family, `H_Lin = 4 μ_A (D_KL[x* ‖ x] + D_KL[y* ‖ y]) + 8 μ_A ln 2`, and both
are conserved by the linear flow. -/
theorem zeroSum_hamLin_eq_klSum {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) :
    (∀ v w, G.hamLin v w = 4 * G.A.μ * klSum v w + 8 * G.A.μ * Real.log 2) ∧
    ∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (G.fieldLin (γ t)) t) →
      ∀ t, klSum (γ t).1 (γ t).2 = klSum (γ 0).1 (γ 0).2 ∧
        G.hamLin (γ t).1 (γ t).2 = G.hamLin (γ 0).1 (γ 0).2 := by
  have hH : ∀ v w, G.hamLin v w = 4 * G.A.μ * klSum v w + 8 * G.A.μ * Real.log 2 := by
    intro v w
    obtain ⟨-, h1, -, h3⟩ := deltas hzs hη
    simp only [Game.hamLin, mu_B_eq hzs, h1, h3, klSum_eq, lch]
    have e1 := splus_eq_log_cosh v
    have e2 := splus_eq_log_cosh w
    simp only [splus] at e1 e2
    rw [e1, e2]
    ring
  refine ⟨hH, fun γ hγ t => ?_⟩
  have hγ' : ∀ t, HasDerivAt γ (linField G.A.μ (γ t)) t := fun t => by
    rw [← fieldLin_eq hzs hη]; exact hγ t
  have hk : klSum (γ t).1 (γ t).2 = klSum (γ 0).1 (γ 0).2 := by
    rw [klSum_eq, klSum_eq]; exact lch_conserved hγ' t
  exact ⟨hk, by rw [hH, hH, hk]⟩

/-- Section 3.4: the Kullback-Leibler sum "is not constant along the circular
orbits". On every circle `v² + w² = r²`, `r > 0`, it is strictly larger at `(r/√2, r/√2)` than
at `(r, 0)`. -/
theorem zeroSum_klSum_not_const_on_circle {r : ℝ} (hr : 0 < r) :
    (r / √2) ^ 2 + (r / √2) ^ 2 = r ^ 2 + 0 ^ 2 ∧ klSum r 0 < klSum (r / √2) (r / √2) :=
  ⟨by rw [div_pow, Real.sq_sqrt (by norm_num)]; ring, klSum_axis_lt_diag hr⟩

/-- Section 3.4: "the Kullback-Leibler sum is not conserved by the log-linear flow".
Along every non-constant solution of the log-linear field of an unbiased zero-sum game with
`μ_A ≠ 0`, the Kullback-Leibler sum takes two different values. -/
theorem zeroSum_klSum_not_conserved_log {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (hμ : G.A.μ ≠ 0) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (G.fieldLog (γ t)) t) (h0 : γ 0 ≠ 0) :
    ∃ t₁ t₂, klSum (γ t₁).1 (γ t₁).2 < klSum (γ t₂).1 (γ t₂).2 := by
  have hF := fieldLog_eq hzs hη
  have hsol : ∀ t, γ t = rotFlow G.A.μ (γ 0) t :=
    eq_rotFlow (fun t => by have h := hγ t; rw [hF] at h; exact h)
  set ρ := (γ 0).1 ^ 2 + (γ 0).2 ^ 2 with hρ
  have hρpos : 0 < ρ := normSq_pos h0
  set r := √ρ with hr_def
  have hr : 0 < r := Real.sqrt_pos.mpr hρpos
  have hr2 : r ^ 2 = ρ := Real.sq_sqrt hρpos.le
  have hrange := range_rotFlow hμ (γ 0)
  have hp1 : (r, (0:ℝ)) ∈ Set.range (rotFlow G.A.μ (γ 0)) := by
    rw [hrange]; show r ^ 2 + 0 ^ 2 = _; rw [hr2]; ring
  have hp2 : (r / √2, r / √2) ∈ Set.range (rotFlow G.A.μ (γ 0)) := by
    rw [hrange]; show (r / √2) ^ 2 + (r / √2) ^ 2 = _
    rw [(zeroSum_klSum_not_const_on_circle hr).1, hr2]; ring
  obtain ⟨t₁, ht₁⟩ := hp1
  obtain ⟨t₂, ht₂⟩ := hp2
  refine ⟨t₁, t₂, ?_⟩
  rw [hsol t₁, hsol t₂, ht₁, ht₂]
  exact klSum_axis_lt_diag hr

/-! ## Figure 3: the sense of rotation -/

/-- Figure 3: "drawn for `R_A = P_A = 1`, `S_A = T_A = -1`, so `μ_A = 1 > 0` and both
flows circulate clockwise about the barycentre (for `μ_A < 0` both reverse)". Matching Pennies
is unbiased and zero-sum with `μ_A = 1`. -/
theorem fig_3_matchingPennies :
    matchingPennies.B.toMatrix = -(matchingPennies.A.toMatrix)ᵀ ∧ matchingPennies.A.η = 0 ∧
      matchingPennies.B.η = 0 ∧ matchingPennies.A.μ = 1 := by
  have h := (unbiasedZeroSum_iff_game (G := matchingPennies)).mpr ⟨1, -1, rfl⟩
  exact ⟨h.1, h.2.1, h.2.2, by rw [mu_A_eq h.1 h.2]; norm_num [matchingPennies, game]⟩

/-- Figure 3, the sense of rotation, with `v` horizontal and `w` vertical: the angular
velocity about the barycentre has the sign of `v ẇ - w v̇`, which is negative (clockwise) for
`μ_A > 0` and positive (counterclockwise) for `μ_A < 0`, at every point other than the
barycentre, for both the log-linear and the linear field. -/
theorem zeroSum_rotation_sense {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) {z : ℝ × ℝ} (hz : z ≠ 0) :
    (0 < G.A.μ → z.1 * (G.fieldLog z).2 - z.2 * (G.fieldLog z).1 < 0 ∧
      z.1 * (G.fieldLin z).2 - z.2 * (G.fieldLin z).1 < 0) ∧
    (G.A.μ < 0 → 0 < z.1 * (G.fieldLog z).2 - z.2 * (G.fieldLog z).1 ∧
      0 < z.1 * (G.fieldLin z).2 - z.2 * (G.fieldLin z).1) := by
  have hlog : z.1 * (G.fieldLog z).2 - z.2 * (G.fieldLog z).1 =
      -(2 * G.A.μ) * (z.1 ^ 2 + z.2 ^ 2) := by
    rw [fieldLog_eq hzs hη]; ring
  have hlin : z.1 * (G.fieldLin z).2 - z.2 * (G.fieldLin z).1 =
      -(2 * G.A.μ) * (z.1 * (2 * sigmoid z.1 - 1) + z.2 * (2 * sigmoid z.2 - 1)) := by
    rw [fieldLin_eq hzs hη]; simp only [linField]; ring
  have hq : 0 < z.1 ^ 2 + z.2 ^ 2 := normSq_pos hz
  have hs : 0 < z.1 * (2 * sigmoid z.1 - 1) + z.2 * (2 * sigmoid z.2 - 1) := by
    rcases ne_or_eq z.1 0 with h | h
    · linarith [mul_two_sigmoid_sub_one_pos h, mul_two_sigmoid_sub_one_nonneg z.2]
    · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h h2)
      linarith [mul_two_sigmoid_sub_one_pos h2, mul_two_sigmoid_sub_one_nonneg z.1]
  rw [hlog, hlin]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> nlinarith

/-! ## The linear flow of the family: periods (Corollary 3.2, second part) -/

/-- Corollary 3.2: "The Hamiltonian of the linear replicator `H_Lin` ... is built from
softplus rather than quadratic terms, so its period varies with amplitude and diverges as orbits
approach the boundary (i.e., the system is not isochronous)." The quantitative core: in an
unbiased zero-sum game with `μ_A ≠ 0`, a solution of the linear field through `(r, 0)`, `r > 0`,
that is back at `(r, 0)` at a time `T > 0` has `T ≥ 2r/|μ_A|`. The bound comes from the speed
`|v̇_Lin| ≤ 2|μ_A|` and the fact that the orbit must pass through `(-r, 0)` before returning. -/
theorem zeroSum_linear_return_time_ge {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (hμ : G.A.μ ≠ 0) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (G.fieldLin (γ t)) t) {r T : ℝ} (hr : 0 < r) (h0 : γ 0 = (r, 0))
    (hT : 0 < T) (hTr : γ T = γ 0) : 2 * r / |G.A.μ| ≤ T :=
  return_time_ge hμ hr hT (fun t => by rw [← fieldLin_eq hzs hη]; exact hγ t) h0 (hTr.trans h0)

/-- Corollary 3.2, the linear flow: every solution of the linear field of an unbiased
zero-sum game with `μ_A ≠ 0` through a point `(r, 0)`, `r > 0`, is periodic; its periods are at
least `2r/|μ_A|`, so they are unbounded as `r → ∞` (towards the boundary of the simplex), in
contrast with the constant log-linear period `π/|μ_A|` (`cor_3_2`). In particular, for
`r > π/2` no period of the linear orbit is `π/|μ_A|` or less. -/
theorem zeroSum_linear_periodic {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (hμ : G.A.μ ≠ 0) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (G.fieldLin (γ t)) t) {r : ℝ} (hr : 0 < r) (h0 : γ 0 = (r, 0)) :
    (∃ T, 0 < T ∧ ∀ t, γ (t + T) = γ t) ∧
    (∀ T, 0 < T → (∀ t, γ (t + T) = γ t) → 2 * r / |G.A.μ| ≤ T) ∧
    (π / 2 < r → ∀ T, 0 < T → γ T = γ 0 → π / |G.A.μ| < T) := by
  have hγ' : ∀ t, HasDerivAt γ (linField G.A.μ (γ t)) t := fun t => by
    rw [← fieldLin_eq hzs hη]; exact hγ t
  have hμa : 0 < |G.A.μ| := abs_pos.mpr hμ
  refine ⟨linear_periodic hμ hr hγ' h0, fun T hT hper => ?_, fun hrπ T hT hTr => ?_⟩
  · exact zeroSum_linear_return_time_ge hzs hη hμ hγ hr h0 hT (by simpa using hper 0)
  · have := zeroSum_linear_return_time_ge hzs hη hμ hγ hr h0 hT hTr
    refine lt_of_lt_of_le ?_ this
    rw [div_lt_div_iff_of_pos_right hμa]
    linarith

/-- **Corollary 3.2**, the contrast between the two models: "the log-linear centre is
isochronous", whereas for the linear replicator "its period varies with amplitude and diverges as
orbits approach the boundary (i.e., the system is not isochronous)". In an unbiased zero-sum game
with `μ_A ≠ 0`, for every phase flow `φ_Lin` of the linear field and every bound `M` there is a
non-constant linear orbit (through `(r, 0)` with `r` large) that is periodic and all of whose
periods exceed `M`; while every non-constant solution of the log-linear field has minimal period
`π/|μ_A|` (`cor_3_2_min_period`). So the minimal period of the linear orbits is not constant. (A
phase flow of the linear field exists, `Game.existsUnique_phaseFlow_lin` in `Flow.lean`.)

As in `cor_3_2`, `μ_A ≠ 0` is assumed. DEVIATION: only orbits through the positive
`v`-axis are used; there is no formula for the linear period. -/
theorem cor_3_2_linear_period_unbounded {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (hμ : G.A.μ ≠ 0) {φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLin : IsPhaseFlow G.fieldLin φLin) (M : ℝ) :
    (∃ z : ℝ × ℝ, z ≠ 0 ∧ (∃ T, 0 < T ∧ ∀ t, φLin z (t + T) = φLin z t) ∧
      ∀ T, 0 < T → (∀ t, φLin z (t + T) = φLin z t) → M < T) ∧
    ∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (G.fieldLog (γ t)) t) → γ 0 ≠ 0 →
      (∀ t, γ (t + π / |G.A.μ|) = γ t) ∧ ∀ T, 0 < T → γ T = γ 0 → π / |G.A.μ| ≤ T := by
  have hμa : 0 < |G.A.μ| := abs_pos.mpr hμ
  set r : ℝ := |M| * |G.A.μ| / 2 + 1 with hr_def
  have hr : 0 < r := by positivity
  have hM : M < 2 * r / |G.A.μ| := by
    rw [lt_div_iff₀ hμa, hr_def]
    have := mul_le_mul_of_nonneg_right (le_abs_self M) hμa.le
    linarith
  obtain ⟨hper, hge, -⟩ := zeroSum_linear_periodic hzs hη hμ (γ := φLin (r, 0))
    (fun t => (hLin (r, 0)).2 t) hr (hLin (r, 0)).1
  refine ⟨⟨(r, 0), fun h => hr.ne' (congrArg Prod.fst h), hper,
    fun T hT hT' => hM.trans_le (hge T hT hT')⟩, fun γ hγ h0 => cor_3_2_min_period hzs hη hμ hγ h0⟩

/-! ## Conjugacy (after Definition 3.1) -/

/-- After Definition 3.1: "The stricter notion of conjugacy, which fixes `τ(z, t) = t`
and therefore preserves the period of every closed orbit, does not hold in general. In the
matching-pennies family of Corollary 3.2, where topological equivalence holds, the log-linear
centre cycles with one fixed period, whereas the linear centre's period grows without bound near
the boundary, so no conjugacy exists." For an unbiased zero-sum game with `μ_A ≠ 0` and any
phase flows of the two fields, no surjective map `h : ℝ² → ℝ²` satisfies
`h(φ_Log(z, t)) = φ_Lin(h(z), t)`. -/
theorem zeroSum_no_conjugacy {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (hμ : G.A.μ ≠ 0) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin)
    {h : ℝ × ℝ → ℝ × ℝ} (hh : Function.Surjective h) :
    ¬ ∀ z t, h (φLog z t) = φLin (h z) t := by
  intro hconj
  obtain ⟨z, hz⟩ := hh (2, 0)
  have hper : φLog z (π / |G.A.μ|) = z := by
    have := (cor_3_2 hzs hη hμ).2.2.2.2.2.2.2.1 (φLog z) (hLog z).2 0
    rwa [zero_add, (hLog z).1] at this
  have hret : φLin (2, 0) (π / |G.A.μ|) = (2, 0) := by
    rw [← hz, ← hconj, hper]
  have hμa : 0 < |G.A.μ| := abs_pos.mpr hμ
  have := (zeroSum_linear_periodic hzs hη hμ (hLin (2, 0)).2 two_pos (hLin (2, 0)).1).2.2
    (by linarith [pi_lt_four]) _ (div_pos pi_pos hμa) (by rw [hret, (hLin (2, 0)).1])
  exact lt_irrefl _ this

/-- After Definition 3.1, the reverse direction: no injective `h` satisfies
`h(φ_Lin(z, t)) = φ_Log(h(z), t)`. -/
theorem zeroSum_no_conjugacy_rev {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (hμ : G.A.μ ≠ 0) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin)
    {h : ℝ × ℝ → ℝ × ℝ} (hh : Function.Injective h) :
    ¬ ∀ z t, h (φLin z t) = φLog (h z) t := by
  intro hconj
  have hper : φLog (h (2, 0)) (π / |G.A.μ|) = h (2, 0) := by
    have := (cor_3_2 hzs hη hμ).2.2.2.2.2.2.2.1 (φLog (h (2, 0))) (hLog _).2 0
    rwa [zero_add, (hLog _).1] at this
  have hret : φLin (2, 0) (π / |G.A.μ|) = (2, 0) := hh (by rw [hconj, hper])
  have hμa : 0 < |G.A.μ| := abs_pos.mpr hμ
  have := (zeroSum_linear_periodic hzs hη hμ (hLin (2, 0)).2 two_pos (hLin (2, 0)).1).2.2
    (by linarith [pi_lt_four]) _ (div_pos pi_pos hμa) (by rw [hret, (hLin (2, 0)).1])
  exact lt_irrefl _ this

/-- After Definition 3.1, in the terms of Definition 3.1: for an unbiased zero-sum game
with `μ_A ≠ 0`, no vertex-preserving topological equivalence from `φ_Log` to `φ_Lin` has
`τ(z, t) = t`. -/
theorem zeroSum_no_conjugacy_equiv {G : Game} (hzs : G.B.toMatrix = -(G.A.toMatrix)ᵀ)
    (hη : G.A.η = 0 ∧ G.B.η = 0) (hμ : G.A.μ ≠ 0) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin)
    (E : VertexPreservingEquiv cemb corners φLog φLin) : ¬ ∀ z t, E.τ z t = t := by
  intro hτ
  exact zeroSum_no_conjugacy hzs hη hμ hLog hLin E.h.surjective
    (fun z t => by rw [E.conj, hτ])

/-- After Definition 3.1, conjugacy "does not hold in general": it holds in some games of `ℰ`.
When both agents are fully indifferent (`Δ₀ = Δ₁ = 0` for both, a game of `ℰ`, and the
unbiased zero-sum game `cor_3_2_degenerate` with `μ_A = 0` is one), both fields vanish, both
phase flows are the identity, and the identity is a vertex-preserving equivalence with
`τ(z, t) = t`, i.e. a conjugacy. -/
theorem indifferent_conjugacy {G : Game} (hA0 : G.A.Δ₀ = 0) (hA1 : G.A.Δ₁ = 0)
    (hB0 : G.B.Δ₀ = 0) (hB1 : G.B.Δ₁ = 0) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ G.InD ∧ ∃ E : VertexPreservingEquiv cemb corners φLog φLin, ∀ z t, E.τ z t = t := by
  have hlog : ∀ z, G.fieldLog z = 0 := fun z => by
    simp [Game.fieldLog, decoupled, hA0, hA1, hB0, hB1, vLog]
  have hlin : ∀ z, G.fieldLin z = 0 := fun z => by
    simp [Game.fieldLin, decoupled, hA0, hA1, hB0, hB1, vLin]
  have h1 := phaseFlow_const_of_field_zero hlog hLog
  have h2 := phaseFlow_const_of_field_zero hlin hLin
  refine ⟨?_, ⟨⟨Homeomorph.refl _, fun _ t => t, ?_, continuous_snd, fun _ => strictMono_id,
    fun _ => rfl, ?_, id, continuous_id, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩⟩
  · simp [Game.InD, Payoffs.CondP, hA0, hA1, hB0, hB1]
  · intro z
    have e1 : φLog z = fun _ => z := funext (h1 z)
    have e2 : φLin z = fun _ => z := funext (h2 z)
    simp [e1, e2]
  · intro z t
    simp [h1, h2]

end DominanceInversion

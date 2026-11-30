import DominanceInversion.Defs
import DominanceInversion.ODE
import DominanceInversion.Softplus

/-!
# The phase flows of the two planar fields (footnote 7 to Section 3.2)

Footnote 7 to Section 3.2: "The phase flow `φ : 𝓜 × ℝ → 𝓜` represents the global
integration of the vector field `𝒳`. [...] Both flows are complete (defined for all times) on
the interior: in log-odds coordinates each velocity component grows at most linearly in the
opponent's coordinate, precluding finite-time escape."

Everything here is in log-odds coordinates `z = (v, w) ∈ ℝ × ℝ` (sup distance), where the two
fields are `Game.fieldLog` and `Game.fieldLin` of `Defs.lean`. The passage to flows on
`𝓜 = 𝓢°₂ × 𝓢°₂` is the change of coordinates of Proposition 3.1 (see `LogOdds.lean`).

The proof follows the footnote. Both fields are globally Lipschitz, hence of linear growth
(`Flow.norm_le_of_lipschitzWith`; for the log-linear field the growth bound in the opponent's
coordinate alone is `abs_vLog_le` of `Softplus.lean`), so forward solutions exist for all
`t ≥ 0` (`AutoODE.exists_global_of_linear_growth` of `ODE.lean`); applied to `-𝒳` this gives
backward solutions, and the two halves glue at `t = 0` into solutions on all of `ℝ`.

Contents.

* `lipschitzWith_decoupled`, `Game.lipschitzWith_fieldLog`, `Game.lipschitzWith_fieldLin`,
  `Game.lipschitz_fieldLog`, `Game.lipschitz_fieldLin`: both fields are globally Lipschitz.
* `exists_phaseFlow`: a globally Lipschitz planar field has a phase flow.
* `IsPhaseFlow.eq_of_solution`: every solution defined for all real times is an orbit of the
  flow. `IsPhaseFlow.eq_of_solution_Ici`, `IsPhaseFlow.eq_of_solution_Iic`,
  `IsPhaseFlow.eq_of_solution_Ioo`: the same for a solution on a half line `[t₀, ∞)`,
  `(-∞, t₀]`, or on an open interval; `Flow.eqOn_Ici`, `Flow.eqOn_Iic`: two solutions on a half
  line that agree at its end point agree on it. `IsPhaseFlow.eq_of_solution_decoupled`: the same
  as `eq_of_solution` for a pair `(v, w)` solving `v̇ = a(w)`, `ẇ = b(v)`.
* `IsPhaseFlow.unique`, `existsUnique_phaseFlow`: the phase flow is unique.
* `IsPhaseFlow.map_add`: the group law `φ(φ(z, s), t) = φ(z, s + t)`; `IsPhaseFlow.range_eq`:
  all points of an orbit have the same orbit.
* `IsPhaseFlow.dist_le` (Grönwall): `dist (φ(z, t)) (φ(z', t)) ≤ dist z z' · e^{K|t|}`;
  `IsPhaseFlow.lipschitzWith_apply`.
* `IsPhaseFlow.continuous`: `φ` is jointly continuous on `ℝ² × ℝ`. Also
  `IsPhaseFlow.continuous_orbit`, `IsPhaseFlow.continuous_apply`, `IsPhaseFlow.injective`, and
  `IsPhaseFlow.homeomorph` (each time-`t` map is a homeomorphism of `ℝ × ℝ`).
* `IsPhaseFlow.reverse`: reversing time gives the flow of `-𝒳`.
* `IsPhaseFlow.hasDerivAt_fst`, `IsPhaseFlow.hasDerivAt_snd`: for a decoupled field
  `v̇ = a(w)`, `ẇ = b(v)` the two coordinates of an orbit solve the two scalar equations.
* `IsPhaseFlow.rest_iff`: `z` is a rest point of the flow iff `𝒳(z) = 0`.
* `Game.existsUnique_phaseFlow_log`, `Game.existsUnique_phaseFlow_lin`: for EVERY `2 × 2` game
  the phase flows `φ_Log` and `φ_Lin` exist and are unique.
-/

open Set Filter Topology Metric
open scoped NNReal

namespace DominanceInversion

/-! ## Both fields are globally Lipschitz -/

/-- A decoupled field `(v, w) ↦ (a(w), b(v))` with Lipschitz components is Lipschitz (for the sup
distance on `ℝ × ℝ`), with the larger of the two constants. -/
theorem lipschitzWith_decoupled {a b : ℝ → ℝ} {Ka Kb : NNReal} (ha : LipschitzWith Ka a)
    (hb : LipschitzWith Kb b) : LipschitzWith (max Ka Kb) (decoupled a b) := by
  have h1 : LipschitzWith Ka (a ∘ (Prod.snd : ℝ × ℝ → ℝ)) := by
    simpa using ha.comp (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : ℝ × ℝ → ℝ))
  have h2 : LipschitzWith Kb (b ∘ (Prod.fst : ℝ × ℝ → ℝ)) := by
    simpa using hb.comp (LipschitzWith.prod_fst : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ))
  exact h1.prodMk h2

/-- The log-linear field `𝒳_Log` is globally Lipschitz in log-odds coordinates, with constant
`max(|Δ₀ᴬ|, |Δ₁ᴬ|, |Δ₀ᴮ|, |Δ₁ᴮ|)`. -/
theorem Game.lipschitzWith_fieldLog (G : Game) :
    LipschitzWith (max (max |G.A.Δ₀| |G.A.Δ₁|).toNNReal (max |G.B.Δ₀| |G.B.Δ₁|).toNNReal)
      G.fieldLog :=
  lipschitzWith_decoupled (lipschitzWith_vLog _ _) (lipschitzWith_vLog _ _)

/-- The linear field `𝒳_Lin` is globally Lipschitz in log-odds coordinates, with constant
`max(|Δ₁ᴬ - Δ₀ᴬ|, |Δ₁ᴮ - Δ₀ᴮ|)`. -/
theorem Game.lipschitzWith_fieldLin (G : Game) :
    LipschitzWith (max |G.A.Δ₁ - G.A.Δ₀|.toNNReal |G.B.Δ₁ - G.B.Δ₀|.toNNReal) G.fieldLin :=
  lipschitzWith_decoupled (lipschitzWith_vLin _ _) (lipschitzWith_vLin _ _)

/-- The log-linear field `𝒳_Log` is globally Lipschitz in log-odds coordinates. -/
theorem Game.lipschitz_fieldLog (G : Game) : ∃ K, LipschitzWith K G.fieldLog :=
  ⟨_, G.lipschitzWith_fieldLog⟩

/-- The linear field `𝒳_Lin` is globally Lipschitz in log-odds coordinates. -/
theorem Game.lipschitz_fieldLin (G : Game) : ∃ K, LipschitzWith K G.fieldLin :=
  ⟨_, G.lipschitzWith_fieldLin⟩

/-! ## Existence: forward solutions, backward solutions, gluing at `t = 0` -/

namespace Flow

/-- A globally Lipschitz field grows at most linearly: `‖𝒳 z‖ ≤ K ‖z‖ + ‖𝒳 0‖`. This is the
growth condition of footnote 7 to Section 3.2 that precludes finite-time escape. -/
theorem norm_le_of_lipschitzWith {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    (z : ℝ × ℝ) : ‖X z‖ ≤ K * ‖z‖ + ‖X 0‖ := by
  have h := hX.dist_le_mul z 0
  rw [dist_zero_right, dist_eq_norm] at h
  have := norm_sub_norm_le (X z) (X 0)
  linarith

/-- Forward completeness: from every point a globally Lipschitz field has a solution on
`[0, ∞)` (with a right derivative at `0`). -/
theorem exists_forward {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    (z : ℝ × ℝ) : ∃ γ : ℝ → ℝ × ℝ, AutoODE.IsGlobalSol X univ γ ∧ γ 0 = z :=
  AutoODE.exists_global_of_linear_growth hX.locallyLipschitz (norm_le_of_lipschitzWith hX) z

/-- Gluing a forward solution `γp` of `γ' = 𝒳(γ)` on `[0, ∞)` with a forward solution `γm` of
`γ' = -𝒳(γ)` on `[0, ∞)` (run backwards) that starts at the same point: the result is a
solution of `γ' = 𝒳(γ)` on all of `ℝ`, with a two-sided derivative at `0` as well. -/
theorem hasDerivAt_glue {X : ℝ × ℝ → ℝ × ℝ} {γp γm : ℝ → ℝ × ℝ}
    (hp : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt γp (X (γp t)) (Ici 0) t)
    (hm : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt γm (-X (γm t)) (Ici 0) t)
    (h0 : γp 0 = γm 0) (t : ℝ) :
    HasDerivAt (fun s => if 0 ≤ s then γp s else γm (-s))
      (X (if 0 ≤ t then γp t else γm (-t))) t := by
  set g : ℝ → ℝ × ℝ := fun s => if 0 ≤ s then γp s else γm (-s) with hg_def
  have hge : ∀ s, 0 ≤ s → g s = γp s := fun s hs => ite_eq_left_iff.mpr (fun h => absurd hs h)
  have hlt : ∀ s, s < 0 → g s = γm (-s) := fun s hs =>
    ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs))
  have hle : ∀ s, s ≤ 0 → g s = γm (-s) := fun s hs => by
    rcases hs.lt_or_eq with h | h
    · exact hlt s h
    · rw [h, hge 0 le_rfl, h0, neg_zero]
  show HasDerivAt g (X (g t)) t
  clear_value g
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [hlt t ht]
    have hd : HasDerivAt γm (-X (γm (-t))) (-t) :=
      (hm (-t) (show (0:ℝ) ≤ -t by linarith)).hasDerivAt (Ici_mem_nhds (by linarith))
    have hc : HasDerivAt (fun s => γm (-s)) (X (γm (-t))) t := by
      simpa [Function.comp_def] using hd.scomp t (hasDerivAt_neg t)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using hlt s hs
  · subst ht
    rw [hge 0 le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0:ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · have hd : HasDerivWithinAt γm (-X (γm 0)) (Ici 0) (-0) := by
        rw [neg_zero]; exact hm 0 (mem_Ici.2 le_rfl)
      have hc : HasDerivWithinAt (fun s => γm (-s)) (X (γm 0)) (Iic 0) 0 := by
        have := hd.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ)).hasDerivWithinAt
          (show MapsTo (fun s : ℝ => -s) (Iic 0) (Ici 0) from
            fun s (hs : s ≤ 0) => show (0:ℝ) ≤ -s by linarith)
        simpa [Function.comp_def] using this
      rw [h0]
      exact hc.congr (fun s hs => hle s hs) (hle 0 le_rfl)
    · exact (hp 0 (mem_Ici.2 le_rfl)).congr (fun s hs => hge s hs) (hge 0 le_rfl)
  · rw [hge t ht.le]
    refine ((hp t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using hge s hs.le

/-- Two solutions on all of `ℝ` of a globally Lipschitz field that agree at one time agree
everywhere. -/
theorem eq_of_hasDerivAt {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {γ₁ γ₂ : ℝ → ℝ × ℝ} (h₁ : ∀ t, HasDerivAt γ₁ (X (γ₁ t)) t)
    (h₂ : ∀ t, HasDerivAt γ₂ (X (γ₂ t)) t) {t₀ : ℝ} (h : γ₁ t₀ = γ₂ t₀) : γ₁ = γ₂ :=
  ODE_solution_unique_univ (v := fun _ => X) (s := fun _ => univ) (K := K)
    (fun _ => hX.lipschitzOnWith) (fun t => ⟨h₁ t, mem_univ _⟩) (fun t => ⟨h₂ t, mem_univ _⟩) h

end Flow

/-- **Footnote 7 to Section 3.2 (existence of the phase flow).** "The phase flow
`φ : 𝓜 × ℝ → 𝓜` represents the global integration of the vector field `𝒳`. [...] Both flows
are complete (defined for all times) on the interior: in log-odds coordinates each velocity
component grows at most linearly in the opponent's coordinate, precluding finite-time escape."

Here for any globally Lipschitz field on `ℝ × ℝ` (both fields of the paper are, see
`Game.lipschitz_fieldLog`, `Game.lipschitz_fieldLin`): there is a phase flow, i.e. from every
`z` a solution of `γ' = 𝒳(γ)` defined for all `t ∈ ℝ` with `γ(0) = z`. -/
theorem exists_phaseFlow {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X) :
    ∃ φ, IsPhaseFlow X φ := by
  choose γp hγp using Flow.exists_forward hX
  choose γm hγm using Flow.exists_forward (X := fun z => -X z) hX.neg
  refine ⟨fun z t => if 0 ≤ t then γp z t else γm z (-t), fun z => ⟨?_, fun t => ?_⟩⟩
  · simp [(hγp z).2]
  · exact Flow.hasDerivAt_glue (fun t ht => ((hγp z).1 t ht).1)
      (fun t ht => ((hγm z).1 t ht).1) (by rw [(hγp z).2, (hγm z).2]) t

/-! ## Uniqueness and the group law -/

/-- Every solution of `γ' = 𝒳(γ)` defined for all real times is an orbit of the phase flow:
`γ(t) = φ(γ(0), t)`. -/
theorem IsPhaseFlow.eq_of_solution {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) : γ = φ (γ 0) :=
  Flow.eq_of_hasDerivAt hX hγ (h (γ 0)).2 (t₀ := 0) (h (γ 0)).1.symm

/-- **Footnote 7 to Section 3.2 (uniqueness of the phase flow).** A globally Lipschitz field on
`ℝ × ℝ` has at most one phase flow. -/
theorem IsPhaseFlow.unique {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {φ φ' : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (h' : IsPhaseFlow X φ') : φ = φ' := by
  funext z
  exact Flow.eq_of_hasDerivAt hX (h z).2 (h' z).2 (t₀ := 0) (by rw [(h z).1, (h' z).1])

/-- **Footnote 7 to Section 3.2.** A globally Lipschitz field on `ℝ × ℝ` has exactly one phase
flow. -/
theorem existsUnique_phaseFlow {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X) :
    ∃! φ, IsPhaseFlow X φ := by
  obtain ⟨φ, hφ⟩ := exists_phaseFlow hX
  exact ⟨φ, hφ, fun φ' hφ' => IsPhaseFlow.unique hX hφ' hφ⟩

/-- The group law of the phase flow: `φ(φ(z, s), t) = φ(z, s + t)`. -/
theorem IsPhaseFlow.map_add {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (z : ℝ × ℝ) (s t : ℝ) :
    φ (φ z s) t = φ z (s + t) := by
  have hγ : ∀ t, HasDerivAt (fun t => φ z (s + t)) (X (φ z (s + t))) t := fun t =>
    ((h z).2 (s + t)).comp_const_add s t
  have := congrFun (h.eq_of_solution hX hγ) t
  simp only [add_zero] at this
  exact this.symm

/-- All points of an orbit have the same (complete) orbit: `𝒪(φ(z, s), φ) = 𝒪(z, φ)`. -/
theorem IsPhaseFlow.range_eq {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (z : ℝ × ℝ) (s : ℝ) :
    Set.range (φ (φ z s)) = Set.range (φ z) := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨s + t, (h.map_add hX z s t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t - s, by rw [h.map_add hX]; congr 1; ring⟩

/-- Time reversal: `(z, t) ↦ φ(z, -t)` is the phase flow of `-𝒳`. -/
theorem IsPhaseFlow.reverse {X : ℝ × ℝ → ℝ × ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow X φ) : IsPhaseFlow (fun z => -X z) (fun z t => φ z (-t)) := fun z =>
  ⟨by simp [(h z).1], fun t => by
    simpa [Function.comp_def] using ((h z).2 (-t)).scomp t (hasDerivAt_neg t)⟩

/-- A point is a rest point of the flow iff the field vanishes there. -/
theorem IsPhaseFlow.rest_iff {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (z : ℝ × ℝ) :
    (∀ t, φ z t = z) ↔ X z = 0 := by
  constructor
  · intro hz
    have h1 := (h z).2 0
    have hfun : φ z = fun _ => z := funext hz
    rw [hfun] at h1
    exact h1.unique (hasDerivAt_const 0 z)
  · intro hz t
    have hc : ∀ t, HasDerivAt (fun _ : ℝ => z) (X ((fun _ : ℝ => z) t)) t := fun t => by
      simpa [hz] using hasDerivAt_const t z
    exact (congrFun (h.eq_of_solution hX hc) t).symm

/-! ## Solutions on half lines and intervals -/

/-- A solution on the half line `[t₀, ∞)` (derivatives within `[t₀, ∞)`, so one-sided at `t₀`)
is an orbit of the phase flow there: `γ(t) = φ(γ(t₀), t - t₀)` for `t ≥ t₀`. In particular two
such solutions that agree at `t₀` agree on `[t₀, ∞)`. -/
theorem IsPhaseFlow.eq_of_solution_Ici {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal}
    (hX : LipschitzWith K X) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ)
    {γ : ℝ → ℝ × ℝ} {t₀ : ℝ} (hγ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ (X (γ t)) (Ici t₀) t) :
    ∀ t ∈ Ici t₀, γ t = φ (γ t₀) (t - t₀) := by
  intro t ht
  have hφ : ∀ s, HasDerivAt (fun s => φ (γ t₀) (s - t₀)) (X (φ (γ t₀) (s - t₀))) s :=
    fun s => ((h (γ t₀)).2 (s - t₀)).comp_sub_const s t₀
  have hcont : ContinuousOn γ (Ici t₀) := fun s hs => (hγ s hs).continuousWithinAt
  exact ODE_solution_unique (v := fun _ => X) (K := K) (fun _ => hX) (a := t₀) (b := t)
    (hcont.mono Icc_subset_Ici_self)
    (fun s hs => (hγ s hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s _ => (hφ s).continuousAt.continuousWithinAt)
    (fun s _ => (hφ s).hasDerivWithinAt)
    (by simp [(h (γ t₀)).1]) ⟨ht, le_rfl⟩

/-- A solution on the half line `(-∞, t₀]` (derivatives within `(-∞, t₀]`) is an orbit of the
phase flow there: `γ(t) = φ(γ(t₀), t - t₀)` for `t ≤ t₀`. -/
theorem IsPhaseFlow.eq_of_solution_Iic {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal}
    (hX : LipschitzWith K X) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ)
    {γ : ℝ → ℝ × ℝ} {t₀ : ℝ} (hγ : ∀ t ∈ Iic t₀, HasDerivWithinAt γ (X (γ t)) (Iic t₀) t) :
    ∀ t ∈ Iic t₀, γ t = φ (γ t₀) (t - t₀) := by
  intro t ht
  have hφ : ∀ s, HasDerivAt (fun s => φ (γ t₀) (s - t₀)) (X (φ (γ t₀) (s - t₀))) s :=
    fun s => ((h (γ t₀)).2 (s - t₀)).comp_sub_const s t₀
  have hcont : ContinuousOn γ (Iic t₀) := fun s hs => (hγ s hs).continuousWithinAt
  exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => X) (s := fun _ => univ) (K := K)
    (a := t) (b := t₀) (fun _ _ => hX.lipschitzOnWith)
    (hcont.mono Icc_subset_Iic_self)
    (fun s hs => (hγ s hs.2).mono (Iic_subset_Iic.mpr hs.2)) (fun _ _ => mem_univ _)
    (fun s _ => (hφ s).continuousAt.continuousWithinAt)
    (fun s _ => (hφ s).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (by simp [(h (γ t₀)).1]) ⟨le_rfl, ht⟩

/-- A solution on an open interval `(a, b)` is an orbit of the phase flow there:
`γ(t) = φ(γ(t₀), t - t₀)` for `t, t₀ ∈ (a, b)`. -/
theorem IsPhaseFlow.eq_of_solution_Ioo {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal}
    (hX : LipschitzWith K X) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ)
    {γ : ℝ → ℝ × ℝ} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (X (γ t)) t) :
    ∀ t ∈ Ioo a b, γ t = φ (γ t₀) (t - t₀) := by
  intro t ht
  have hφ : ∀ s, HasDerivAt (fun s => φ (γ t₀) (s - t₀)) (X (φ (γ t₀) (s - t₀))) s :=
    fun s => ((h (γ t₀)).2 (s - t₀)).comp_sub_const s t₀
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => X) (s := fun _ => univ) (K := K)
    (fun _ _ => hX.lipschitzOnWith) ht₀ (fun t ht => ⟨hγ t ht, mem_univ _⟩)
    (fun t _ => ⟨hφ t, mem_univ _⟩) (by simp [(h (γ t₀)).1]) ht

namespace Flow

/-- Uniqueness on a right half line: two solutions on `[t₀, ∞)` of a globally Lipschitz field
that agree at `t₀` agree on `[t₀, ∞)`. -/
theorem eqOn_Ici {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {γ₁ γ₂ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (h₁ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ₁ (X (γ₁ t)) (Ici t₀) t)
    (h₂ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ₂ (X (γ₂ t)) (Ici t₀) t) (h : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Ici t₀) := by
  obtain ⟨φ, hφ⟩ := exists_phaseFlow hX
  intro t ht
  rw [hφ.eq_of_solution_Ici hX h₁ t ht, hφ.eq_of_solution_Ici hX h₂ t ht, h]

/-- Uniqueness on a left half line: two solutions on `(-∞, t₀]` of a globally Lipschitz field
that agree at `t₀` agree on `(-∞, t₀]`. -/
theorem eqOn_Iic {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {γ₁ γ₂ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (h₁ : ∀ t ∈ Iic t₀, HasDerivWithinAt γ₁ (X (γ₁ t)) (Iic t₀) t)
    (h₂ : ∀ t ∈ Iic t₀, HasDerivWithinAt γ₂ (X (γ₂ t)) (Iic t₀) t) (h : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Iic t₀) := by
  obtain ⟨φ, hφ⟩ := exists_phaseFlow hX
  intro t ht
  rw [hφ.eq_of_solution_Iic hX h₁ t ht, hφ.eq_of_solution_Iic hX h₂ t ht, h]

end Flow

/-! ## Decoupled fields -/

/-- For a decoupled field `v̇ = a(w)`, `ẇ = b(v)`: the first coordinate of an orbit satisfies
`d/dt (φ z t).1 = a((φ z t).2)`. -/
theorem IsPhaseFlow.hasDerivAt_fst {a b : ℝ → ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow (decoupled a b) φ) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s => (φ z s).1) (a (φ z t).2) t := by
  have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ((h z).2 t)
  simpa [Function.comp_def, decoupled] using this

/-- For a decoupled field `v̇ = a(w)`, `ẇ = b(v)`: the second coordinate of an orbit satisfies
`d/dt (φ z t).2 = b((φ z t).1)`. -/
theorem IsPhaseFlow.hasDerivAt_snd {a b : ℝ → ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow (decoupled a b) φ) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s => (φ z s).2) (b (φ z t).1) t := by
  have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ((h z).2 t)
  simpa [Function.comp_def, decoupled] using this

/-- For a decoupled Lipschitz field, a pair `(v, w)` solving `v̇ = a(w)`, `ẇ = b(v)` for all real
times is an orbit of the phase flow: `φ((v(0), w(0)), t) = (v(t), w(t))`. -/
theorem IsPhaseFlow.eq_of_solution_decoupled {a b : ℝ → ℝ} {K : NNReal}
    (hX : LipschitzWith K (decoupled a b)) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow (decoupled a b) φ) {v w : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (a (w t)) t)
    (hw : ∀ t, HasDerivAt w (b (v t)) t) (t : ℝ) : φ (v 0, w 0) t = (v t, w t) := by
  have hγ : ∀ t, HasDerivAt (fun s => (v s, w s)) (decoupled a b (v t, w t)) t :=
    fun t => (hv t).prodMk (hw t)
  exact (congrFun (h.eq_of_solution hX hγ) t).symm

/-! ## Grönwall estimate and joint continuity -/

namespace Flow

/-- Grönwall forwards: `dist (φ(z, t)) (φ(z', t)) ≤ dist z z' · e^{K t}` for `t ≥ 0`. -/
theorem dist_le_of_nonneg {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (z z' : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    dist (φ z t) (φ z' t) ≤ dist z z' * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE (v := fun _ => X) (K := K) (fun _ => hX)
    (f := φ z) (g := φ z') (a := 0) (b := t) (δ := dist z z')
    (fun s _ => ((h z).2 s).continuousAt.continuousWithinAt)
    (fun s _ => ((h z).2 s).hasDerivWithinAt)
    (fun s _ => ((h z').2 s).continuousAt.continuousWithinAt)
    (fun s _ => ((h z').2 s).hasDerivWithinAt)
    (by rw [(h z).1, (h z').1]) t ⟨ht, le_rfl⟩
  simpa using this

end Flow

/-- Grönwall estimate for the phase flow of a `K`-Lipschitz field, in both time directions:
`dist (φ(z, t)) (φ(z', t)) ≤ dist z z' · e^{K |t|}`. -/
theorem IsPhaseFlow.dist_le {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (z z' : ℝ × ℝ) (t : ℝ) :
    dist (φ z t) (φ z' t) ≤ dist z z' * Real.exp (K * |t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact Flow.dist_le_of_nonneg hX h z z' ht
  · rw [abs_of_nonpos ht]
    have := Flow.dist_le_of_nonneg (X := fun z => -X z) hX.neg h.reverse z z' (t := -t)
      (by linarith)
    simpa using this

/-- Each time-`t` map `z ↦ φ(z, t)` is Lipschitz with constant `e^{K |t|}`. -/
theorem IsPhaseFlow.lipschitzWith_apply {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal}
    (hX : LipschitzWith K X) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (t : ℝ) :
    LipschitzWith (Real.exp (K * |t|)).toNNReal (fun z => φ z t) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  exact h.dist_le hX z z' t

/-- Each orbit `t ↦ φ(z, t)` is continuous. -/
theorem IsPhaseFlow.continuous_orbit {X : ℝ × ℝ → ℝ × ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow X φ) (z : ℝ × ℝ) : Continuous (φ z) :=
  continuous_iff_continuousAt.2 fun t => ((h z).2 t).continuousAt

/-- **Footnote 7 to Section 3.2 (the phase flow is a continuous flow).** "Consider the continuous
phase flows `φ_Lin : 𝓜 × ℝ → 𝓜` and `φ_Log : 𝓜 × ℝ → 𝓜`": the phase flow of a globally
Lipschitz field on `ℝ × ℝ` is jointly continuous in `(z, t)`. -/
theorem IsPhaseFlow.continuous {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) : Continuous (Function.uncurry φ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, t₀⟩
  have hc := h.continuous_orbit z₀
  have hgc : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      dist p.1 z₀ * Real.exp (K * |p.2|) + dist (φ z₀ p.2) (φ z₀ t₀)) := by fun_prop
  have hlim := hgc.tendsto (z₀, t₀)
  simp only [dist_self, zero_mul, zero_add] at hlim
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hlim
  exact (dist_triangle (φ p.1 p.2) (φ z₀ p.2) (φ z₀ t₀)).trans
    (add_le_add (h.dist_le hX p.1 z₀ p.2) le_rfl)

/-- Each time-`t` map `z ↦ φ(z, t)` is continuous. -/
theorem IsPhaseFlow.continuous_apply {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal}
    (hX : LipschitzWith K X) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (t : ℝ) :
    Continuous (fun z => φ z t) :=
  (h.lipschitzWith_apply hX t).continuous

/-- Each time-`t` map `z ↦ φ(z, t)` is injective (its inverse is the time-`(-t)` map). -/
theorem IsPhaseFlow.injective {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (t : ℝ) :
    Function.Injective (fun z => φ z t) := by
  have hl : Function.LeftInverse (fun z => φ z (-t)) (fun z => φ z t) := fun z => by
    simp only
    rw [h.map_add hX, add_neg_cancel, (h z).1]
  exact hl.injective

/-- Each time-`t` map of the phase flow is a homeomorphism of `ℝ × ℝ`, with inverse the
time-`(-t)` map. -/
def IsPhaseFlow.homeomorph {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := φ z t
  invFun z := φ z (-t)
  left_inv z := by
    simp only
    rw [h.map_add hX, add_neg_cancel, (h z).1]
  right_inv z := by
    simp only
    rw [h.map_add hX, neg_add_cancel, (h z).1]
  continuous_toFun := h.continuous_apply hX t
  continuous_invFun := h.continuous_apply hX (-t)

@[simp]
theorem IsPhaseFlow.homeomorph_apply {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hX : LipschitzWith K X)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (t : ℝ) (z : ℝ × ℝ) :
    h.homeomorph hX t z = φ z t :=
  rfl

@[simp]
theorem IsPhaseFlow.homeomorph_symm_apply {X : ℝ × ℝ → ℝ × ℝ} {K : NNReal}
    (hX : LipschitzWith K X) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (h : IsPhaseFlow X φ) (t : ℝ)
    (z : ℝ × ℝ) : (h.homeomorph hX t).symm z = φ z (-t) :=
  rfl

/-! ## The phase flows of the two fields of a `2 × 2` game -/

/-- **Footnote 7 to Section 3.2, for `𝒳_Log`.** "Both flows are complete (defined for all
times) on the interior: in log-odds coordinates each velocity component grows at most linearly
in the opponent's coordinate, precluding finite-time escape." For every `2 × 2` game, with no
hypothesis, the log-linear field has exactly one phase flow `φ_Log` on the log-odds plane
`ℝ × ℝ`. -/
theorem Game.existsUnique_phaseFlow_log (G : Game) : ∃! φ, IsPhaseFlow G.fieldLog φ :=
  existsUnique_phaseFlow G.lipschitzWith_fieldLog

/-- **Footnote 7 to Section 3.2, for `𝒳_Lin`.** "Both flows are complete (defined for all
times) on the interior [...]." For every `2 × 2` game, with no hypothesis, the linear field has
exactly one phase flow `φ_Lin` on the log-odds plane `ℝ × ℝ`. -/
theorem Game.existsUnique_phaseFlow_lin (G : Game) : ∃! φ, IsPhaseFlow G.fieldLin φ :=
  existsUnique_phaseFlow G.lipschitzWith_fieldLin

end DominanceInversion

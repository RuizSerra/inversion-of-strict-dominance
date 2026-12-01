import DominanceInversion.Defs

/-!
# Orbit equivalence of orthogonally decoupled flows matched by a product map

The abstract core of the sufficiency half of Theorem 3.1 (Appendix A, Part II, Step 5, and
Step 0 for fully indifferent agents). Two orthogonally decoupled planar fields
`decoupled a₁ b₁` (`v̇ = a₁(w)`, `ẇ = b₁(v)`, the log-linear field of the paper) and
`decoupled a₂ b₂` (the linear field) are *matched* by two increasing homeomorphisms `α, β` of
`ℝ` and two continuous rate functions `r_A, r_B ≥ c > 0` when

  `a₁(w) = r_A(w) a₂(β(w))`,  `b₁(v) = r_B(v) b₂(α(v))`,  `α' = r_B`,  `β' = r_A`.

Then the product map `h(v, w) = (α(v), β(w))` carries `𝒳_Log` to `R · 𝒳_Lin ∘ h` with
`R(v, w) = r_A(w) r_B(v)`, and with the time change of Step 5,
`τ(z, t) = ∫₀ᵗ R(φ_Log(z, s)) ds`, it is a vertex-preserving topological equivalence in the sense
of Definition 3.1.

Contents.

* `OrbitEquivalence.prodHomeo`, `OrbitEquivalence.timeChange`, `OrbitEquivalence.extendEReal`,
  `OrbitEquivalence.hbarHomeo`: the homeomorphism `h`, the reparametrisation `τ` and the extension
  `h̄` to `[-∞, ∞]²` (Step 5).
* `OrbitEquivalence.timeChange_strictMono`, `timeChange_surjective`, `continuous_timeChange`,
  `hasDerivAt_timeChange`: `τ(z, ·)` is `C¹` with derivative `R(φ_Log(z, t))`, strictly
  increasing, zero at `0`, onto `ℝ`, and `τ` is jointly continuous.
* `OrbitEquivalence.hasDerivAt_prodHomeo_comp`: `h` carries `𝒳₁` to `R · 𝒳₂ ∘ h`.
* `OrbitEquivalence.eq_comp_symm_of_match`, `OrbitEquivalence.conj_of_match`: the conjugacy
  `h(φ₁(z, t)) = φ₂(h(z), τ(z, t))`, from uniqueness of solutions of the Lipschitz field `𝒳₂`
  (`ODE_solution_unique_univ`), and `φ₂(h(z), s) = h(φ₁(z, τ(z, ·)⁻¹(s)))`.
* `OrbitEquivalence.exists_orderIso_extension`, `hbarHomeo_cemb`, `hbarHomeo_corner`,
  `hbarHomeo_image_face_*`: an order isomorphism of `ℝ` extends to `[-∞, ∞]` fixing `±∞`; `h̄`
  carries each boundary face of `[-∞, ∞]²` onto itself and fixes every vertex.
* `OrbitEquivalence.matchEquiv`, `OrbitEquivalence.matchEquiv_spec` and `topEquiv_of_match`:
  the equivalence of Definition 3.1 and what its data are.
* `OrbitEquivalence.image_range_eq_of_conj`: in Definition 3.1 the orbit clause follows from the
  `τ` clause when every `τ(z, ·)` is onto `ℝ`.
* Fully indifferent agents (Appendix A, Part II, Step 0): the phase flows are explicit
  (`isPhaseFlow_indiffA_iff`, `isPhaseFlow_indiffB_iff`, `isPhaseFlow_zero_iff`); the corollaries
  `topEquiv_of_match_indiffA`, `topEquiv_of_match_indiffB`, `topEquiv_of_zero`; a sharper form
  without differentiability, `topEquiv_indiffA`, `topEquiv_indiffB`, and the characterisation
  `exists_prod_equiv_indiffA_iff` of the product-form equivalences.
* Why Step 0 needs the speed ratio to stay bounded ("A homeomorphism of the frozen coordinate
  that merely carries one rest line to the other is not enough"):
  `OrbitEquivalence.not_exists_skew_of_seq`, `OrbitEquivalence.not_exists_skew_of_ratio` and the
  instance `OrbitEquivalence.step0_cube_not_skew` show that for an increasing homeomorphism `α`
  carrying one rest line to the other (here `α(v) = v³`, `OrbitEquivalence.cubeIso`, for the
  game `OrbitEquivalence.step0Game` of `ℰ`, whose two rest lines coincide) there may be no
  equivalence `h(v, w) = (α(v), β(v, w))` at all, whatever `β`; the same game is equivalent with
  `α = id` (`OrbitEquivalence.step0Game_topEquiv`). `OrbitEquivalence.shiftCubeIso`
  (`v ↦ c₂ + (v - c₁)³`) is used for the example with distinct rest lines in `Sufficiency.lean`.
-/

open Set Filter Topology MeasureTheory

namespace DominanceInversion

namespace OrbitEquivalence

/-! ## Calculus on one variable -/

section Primitive

variable {g : ℝ → ℝ}

lemma hasDerivAt_primitive (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, g s) (g t) t :=
  (hg.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma continuous_primitive (hg : Continuous g) :
    Continuous (fun t => ∫ s in (0:ℝ)..t, g s) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_primitive hg t).continuousAt

lemma primitive_strictMono (hg : Continuous g) (hpos : ∀ s, 0 < g s) :
    StrictMono (fun t => ∫ s in (0:ℝ)..t, g s) :=
  strictMono_of_deriv_pos fun t => by rw [(hasDerivAt_primitive hg t).deriv]; exact hpos t

lemma primitive_sub_mul_monotone (hg : Continuous g) {c : ℝ} (hc : ∀ s, c ≤ g s) :
    Monotone (fun t => (∫ s in (0:ℝ)..t, g s) - c * t) := by
  have hd : ∀ t, HasDerivAt (fun t => (∫ s in (0:ℝ)..t, g s) - c * t) (g t - c) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => c * t) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact (hasDerivAt_primitive hg t).sub h2
  exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
    rw [(hd t).deriv]; linarith [hc t]

lemma mul_le_primitive (hg : Continuous g) {c : ℝ} (hc : ∀ s, c ≤ g s) {t : ℝ} (ht : 0 ≤ t) :
    c * t ≤ ∫ s in (0:ℝ)..t, g s := by
  have := primitive_sub_mul_monotone hg hc ht
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at this
  linarith

lemma primitive_le_mul (hg : Continuous g) {c : ℝ} (hc : ∀ s, c ≤ g s) {t : ℝ} (ht : t ≤ 0) :
    (∫ s in (0:ℝ)..t, g s) ≤ c * t := by
  have := primitive_sub_mul_monotone hg hc ht
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at this
  linarith

lemma primitive_surjective (hg : Continuous g) {c : ℝ} (hc0 : 0 < c) (hc : ∀ s, c ≤ g s) :
    Function.Surjective (fun t => ∫ s in (0:ℝ)..t, g s) := by
  refine Continuous.surjective (continuous_primitive hg) ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc0)
    filter_upwards [eventually_ge_atTop 0] with t ht using mul_le_primitive hg hc ht
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot hc0)
    filter_upwards [eventually_le_atBot 0] with t ht using primitive_le_mul hg hc ht

end Primitive

/-- The components of a derivative in `ℝ × ℝ`. -/
lemma hasDerivAt_fst {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => (γ s).1) γ'.1 t := by
  have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def] using this

lemma hasDerivAt_snd {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => (γ s).2) γ'.2 t := by
  have := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def] using this

/-- A solution of `γ' = X(γ)` on all of `ℝ` is continuous. -/
lemma continuous_of_isPhaseFlow {X : ℝ × ℝ → ℝ × ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow X φ) (z : ℝ × ℝ) : Continuous (φ z) :=
  continuous_iff_continuousAt.2 fun t => ((h z).2 t).continuousAt

/-! ## The homeomorphism `h` and the time change `τ` of Step 5 -/

/-- The product map `h(v, w) = (α(v), β(w))` as a homeomorphism of `ℝ²`. -/
def prodHomeo (α β : ℝ ≃o ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  α.toHomeomorph.prodCongr β.toHomeomorph

@[simp] lemma prodHomeo_apply (α β : ℝ ≃o ℝ) (z : ℝ × ℝ) :
    prodHomeo α β z = (α z.1, β z.2) := rfl

/-- The time change of Step 5: `τ(z, t) = ∫₀ᵗ R(φ₁(z, s)) ds` with
`R(v, w) = r_A(w) r_B(v)`. -/
noncomputable def timeChange (rA rB : ℝ → ℝ) (φ₁ : ℝ × ℝ → ℝ → ℝ × ℝ) (z : ℝ × ℝ) (t : ℝ) :
    ℝ :=
  ∫ s in (0:ℝ)..t, rA (φ₁ z s).2 * rB (φ₁ z s).1

section TimeChange

variable {X : ℝ × ℝ → ℝ × ℝ} {φ₁ : ℝ × ℝ → ℝ → ℝ × ℝ} {rA rB : ℝ → ℝ}

lemma continuous_speed (h₁ : IsPhaseFlow X φ₁) (hrA : Continuous rA) (hrB : Continuous rB)
    (z : ℝ × ℝ) : Continuous (fun s => rA (φ₁ z s).2 * rB (φ₁ z s).1) :=
  (hrA.comp (continuous_snd.comp (continuous_of_isPhaseFlow h₁ z))).mul
    (hrB.comp (continuous_fst.comp (continuous_of_isPhaseFlow h₁ z)))

lemma timeChange_zero (z : ℝ × ℝ) : timeChange rA rB φ₁ z 0 = 0 :=
  intervalIntegral.integral_same

lemma hasDerivAt_timeChange (h₁ : IsPhaseFlow X φ₁) (hrA : Continuous rA) (hrB : Continuous rB)
    (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (timeChange rA rB φ₁ z) (rA (φ₁ z t).2 * rB (φ₁ z t).1) t :=
  hasDerivAt_primitive (continuous_speed h₁ hrA hrB z) t

lemma timeChange_strictMono (h₁ : IsPhaseFlow X φ₁) (hrA : Continuous rA)
    (hrB : Continuous rB) (hA : ∀ w, 0 < rA w) (hB : ∀ v, 0 < rB v) (z : ℝ × ℝ) :
    StrictMono (timeChange rA rB φ₁ z) :=
  primitive_strictMono (continuous_speed h₁ hrA hrB z) fun _ => mul_pos (hA _) (hB _)

/-- `τ(z, ·)` is onto `ℝ`: `τ(z, t) ≥ c t` for `t ≥ 0` and `τ(z, t) ≤ c t` for `t ≤ 0`, with
`c = c_A c_B > 0`. -/
lemma timeChange_surjective (h₁ : IsPhaseFlow X φ₁) (hrA : Continuous rA)
    (hrB : Continuous rB) {cA cB : ℝ} (hcA : 0 < cA) (hcB : 0 < cB) (hA : ∀ w, cA ≤ rA w)
    (hB : ∀ v, cB ≤ rB v) (z : ℝ × ℝ) : Function.Surjective (timeChange rA rB φ₁ z) :=
  primitive_surjective (continuous_speed h₁ hrA hrB z) (mul_pos hcA hcB) fun _ =>
    mul_le_mul (hA _) (hB _) hcB.le (hcA.le.trans (hA _))

/-- `τ` is jointly continuous on `ℝ² × ℝ` when the flow `φ₁` is. -/
lemma continuous_timeChange (hc : Continuous (Function.uncurry φ₁)) (hrA : Continuous rA)
    (hrB : Continuous rB) : Continuous (Function.uncurry (timeChange rA rB φ₁)) := by
  have hf : Continuous (Function.uncurry fun (p : (ℝ × ℝ) × ℝ) (s : ℝ) =>
      rA (φ₁ p.1 s).2 * rB (φ₁ p.1 s).1) := by
    have h0 : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => φ₁ q.1.1 q.2 :=
      hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact (hrA.comp (continuous_snd.comp h0)).mul (hrB.comp (continuous_fst.comp h0))
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := 0) (μ := volume) hf continuous_snd
  exact this

end TimeChange

/-! ## The conjugacy -/

section Conjugacy

variable {a₁ b₁ a₂ b₂ : ℝ → ℝ} {K : NNReal} {φ₁ φ₂ : ℝ × ℝ → ℝ → ℝ × ℝ}
  {rA rB : ℝ → ℝ}

/-- Along a solution `u` of `𝒳₁`, reparametrised by a time change `σ` with `σ' = 1 / R(u ∘ σ)`,
the image `h ∘ u ∘ σ` solves `𝒳₂`. This is the identity `h_* 𝒳₁ = R · 𝒳₂ ∘ h`. -/
lemma hasDerivAt_prodHomeo_comp (α β : ℝ ≃o ℝ) (hA : ∀ w, 0 < rA w) (hB : ∀ v, 0 < rB v)
    (hα : ∀ v, HasDerivAt α (rB v) v) (hβ : ∀ w, HasDerivAt β (rA w) w)
    (ha : ∀ w, a₁ w = rA w * a₂ (β w)) (hb : ∀ v, b₁ v = rB v * b₂ (α v))
    {u : ℝ → ℝ × ℝ} {σ : ℝ → ℝ} {s : ℝ}
    (hu : HasDerivAt u (decoupled a₁ b₁ (u (σ s))) (σ s))
    (hσ : HasDerivAt σ (rA (u (σ s)).2 * rB (u (σ s)).1)⁻¹ s) :
    HasDerivAt (fun s => prodHomeo α β (u (σ s)))
      (decoupled a₂ b₂ (prodHomeo α β (u (σ s)))) s := by
  set p := u (σ s) with hp
  have hcomp : HasDerivAt (fun s => u (σ s))
      ((rA p.2 * rB p.1)⁻¹ • decoupled a₁ b₁ p) s := hu.scomp s hσ
  have h1 := (hα p.1).comp s (hasDerivAt_fst hcomp)
  have h2 := (hβ p.2).comp s (hasDerivAt_snd hcomp)
  have hpA := hA p.2
  have hpB := hB p.1
  have e1 : rB p.1 * ((rA p.2 * rB p.1)⁻¹ • decoupled a₁ b₁ p).1 = a₂ (β p.2) := by
    simp only [decoupled, Prod.smul_fst, smul_eq_mul, ha]
    field_simp
  have e2 : rA p.2 * ((rA p.2 * rB p.1)⁻¹ • decoupled a₁ b₁ p).2 = b₂ (α p.1) := by
    simp only [decoupled, Prod.smul_snd, smul_eq_mul, hb]
    field_simp
  rw [e1] at h1
  rw [e2] at h2
  exact h1.prodMk h2

/-- **The conjugacy of Step 5.** With `h(v, w) = (α(v), β(w))` and `τ(z, t) = ∫₀ᵗ R(φ₁(z, s)) ds`,
`h(φ₁(z, t)) = φ₂(h(z), τ(z, t))`; and every point `φ₂(h(z), s)` of the `φ₂`-orbit of `h(z)` is
`h(φ₁(z, σ))` for the time `σ` with `τ(z, σ) = s`. The proof: `s ↦ h(φ₁(z, τ(z, ·)⁻¹(s)))`
solves `y' = 𝒳₂(y)` with value `h(z)` at `0`, so it is `φ₂(h(z), ·)` by uniqueness for the
Lipschitz field `𝒳₂`. -/
theorem eq_comp_symm_of_match (hL : LipschitzWith K (decoupled a₂ b₂))
    (h₁ : IsPhaseFlow (decoupled a₁ b₁) φ₁) (h₂ : IsPhaseFlow (decoupled a₂ b₂) φ₂)
    (α β : ℝ ≃o ℝ) (hrA : Continuous rA) (hrB : Continuous rB)
    {cA cB : ℝ} (hcA : 0 < cA) (hcB : 0 < cB) (hA : ∀ w, cA ≤ rA w) (hB : ∀ v, cB ≤ rB v)
    (hα : ∀ v, HasDerivAt α (rB v) v) (hβ : ∀ w, HasDerivAt β (rA w) w)
    (ha : ∀ w, a₁ w = rA w * a₂ (β w)) (hb : ∀ v, b₁ v = rB v * b₂ (α v)) (z : ℝ × ℝ) :
    ∃ e : ℝ ≃o ℝ, (∀ t, e t = timeChange rA rB φ₁ z t) ∧
      φ₂ (prodHomeo α β z) = fun s => prodHomeo α β (φ₁ z (e.symm s)) := by
  have hApos : ∀ w, 0 < rA w := fun w => hcA.trans_le (hA w)
  have hBpos : ∀ v, 0 < rB v := fun v => hcB.trans_le (hB v)
  have hmono := timeChange_strictMono h₁ hrA hrB hApos hBpos z
  have hsurj := timeChange_surjective h₁ hrA hrB hcA hcB hA hB z
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _ hmono hsurj with he
  have he_apply : ∀ t, e t = timeChange rA rB φ₁ z t := fun t => rfl
  refine ⟨e, he_apply, ?_⟩
  have hσ : ∀ s, HasDerivAt e.symm
      (rA (φ₁ z (e.symm s)).2 * rB (φ₁ z (e.symm s)).1)⁻¹ s := by
    intro s
    refine HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (hasDerivAt_timeChange h₁ hrA hrB z (e.symm s))
      (mul_pos (hApos _) (hBpos _)).ne' (Eventually.of_forall fun y => ?_)
    rw [← he_apply]
    exact e.apply_symm_apply y
  have hγ : ∀ s, HasDerivAt (fun s => prodHomeo α β (φ₁ z (e.symm s)))
      (decoupled a₂ b₂ (prodHomeo α β (φ₁ z (e.symm s)))) s := fun s =>
    hasDerivAt_prodHomeo_comp α β hApos hBpos hα hβ ha hb ((h₁ z).2 _) (hσ s)
  have h0 : e.symm 0 = 0 := by
    rw [OrderIso.symm_apply_eq, he_apply, timeChange_zero]
  symm
  refine ODE_solution_unique_univ (v := fun _ => decoupled a₂ b₂) (s := fun _ => univ)
    (K := K) (t₀ := 0) (fun _ => hL.lipschitzOnWith) (fun s => ⟨hγ s, trivial⟩)
    (fun s => ⟨(h₂ _).2 s, trivial⟩) ?_
  simp only [h0, (h₁ z).1, (h₂ _).1]

/-- **The conjugacy of Step 5**: `h(φ₁(z, t)) = φ₂(h(z), τ(z, t))`. -/
theorem conj_of_match (hL : LipschitzWith K (decoupled a₂ b₂))
    (h₁ : IsPhaseFlow (decoupled a₁ b₁) φ₁) (h₂ : IsPhaseFlow (decoupled a₂ b₂) φ₂)
    (α β : ℝ ≃o ℝ) (hrA : Continuous rA) (hrB : Continuous rB)
    {cA cB : ℝ} (hcA : 0 < cA) (hcB : 0 < cB) (hA : ∀ w, cA ≤ rA w) (hB : ∀ v, cB ≤ rB v)
    (hα : ∀ v, HasDerivAt α (rB v) v) (hβ : ∀ w, HasDerivAt β (rA w) w)
    (ha : ∀ w, a₁ w = rA w * a₂ (β w)) (hb : ∀ v, b₁ v = rB v * b₂ (α v)) (z : ℝ × ℝ)
    (t : ℝ) : prodHomeo α β (φ₁ z t) = φ₂ (prodHomeo α β z) (timeChange rA rB φ₁ z t) := by
  obtain ⟨e, he, heq⟩ :=
    eq_comp_symm_of_match hL h₁ h₂ α β hrA hrB hcA hcB hA hB hα hβ ha hb z
  rw [heq, ← he]
  simp only [OrderIso.symm_apply_apply]

end Conjugacy

/-! ## The orbit clause of Definition 3.1 from the `τ` clause -/

/-- In Definition 3.1 the orbit clause `h(𝒪(z, φ)) = 𝒪(h(z), ψ)` follows from the `τ` clause
`h(φ(z, t)) = ψ(h(z), τ(z, t))` when `τ(z, ·)` is onto `ℝ`. (Without ontoness only the inclusion
`⊆` follows. The paper's Step 5 asserts that its `τ` is jointly continuous, strictly increasing
and zero at `0`, but not that it is onto; in the construction here it is,
`OrbitEquivalence.timeChange_surjective`.) -/
theorem image_range_eq_of_conj {X : Type*} {φ ψ : X → ℝ → X} (h : X → X) (τ : X → ℝ → ℝ)
    (z : X) (hconj : ∀ t, h (φ z t) = ψ (h z) (τ z t)) (hsurj : Function.Surjective (τ z)) :
    h '' Set.range (φ z) = Set.range (ψ (h z)) := by
  ext q
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨τ z t, (hconj t).symm⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := hsurj s
    exact ⟨φ z t, ⟨t, rfl⟩, hconj t⟩

/-- Without ontoness of `τ(z, ·)` the `τ` clause still gives one inclusion of the orbit
clause. -/
theorem image_range_subset_of_conj {X : Type*} {φ ψ : X → ℝ → X} (h : X → X)
    (τ : X → ℝ → ℝ) (z : X) (hconj : ∀ t, h (φ z t) = ψ (h z) (τ z t)) :
    h '' Set.range (φ z) ⊆ Set.range (ψ (h z)) := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  exact ⟨τ z t, (hconj t).symm⟩

/-! ## The extension to `[-∞, ∞]²` -/

/-- The extension of an order isomorphism of `ℝ` to `[-∞, ∞]`, fixing `±∞`. -/
def extendEReal (α : ℝ ≃o ℝ) : EReal ≃o EReal := α.withTopCongr.withBotCongr

@[simp] lemma extendEReal_coe (α : ℝ ≃o ℝ) (x : ℝ) :
    extendEReal α (x : EReal) = ((α x : ℝ) : EReal) := rfl

@[simp] lemma extendEReal_top (α : ℝ ≃o ℝ) : extendEReal α ⊤ = ⊤ := (extendEReal α).map_top

@[simp] lemma extendEReal_bot (α : ℝ ≃o ℝ) : extendEReal α ⊥ = ⊥ := (extendEReal α).map_bot

@[simp] lemma extendEReal_eq_top_iff (α : ℝ ≃o ℝ) {x : EReal} :
    extendEReal α x = ⊤ ↔ x = ⊤ :=
  map_eq_top_iff (extendEReal α)

@[simp] lemma extendEReal_eq_bot_iff (α : ℝ ≃o ℝ) {x : EReal} :
    extendEReal α x = ⊥ ↔ x = ⊥ :=
  map_eq_bot_iff (extendEReal α)

/-- An order isomorphism of `ℝ` extends to an order isomorphism of `[-∞, ∞]` (hence a
homeomorphism for the order topology) that fixes `⊤` and `⊥`. -/
theorem exists_orderIso_extension (α : ℝ ≃o ℝ) :
    ∃ ᾱ : EReal ≃o EReal, (∀ x : ℝ, ᾱ x = α x) ∧ ᾱ ⊤ = ⊤ ∧ ᾱ ⊥ = ⊥ :=
  ⟨extendEReal α, fun _ => rfl, extendEReal_top α, extendEReal_bot α⟩

/-- The extension `h̄(p, q) = (ᾱ(p), β̄(q))` of the product map to `[-∞, ∞]²`. -/
noncomputable def hbarHomeo (α β : ℝ ≃o ℝ) : EReal × EReal ≃ₜ EReal × EReal :=
  (extendEReal α).toHomeomorph.prodCongr (extendEReal β).toHomeomorph

@[simp] lemma hbarHomeo_apply (α β : ℝ ≃o ℝ) (p : EReal × EReal) :
    hbarHomeo α β p = (extendEReal α p.1, extendEReal β p.2) := rfl

lemma hbarHomeo_symm_apply (α β : ℝ ≃o ℝ) (p : EReal × EReal) :
    (hbarHomeo α β).symm p = ((extendEReal α).symm p.1, (extendEReal β).symm p.2) := rfl

/-- `h̄` extends `h`. -/
lemma hbarHomeo_cemb (α β : ℝ ≃o ℝ) (z : ℝ × ℝ) :
    hbarHomeo α β (cemb z) = cemb (prodHomeo α β z) := rfl

/-- `h̄` fixes every vertex of `[-∞, ∞]²`. -/
lemma hbarHomeo_corner (α β : ℝ ≃o ℝ) {p : EReal × EReal} (hp : p ∈ corners) :
    hbarHomeo α β p = p := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨h1 | h1, h2 | h2⟩ := hp <;> simp_all

/-- `h̄` carries a point to the face `{p.1 = ⊤}` iff the point lies on it. -/
lemma hbarHomeo_fst_eq_top_iff (α β : ℝ ≃o ℝ) (p : EReal × EReal) :
    (hbarHomeo α β p).1 = ⊤ ↔ p.1 = ⊤ := by simp

lemma hbarHomeo_fst_eq_bot_iff (α β : ℝ ≃o ℝ) (p : EReal × EReal) :
    (hbarHomeo α β p).1 = ⊥ ↔ p.1 = ⊥ := by simp

lemma hbarHomeo_snd_eq_top_iff (α β : ℝ ≃o ℝ) (p : EReal × EReal) :
    (hbarHomeo α β p).2 = ⊤ ↔ p.2 = ⊤ := by simp

lemma hbarHomeo_snd_eq_bot_iff (α β : ℝ ≃o ℝ) (p : EReal × EReal) :
    (hbarHomeo α β p).2 = ⊥ ↔ p.2 = ⊥ := by simp

lemma hbarHomeo_image_eq_of_iff (α β : ℝ ≃o ℝ) {S : Set (EReal × EReal)}
    (hS : ∀ p, hbarHomeo α β p ∈ S ↔ p ∈ S) : hbarHomeo α β '' S = S := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hS p).2 hp
  · intro hq
    refine ⟨(hbarHomeo α β).symm q, ?_, (hbarHomeo α β).apply_symm_apply q⟩
    rw [← hS, Homeomorph.apply_symm_apply]
    exact hq

/-- "carrying each boundary face onto itself" (Step 5): the face `{p.1 = ⊤}`. -/
lemma hbarHomeo_image_face_fst_top (α β : ℝ ≃o ℝ) :
    hbarHomeo α β '' {p | p.1 = ⊤} = {p | p.1 = ⊤} :=
  hbarHomeo_image_eq_of_iff α β fun p => hbarHomeo_fst_eq_top_iff α β p

lemma hbarHomeo_image_face_fst_bot (α β : ℝ ≃o ℝ) :
    hbarHomeo α β '' {p | p.1 = ⊥} = {p | p.1 = ⊥} :=
  hbarHomeo_image_eq_of_iff α β fun p => hbarHomeo_fst_eq_bot_iff α β p

lemma hbarHomeo_image_face_snd_top (α β : ℝ ≃o ℝ) :
    hbarHomeo α β '' {p | p.2 = ⊤} = {p | p.2 = ⊤} :=
  hbarHomeo_image_eq_of_iff α β fun p => hbarHomeo_snd_eq_top_iff α β p

lemma hbarHomeo_image_face_snd_bot (α β : ℝ ≃o ℝ) :
    hbarHomeo α β '' {p | p.2 = ⊥} = {p | p.2 = ⊥} :=
  hbarHomeo_image_eq_of_iff α β fun p => hbarHomeo_snd_eq_bot_iff α β p

/-- `h̄` maps the interior `cemb(ℝ²)` onto itself. -/
lemma hbarHomeo_image_range_cemb (α β : ℝ ≃o ℝ) :
    hbarHomeo α β '' Set.range cemb = Set.range cemb := by
  ext q
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨prodHomeo α β z, (hbarHomeo_cemb α β z).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨cemb ((prodHomeo α β).symm z), ⟨_, rfl⟩, ?_⟩
    rw [hbarHomeo_cemb, Homeomorph.apply_symm_apply]

/-! ## The equivalence -/

variable {a₁ b₁ a₂ b₂ : ℝ → ℝ} {K : NNReal} {φ₁ φ₂ : ℝ × ℝ → ℝ → ℝ × ℝ}

/-- The vertex-preserving topological equivalence of Definition 3.1 built in Step 5:
`h(v, w) = (α(v), β(w))`, `τ(z, t) = ∫₀ᵗ r_A(φ₁(z, s)₂) r_B(φ₁(z, s)₁) ds`,
`h̄(p, q) = (ᾱ(p), β̄(q))`. -/
noncomputable def matchEquiv (hL : LipschitzWith K (decoupled a₂ b₂))
    (h₁ : IsPhaseFlow (decoupled a₁ b₁) φ₁) (h₂ : IsPhaseFlow (decoupled a₂ b₂) φ₂)
    (hc : Continuous (Function.uncurry φ₁))
    (α β : ℝ ≃o ℝ) (rA rB : ℝ → ℝ) (hrA : Continuous rA) (hrB : Continuous rB)
    (hA : ∃ c > 0, ∀ w, c ≤ rA w) (hB : ∃ c > 0, ∀ v, c ≤ rB v)
    (hα : ∀ v, HasDerivAt α (rB v) v) (hβ : ∀ w, HasDerivAt β (rA w) w)
    (ha : ∀ w, a₁ w = rA w * a₂ (β w)) (hb : ∀ v, b₁ v = rB v * b₂ (α v)) :
    VertexPreservingEquiv cemb corners φ₁ φ₂ where
  h := prodHomeo α β
  τ := timeChange rA rB φ₁
  orbit_eq := fun z => by
    obtain ⟨cA, hcA, hA⟩ := hA
    obtain ⟨cB, hcB, hB⟩ := hB
    exact image_range_eq_of_conj (prodHomeo α β) (timeChange rA rB φ₁) z
      (conj_of_match hL h₁ h₂ α β hrA hrB hcA hcB hA hB hα hβ ha hb z)
      (timeChange_surjective h₁ hrA hrB hcA hcB hA hB z)
  τ_continuous := continuous_timeChange hc hrA hrB
  τ_strictMono := fun z => by
    obtain ⟨cA, hcA, hA⟩ := hA
    obtain ⟨cB, hcB, hB⟩ := hB
    exact timeChange_strictMono h₁ hrA hrB (fun w => hcA.trans_le (hA w))
      (fun v => hcB.trans_le (hB v)) z
  τ_zero := fun z => timeChange_zero z
  conj := fun z t => by
    obtain ⟨cA, hcA, hA⟩ := hA
    obtain ⟨cB, hcB, hB⟩ := hB
    exact conj_of_match hL h₁ h₂ α β hrA hrB hcA hcB hA hB hα hβ ha hb z t
  hbar := hbarHomeo α β
  hbar_continuous := (hbarHomeo α β).continuous
  hbar_emb := hbarHomeo_cemb α β
  hbar_vertex := fun _ hp => hbarHomeo_corner α β hp

/-- What `matchEquiv` is. `h(v, w) = (α(v), β(w))`;
`τ(z, t) = ∫₀ᵗ r_A(φ₁(z, s)₂) r_B(φ₁(z, s)₁) ds`, which is differentiable in `t` with
derivative `R(φ₁(z, t))` and onto `ℝ`; `h̄ = (ᾱ, β̄)`, which carries each of the four boundary
faces of `[-∞, ∞]²` onto itself (and fixes every vertex, a field of the structure). -/
theorem matchEquiv_spec (hL : LipschitzWith K (decoupled a₂ b₂))
    (h₁ : IsPhaseFlow (decoupled a₁ b₁) φ₁) (h₂ : IsPhaseFlow (decoupled a₂ b₂) φ₂)
    (hc : Continuous (Function.uncurry φ₁))
    (α β : ℝ ≃o ℝ) (rA rB : ℝ → ℝ) (hrA : Continuous rA) (hrB : Continuous rB)
    (hA : ∃ c > 0, ∀ w, c ≤ rA w) (hB : ∃ c > 0, ∀ v, c ≤ rB v)
    (hα : ∀ v, HasDerivAt α (rB v) v) (hβ : ∀ w, HasDerivAt β (rA w) w)
    (ha : ∀ w, a₁ w = rA w * a₂ (β w)) (hb : ∀ v, b₁ v = rB v * b₂ (α v)) :
    let E := matchEquiv hL h₁ h₂ hc α β rA rB hrA hrB hA hB hα hβ ha hb
    (∀ z, E.h z = (α z.1, β z.2)) ∧
    (∀ z t, E.τ z t = ∫ s in (0:ℝ)..t, rA (φ₁ z s).2 * rB (φ₁ z s).1) ∧
    (∀ z t, HasDerivAt (E.τ z) (rA (φ₁ z t).2 * rB (φ₁ z t).1) t) ∧
    (∀ z, Function.Surjective (E.τ z)) ∧
    (∀ p, E.hbar p = (extendEReal α p.1, extendEReal β p.2)) ∧
    E.hbar '' {p | p.1 = ⊤} = {p | p.1 = ⊤} ∧ E.hbar '' {p | p.1 = ⊥} = {p | p.1 = ⊥} ∧
    E.hbar '' {p | p.2 = ⊤} = {p | p.2 = ⊤} ∧ E.hbar '' {p | p.2 = ⊥} = {p | p.2 = ⊥} := by
  intro E
  obtain ⟨cA, hcA, hA'⟩ := hA
  obtain ⟨cB, hcB, hB'⟩ := hB
  exact ⟨fun _ => rfl, fun _ _ => rfl, hasDerivAt_timeChange h₁ hrA hrB,
    timeChange_surjective h₁ hrA hrB hcA hcB hA' hB', fun _ => rfl,
    hbarHomeo_image_face_fst_top α β, hbarHomeo_image_face_fst_bot α β,
    hbarHomeo_image_face_snd_top α β, hbarHomeo_image_face_snd_bot α β⟩

end OrbitEquivalence

open OrbitEquivalence

/-- **Appendix A, Part II, Step 5 (the abstract core).** "Define `h` on each closed quadrant as
the energy-coordinate transport `h ≜ (p_Lin, q_Lin)⁻¹ ∘ (p_Log, q_Log)` ... Setting
`τ(z, t) = ∫₀ᵗ R(φ_Log(z, s)) ds` then gives a jointly continuous function, strictly increasing in
`t` with `τ(z, 0) = 0`, and `h(φ_Log(z, t)) = φ_Lin(h(z), τ(z, t))` holds because both sides start
at `h(z)` and traverse the same `(p, q)`-path at equal speeds under this time change. Finally,
coercivity extends each coordinate map to a homeomorphism of the compactified quadrant
`[0, ∞]²`, so `h` extends continuously to `h̄ : 𝓜̄ → 𝓜̄`, carrying each boundary face onto itself
and fixing every vertex ... This gives the vertex-preserving topological equivalence required by
Definition 3.1."

Here the energy-coordinate transport is a product map `h(v, w) = (α(v), β(w))` of two increasing
homeomorphisms; the hypotheses are what the energy matching supplies for each agent: the
velocities are matched, `a₁ = r_A · a₂ ∘ β` and `b₁ = r_B · b₂ ∘ α`, by continuous rates
bounded below by a positive constant, which are the derivatives of the matchings, `β' = r_A` and
`α' = r_B`. `φ₁` is a jointly continuous phase flow of `𝒳₁ = decoupled a₁ b₁` (the log-linear
field), `φ₂` a phase flow of the Lipschitz field `𝒳₂ = decoupled a₂ b₂` (the linear field).
The equivalence is `OrbitEquivalence.matchEquiv`. -/
theorem topEquiv_of_match {a₁ b₁ a₂ b₂ : ℝ → ℝ} {K : NNReal}
    (hL : LipschitzWith K (decoupled a₂ b₂))
    {φ₁ φ₂ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h₁ : IsPhaseFlow (decoupled a₁ b₁) φ₁) (h₂ : IsPhaseFlow (decoupled a₂ b₂) φ₂)
    (hc : Continuous (Function.uncurry φ₁))
    (α β : ℝ ≃o ℝ) (rA rB : ℝ → ℝ) (hrA : Continuous rA) (hrB : Continuous rB)
    (hA : ∃ c > 0, ∀ w, c ≤ rA w) (hB : ∃ c > 0, ∀ v, c ≤ rB v)
    (hα : ∀ v, HasDerivAt α (rB v) v) (hβ : ∀ w, HasDerivAt β (rA w) w)
    (ha : ∀ w, a₁ w = rA w * a₂ (β w)) (hb : ∀ v, b₁ v = rB v * b₂ (α v)) :
    TopologicallyEquivalent cemb corners φ₁ φ₂ :=
  ⟨matchEquiv hL h₁ h₂ hc α β rA rB hrA hrB hA hB hα hβ ha hb⟩

/-! ## Fully indifferent agents (Appendix A, Part II, Step 0) -/

namespace OrbitEquivalence

/-- For a fully indifferent agent A (`v̇ = 0`) the phase flow is explicit:
`φ((v, w), t) = (v, w + b(v) t)`. In particular it exists and is unique. -/
theorem isPhaseFlow_indiffA_iff {b : ℝ → ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ} :
    IsPhaseFlow (decoupled (fun _ => 0) b) φ ↔ ∀ z t, φ z t = (z.1, z.2 + b z.1 * t) := by
  constructor
  · intro hφ z t
    have hd : ∀ s, HasDerivAt (φ z) (0, b (φ z s).1) s := (hφ z).2
    have h1 : ∀ s, (φ z s).1 = z.1 := by
      intro s
      have hd1 : ∀ s, HasDerivAt (fun s => (φ z s).1) 0 s := fun s => hasDerivAt_fst (hd s)
      have := is_const_of_deriv_eq_zero (fun s => (hd1 s).differentiableAt)
        (fun s => (hd1 s).deriv) s 0
      simpa [(hφ z).1] using this
    have hd2 : ∀ s, HasDerivAt (fun s => (φ z s).2 - b z.1 * s) 0 s := by
      intro s
      have h2 := hasDerivAt_snd (hd s)
      have h3 : HasDerivAt (fun s : ℝ => b z.1 * s) (b z.1) s := by
        simpa using (hasDerivAt_id s).const_mul (b z.1)
      have := h2.sub h3
      simp only [h1, sub_self] at this
      exact this
    have := is_const_of_deriv_eq_zero (fun s => (hd2 s).differentiableAt)
      (fun s => (hd2 s).deriv) t 0
    simp only [(hφ z).1, mul_zero, sub_zero] at this
    exact Prod.ext (h1 t) (by simp only; linarith)
  · intro hφ z
    have he : φ z = fun t => (z.1, z.2 + b z.1 * t) := funext (hφ z)
    refine ⟨by simp [he], fun t => ?_⟩
    rw [he]
    have h3 : HasDerivAt (fun s : ℝ => z.2 + b z.1 * s) (b z.1) t := by
      simpa using ((hasDerivAt_id t).const_mul (b z.1)).const_add z.2
    exact (hasDerivAt_const t z.1).prodMk h3

/-- For a fully indifferent agent B (`ẇ = 0`): `φ((v, w), t) = (v + a(w) t, w)`. -/
theorem isPhaseFlow_indiffB_iff {a : ℝ → ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ} :
    IsPhaseFlow (decoupled a (fun _ => 0)) φ ↔ ∀ z t, φ z t = (z.1 + a z.2 * t, z.2) := by
  constructor
  · intro hφ z t
    have hd : ∀ s, HasDerivAt (φ z) (a (φ z s).2, 0) s := (hφ z).2
    have h1 : ∀ s, (φ z s).2 = z.2 := by
      intro s
      have hd1 : ∀ s, HasDerivAt (fun s => (φ z s).2) 0 s := fun s => hasDerivAt_snd (hd s)
      have := is_const_of_deriv_eq_zero (fun s => (hd1 s).differentiableAt)
        (fun s => (hd1 s).deriv) s 0
      simpa [(hφ z).1] using this
    have hd2 : ∀ s, HasDerivAt (fun s => (φ z s).1 - a z.2 * s) 0 s := by
      intro s
      have h2 := hasDerivAt_fst (hd s)
      have h3 : HasDerivAt (fun s : ℝ => a z.2 * s) (a z.2) s := by
        simpa using (hasDerivAt_id s).const_mul (a z.2)
      have := h2.sub h3
      simp only [h1, sub_self] at this
      exact this
    have := is_const_of_deriv_eq_zero (fun s => (hd2 s).differentiableAt)
      (fun s => (hd2 s).deriv) t 0
    simp only [(hφ z).1, mul_zero, sub_zero] at this
    exact Prod.ext (by simp only; linarith) (h1 t)
  · intro hφ z
    have he : φ z = fun t => (z.1 + a z.2 * t, z.2) := funext (hφ z)
    refine ⟨by simp [he], fun t => ?_⟩
    rw [he]
    have h3 : HasDerivAt (fun s : ℝ => z.1 + a z.2 * s) (a z.2) t := by
      simpa using ((hasDerivAt_id t).const_mul (a z.2)).const_add z.1
    exact h3.prodMk (hasDerivAt_const t z.2)

/-- When both agents are fully indifferent the phase flow is the constant flow `φ(z, t) = z`. -/
theorem isPhaseFlow_zero_iff {φ : ℝ × ℝ → ℝ → ℝ × ℝ} :
    IsPhaseFlow (decoupled (fun _ => 0) (fun _ => 0)) φ ↔ ∀ z t, φ z t = z := by
  rw [isPhaseFlow_indiffA_iff]
  simp

lemma lipschitzWith_decoupled_zero_left {b : ℝ → ℝ} {K : NNReal} (hb : LipschitzWith K b) :
    LipschitzWith K (decoupled (fun _ => 0) b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [decoupled, Prod.dist_eq, dist_self]
  refine max_le (by positivity) ((hb.dist_le_mul _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) K.2

lemma lipschitzWith_decoupled_zero_right {a : ℝ → ℝ} {K : NNReal} (ha : LipschitzWith K a) :
    LipschitzWith K (decoupled a (fun _ => 0)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [decoupled, Prod.dist_eq, dist_self]
  refine max_le ((ha.dist_le_mul _ _).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) K.2

end OrbitEquivalence

/-- **Appendix A, Part II, Step 0, agent A fully indifferent**, as a corollary of
`topEquiv_of_match` with `β = id`, `r_A = 1`. "If an agent is fully degenerate, its velocity
vanishes identically under both models, and the joint dynamics reduce to a family of
one-dimensional flows in the opponent's coordinate with the degenerate agent's coordinate
constant." Here `a₁ = a₂ = 0`; the flows are `φᵢ((v, w), t) = (v, w + bᵢ(v) t)`
(`OrbitEquivalence.isPhaseFlow_indiffA_iff`), so their joint continuity is automatic. The
hypotheses on `α, r_B` are those of `topEquiv_of_match`; `topEquiv_indiffA` needs less. -/
theorem topEquiv_of_match_indiffA {b₁ b₂ : ℝ → ℝ} {K : NNReal} (hL : LipschitzWith K b₂)
    {φ₁ φ₂ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h₁ : IsPhaseFlow (decoupled (fun _ => 0) b₁) φ₁)
    (h₂ : IsPhaseFlow (decoupled (fun _ => 0) b₂) φ₂)
    (α : ℝ ≃o ℝ) (rB : ℝ → ℝ) (hrB : Continuous rB) (hB : ∃ c > 0, ∀ v, c ≤ rB v)
    (hα : ∀ v, HasDerivAt α (rB v) v) (hb : ∀ v, b₁ v = rB v * b₂ (α v)) :
    TopologicallyEquivalent cemb corners φ₁ φ₂ := by
  have hb₁ : Continuous b₁ := by
    have : b₁ = fun v => rB v * b₂ (α v) := funext hb
    rw [this]
    exact hrB.mul (hL.continuous.comp α.continuous)
  have hc : Continuous (Function.uncurry φ₁) := by
    have : Function.uncurry φ₁ = fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2 + b₁ p.1.1 * p.2) :=
      funext fun p => OrbitEquivalence.isPhaseFlow_indiffA_iff.1 h₁ p.1 p.2
    rw [this]
    fun_prop
  exact topEquiv_of_match (a₁ := fun _ => 0) (a₂ := fun _ => 0)
    (OrbitEquivalence.lipschitzWith_decoupled_zero_left hL) h₁ h₂ hc α (OrderIso.refl ℝ)
    (fun _ => 1) rB continuous_const hrB ⟨1, one_pos, fun _ => le_rfl⟩ hB hα
    (fun w => hasDerivAt_id w) (fun _ => by simp) hb

/-- **Appendix A, Part II, Step 0, agent B fully indifferent**, the symmetric corollary of
`topEquiv_of_match` (`b₁ = b₂ = 0`, `α = id`, `r_B = 1`). -/
theorem topEquiv_of_match_indiffB {a₁ a₂ : ℝ → ℝ} {K : NNReal} (hL : LipschitzWith K a₂)
    {φ₁ φ₂ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h₁ : IsPhaseFlow (decoupled a₁ (fun _ => 0)) φ₁)
    (h₂ : IsPhaseFlow (decoupled a₂ (fun _ => 0)) φ₂)
    (β : ℝ ≃o ℝ) (rA : ℝ → ℝ) (hrA : Continuous rA) (hA : ∃ c > 0, ∀ w, c ≤ rA w)
    (hβ : ∀ w, HasDerivAt β (rA w) w) (ha : ∀ w, a₁ w = rA w * a₂ (β w)) :
    TopologicallyEquivalent cemb corners φ₁ φ₂ := by
  have ha₁ : Continuous a₁ := by
    have : a₁ = fun w => rA w * a₂ (β w) := funext ha
    rw [this]
    exact hrA.mul (hL.continuous.comp β.continuous)
  have hc : Continuous (Function.uncurry φ₁) := by
    have : Function.uncurry φ₁ = fun p : (ℝ × ℝ) × ℝ => (p.1.1 + a₁ p.1.2 * p.2, p.1.2) :=
      funext fun p => OrbitEquivalence.isPhaseFlow_indiffB_iff.1 h₁ p.1 p.2
    rw [this]
    fun_prop
  exact topEquiv_of_match (b₁ := fun _ => 0) (b₂ := fun _ => 0)
    (OrbitEquivalence.lipschitzWith_decoupled_zero_right hL) h₁ h₂ hc (OrderIso.refl ℝ) β
    rA (fun _ => 1) hrA continuous_const hA ⟨1, one_pos, fun _ => le_rfl⟩
    (fun v => hasDerivAt_id v) hβ ha (fun _ => by simp)

/-- **Appendix A, Part II, Step 0, both agents fully indifferent**: "If the opponent is also
degenerate, both joint fields are identically zero and the flows are trivially equivalent." Both
flows are the constant flow (`OrbitEquivalence.isPhaseFlow_zero_iff`); a corollary of
`topEquiv_of_match` with `α = β = id`, `r_A = r_B = 1`, so `h = id` and `τ(z, t) = t`. -/
theorem topEquiv_of_zero {φ₁ φ₂ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h₁ : IsPhaseFlow (decoupled (fun _ => 0) (fun _ => 0)) φ₁)
    (h₂ : IsPhaseFlow (decoupled (fun _ => 0) (fun _ => 0)) φ₂) :
    TopologicallyEquivalent cemb corners φ₁ φ₂ :=
  topEquiv_of_match_indiffA (K := 0) (LipschitzWith.const 0) h₁ h₂ (OrderIso.refl ℝ)
    (fun _ => 1) continuous_const ⟨1, one_pos, fun _ => le_rfl⟩ (fun v => hasDerivAt_id v)
    (fun _ => by simp)

/-! ### Step 0 with a product map and a linear time change

For a fully indifferent agent A the conjugacy can be written down directly:
`h(v, w) = (α(v), w)`, `τ((v, w), t) = r(v) t`. No differentiability of `α` and no Lipschitz
condition is needed; what is needed is that the ratio of the two speeds at matched points,
`b₁(v) / b₂(α(v))`, extends to a continuous positive function `r` across the rest line. This is
also necessary for an equivalence whose homeomorphism has this product form
(`exists_prod_equiv_indiffA_iff`). -/

namespace OrbitEquivalence

variable {a₁ a₂ b₁ b₂ : ℝ → ℝ} {φ₁ φ₂ : ℝ × ℝ → ℝ → ℝ × ℝ}

lemma indiffA_conj (h₁ : IsPhaseFlow (decoupled (fun _ => 0) b₁) φ₁)
    (h₂ : IsPhaseFlow (decoupled (fun _ => 0) b₂) φ₂) (α : ℝ ≃o ℝ) (r : ℝ → ℝ)
    (hb : ∀ v, b₁ v = r v * b₂ (α v)) (z : ℝ × ℝ) (t : ℝ) :
    prodHomeo α (OrderIso.refl ℝ) (φ₁ z t) =
      φ₂ (prodHomeo α (OrderIso.refl ℝ) z) (r z.1 * t) := by
  rw [isPhaseFlow_indiffA_iff.1 h₁, isPhaseFlow_indiffA_iff.1 h₂]
  simp only [prodHomeo_apply, OrderIso.refl_apply, hb]
  ext <;> simp only; ring

/-- The equivalence of Step 0 for a fully indifferent agent A: `h(v, w) = (α(v), w)`,
`τ((v, w), t) = r(v) t`, `h̄ = (ᾱ, id)`. -/
noncomputable def indiffAEquiv (h₁ : IsPhaseFlow (decoupled (fun _ => 0) b₁) φ₁)
    (h₂ : IsPhaseFlow (decoupled (fun _ => 0) b₂) φ₂) (α : ℝ ≃o ℝ) (r : ℝ → ℝ)
    (hr : Continuous r) (hpos : ∀ v, 0 < r v) (hb : ∀ v, b₁ v = r v * b₂ (α v)) :
    VertexPreservingEquiv cemb corners φ₁ φ₂ where
  h := prodHomeo α (OrderIso.refl ℝ)
  τ := fun z t => r z.1 * t
  orbit_eq := fun z => image_range_eq_of_conj _ (fun z t => r z.1 * t) z
    (indiffA_conj h₁ h₂ α r hb z) fun s => ⟨s / r z.1, by field_simp [(hpos z.1).ne']⟩
  τ_continuous := (hr.comp (continuous_fst.comp continuous_fst)).mul continuous_snd
  τ_strictMono := fun z => strictMono_mul_left_of_pos (hpos z.1)
  τ_zero := fun _ => mul_zero _
  conj := indiffA_conj h₁ h₂ α r hb
  hbar := hbarHomeo α (OrderIso.refl ℝ)
  hbar_continuous := (hbarHomeo α (OrderIso.refl ℝ)).continuous
  hbar_emb := hbarHomeo_cemb α (OrderIso.refl ℝ)
  hbar_vertex := fun _ hp => hbarHomeo_corner α (OrderIso.refl ℝ) hp

/-- In an equivalence whose homeomorphism has the product form `h(v, w) = (α(v), w)`, the
conjugacy forces `b₁(v) t = b₂(α(v)) τ((v, w), t)`; so `τ((v, w), t) = (b₁(v) / b₂(α(v))) t`
wherever `b₂(α(v)) ≠ 0`. -/
theorem prod_equiv_indiffA_tau (h₁ : IsPhaseFlow (decoupled (fun _ => 0) b₁) φ₁)
    (h₂ : IsPhaseFlow (decoupled (fun _ => 0) b₂) φ₂) {Xbar : Type*} [TopologicalSpace Xbar]
    {emb : ℝ × ℝ → Xbar} {V : Set Xbar} (E : VertexPreservingEquiv emb V φ₁ φ₂) (α : ℝ → ℝ)
    (hE : ∀ z, E.h z = (α z.1, z.2)) (z : ℝ × ℝ) (t : ℝ) :
    b₁ z.1 * t = b₂ (α z.1) * E.τ z t := by
  have := congrArg Prod.snd (E.conj z t)
  rw [hE, hE, isPhaseFlow_indiffA_iff.1 h₁, isPhaseFlow_indiffA_iff.1 h₂] at this
  simp only at this
  linarith

theorem prod_equiv_indiffA_tau_eq (h₁ : IsPhaseFlow (decoupled (fun _ => 0) b₁) φ₁)
    (h₂ : IsPhaseFlow (decoupled (fun _ => 0) b₂) φ₂) {Xbar : Type*} [TopologicalSpace Xbar]
    {emb : ℝ × ℝ → Xbar} {V : Set Xbar} (E : VertexPreservingEquiv emb V φ₁ φ₂) (α : ℝ → ℝ)
    (hE : ∀ z, E.h z = (α z.1, z.2)) (z : ℝ × ℝ) (t : ℝ) (hz : b₂ (α z.1) ≠ 0) :
    E.τ z t = b₁ z.1 / b₂ (α z.1) * t := by
  have := prod_equiv_indiffA_tau h₁ h₂ E α hE z t
  field_simp
  linarith

/-- **Product-form equivalences for a fully indifferent agent A.** There is an equivalence in
the sense of Definition 3.1 whose homeomorphism is `h(v, w) = (α(v), w)` if and only if the
speed ratio `b₁(v) / b₂(α(v))` extends to a continuous, strictly positive function on `ℝ`:
`b₁ = r · b₂ ∘ α` with `r` continuous and `r > 0`. (The necessity holds for any
compactification; the sufficiency is `indiffAEquiv`.) -/
theorem exists_prod_equiv_indiffA_iff (h₁ : IsPhaseFlow (decoupled (fun _ => 0) b₁) φ₁)
    (h₂ : IsPhaseFlow (decoupled (fun _ => 0) b₂) φ₂) (α : ℝ ≃o ℝ) :
    (∃ E : VertexPreservingEquiv cemb corners φ₁ φ₂, ∀ z, E.h z = (α z.1, z.2)) ↔
      ∃ r : ℝ → ℝ, Continuous r ∧ (∀ v, 0 < r v) ∧ ∀ v, b₁ v = r v * b₂ (α v) := by
  constructor
  · rintro ⟨E, hE⟩
    refine ⟨fun v => E.τ (v, 0) 1, ?_, fun v => ?_, fun v => ?_⟩
    · exact E.τ_continuous.comp ((continuous_id.prodMk continuous_const).prodMk
        continuous_const)
    · have := E.τ_strictMono (v, 0) zero_lt_one
      rwa [E.τ_zero] at this
    · have := prod_equiv_indiffA_tau h₁ h₂ E α hE (v, 0) 1
      simp only [mul_one] at this
      rw [this, mul_comm]
  · rintro ⟨r, hr, hpos, hb⟩
    exact ⟨indiffAEquiv h₁ h₂ α r hr hpos hb, fun _ => rfl⟩

lemma indiffB_conj (h₁ : IsPhaseFlow (decoupled a₁ (fun _ => 0)) φ₁)
    (h₂ : IsPhaseFlow (decoupled a₂ (fun _ => 0)) φ₂) (β : ℝ ≃o ℝ) (r : ℝ → ℝ)
    (ha : ∀ w, a₁ w = r w * a₂ (β w)) (z : ℝ × ℝ) (t : ℝ) :
    prodHomeo (OrderIso.refl ℝ) β (φ₁ z t) =
      φ₂ (prodHomeo (OrderIso.refl ℝ) β z) (r z.2 * t) := by
  rw [isPhaseFlow_indiffB_iff.1 h₁, isPhaseFlow_indiffB_iff.1 h₂]
  simp only [prodHomeo_apply, OrderIso.refl_apply, ha]
  ext <;> simp only; ring

/-- The equivalence of Step 0 for a fully indifferent agent B: `h(v, w) = (v, β(w))`,
`τ((v, w), t) = r(w) t`, `h̄ = (id, β̄)`. -/
noncomputable def indiffBEquiv (h₁ : IsPhaseFlow (decoupled a₁ (fun _ => 0)) φ₁)
    (h₂ : IsPhaseFlow (decoupled a₂ (fun _ => 0)) φ₂) (β : ℝ ≃o ℝ) (r : ℝ → ℝ)
    (hr : Continuous r) (hpos : ∀ w, 0 < r w) (ha : ∀ w, a₁ w = r w * a₂ (β w)) :
    VertexPreservingEquiv cemb corners φ₁ φ₂ where
  h := prodHomeo (OrderIso.refl ℝ) β
  τ := fun z t => r z.2 * t
  orbit_eq := fun z => image_range_eq_of_conj _ (fun z t => r z.2 * t) z
    (indiffB_conj h₁ h₂ β r ha z) fun s => ⟨s / r z.2, by field_simp [(hpos z.2).ne']⟩
  τ_continuous := (hr.comp (continuous_snd.comp continuous_fst)).mul continuous_snd
  τ_strictMono := fun z => strictMono_mul_left_of_pos (hpos z.2)
  τ_zero := fun _ => mul_zero _
  conj := indiffB_conj h₁ h₂ β r ha
  hbar := hbarHomeo (OrderIso.refl ℝ) β
  hbar_continuous := (hbarHomeo (OrderIso.refl ℝ) β).continuous
  hbar_emb := hbarHomeo_cemb (OrderIso.refl ℝ) β
  hbar_vertex := fun _ hp => hbarHomeo_corner (OrderIso.refl ℝ) β hp

end OrbitEquivalence

/-- **Appendix A, Part II, Step 0, agent A fully indifferent**: "Let
`h(v, w) = (v + c_Lin - c_Log, w)`. The ratio `R(v) = b_Log(v) / b_Lin(v + c_Lin - c_Log)` [...]
extends to a continuous, strictly positive function on `ℝ`. With `τ(z, t) = R(v) t`, each orbit
of the log-linear flow [...] is carried onto the corresponding orbit of the linear flow [...],
and `h` extends to a homeomorphism of the compactified square that fixes every vertex."

Proved for any increasing homeomorphism `α` of the frozen coordinate in place of the
translation: `h(v, w) = (α(v), w)`, `τ((v, w), t) = r(v) t`, where `r` is the speed ratio
`b₁ / (b₂ ∘ α)`, assumed to extend to a continuous, strictly positive function
(`b₁ = r · b₂ ∘ α`), which is the property Step 0 checks for its translation; for this product
form it is also necessary (`exists_prod_equiv_indiffA_iff`). Neither differentiability of `α`
nor a Lipschitz condition is needed. That the translation has this property is
`Sufficiency.step0_speedRatio`, and the resulting equivalence is
`Sufficiency.step0_translation_A`. -/
theorem topEquiv_indiffA {b₁ b₂ : ℝ → ℝ} {φ₁ φ₂ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h₁ : IsPhaseFlow (decoupled (fun _ => 0) b₁) φ₁)
    (h₂ : IsPhaseFlow (decoupled (fun _ => 0) b₂) φ₂) (α : ℝ ≃o ℝ) (r : ℝ → ℝ)
    (hr : Continuous r) (hpos : ∀ v, 0 < r v) (hb : ∀ v, b₁ v = r v * b₂ (α v)) :
    TopologicallyEquivalent cemb corners φ₁ φ₂ :=
  ⟨OrbitEquivalence.indiffAEquiv h₁ h₂ α r hr hpos hb⟩

/-- **Appendix A, Part II, Step 0, agent B fully indifferent** (`ẇ = 0`), the mirror image of
`topEquiv_indiffA`: `h(v, w) = (v, β(w))`, `τ((v, w), t) = r(w) t`.

As in `topEquiv_indiffA`, any increasing homeomorphism `β` whose speed ratio `r` extends to a
continuous, strictly positive function may take the place of the translation. -/
theorem topEquiv_indiffB {a₁ a₂ : ℝ → ℝ} {φ₁ φ₂ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h₁ : IsPhaseFlow (decoupled a₁ (fun _ => 0)) φ₁)
    (h₂ : IsPhaseFlow (decoupled a₂ (fun _ => 0)) φ₂) (β : ℝ ≃o ℝ) (r : ℝ → ℝ)
    (hr : Continuous r) (hpos : ∀ w, 0 < r w) (ha : ∀ w, a₁ w = r w * a₂ (β w)) :
    TopologicallyEquivalent cemb corners φ₁ φ₂ :=
  ⟨OrbitEquivalence.indiffBEquiv h₁ h₂ β r hr hpos ha⟩

/-! ### An increasing homeomorphism matching the rest lines is not enough (Step 0)

Step 0 of Appendix A, Part II, ends: "(A homeomorphism of the frozen coordinate that merely
carries one rest line to the other is not enough: `τ` is continuous only if this speed ratio
stays bounded and positive across the rest line.)" The following shows more: if along a
sequence `v_k` tending to the rest line the speed ratio `b₁(v_k) / b₂(α(v_k))` tends to
infinity (with `b₁(v_k) = 1/k`), NO equivalence whose
homeomorphism has first component `α(v)` exists, whatever its second component `β(v, w)`
(`not_exists_skew_of_seq`; `not_exists_skew_of_ratio` is the case `b₁(v) = v`, `v_k = 1/k`).
The proof telescopes the conjugacy over `k` time steps:
`β(v_k, 1) - β(v_k, 0) = b₂(α(v_k)) Σ_{i<k} τ((v_k, i/k), 1) → 0`, so `h(c, 1) = h(c, 0)`.
Instances: `step0_cube_not_skew` below (whose game has coincident rest lines), and
`Sufficiency.step0_distinct_restLines_not_skew` (distinct rest lines, `Sufficiency.lean`). -/

namespace OrbitEquivalence

/-- No skew-product equivalence `h(v, w) = (α(v), β(v, w))` exists from the flow of
`v̇ = 0, ẇ = b₁(v)` to the flow of `v̇ = 0, ẇ = b₂(v)` if there are `v_k → c` with
`b₁(v_k) = 1/k` (for all large `k`) and `k · b₂(α(v_k)) → 0`, i.e. if along `v_k` the speed
ratio `b₁(v_k) / b₂(α(v_k))` tends to infinity in absolute value. Valid for any
compactification and vertex set. The proof telescopes the conjugacy over `k` time steps of
length `1`, each moving `w` by `1/k`: `β(v_k, 1) - β(v_k, 0) = b₂(α(v_k)) Σ_{i<k} τ((v_k, i/k), 1)
→ 0`, so `h(c, 1) = h(c, 0)`. -/
theorem not_exists_skew_of_seq {Xbar : Type*} [TopologicalSpace Xbar] {emb : ℝ × ℝ → Xbar}
    {V : Set Xbar} {b₁ b₂ : ℝ → ℝ} {φ₁ φ₂ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h₁ : IsPhaseFlow (decoupled (fun _ => 0) b₁) φ₁)
    (h₂ : IsPhaseFlow (decoupled (fun _ => 0) b₂) φ₂) (α : ℝ → ℝ) {c : ℝ} (v : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 c)) (hb : ∀ᶠ k : ℕ in atTop, b₁ (v k) = 1 / k)
    (hratio : Tendsto (fun k : ℕ => (k : ℝ) * b₂ (α (v k))) atTop (𝓝 0)) :
    ¬ ∃ E : VertexPreservingEquiv emb V φ₁ φ₂, ∀ z, (E.h z).1 = α z.1 := by
  rintro ⟨E, hE⟩
  have hstep : ∀ u w, (E.h (u, w + b₁ u)).2 = (E.h (u, w)).2 + b₂ (α u) * E.τ (u, w) 1 := by
    intro u w
    have := congrArg Prod.snd (E.conj (u, w) 1)
    rw [isPhaseFlow_indiffA_iff.1 h₁, isPhaseFlow_indiffA_iff.1 h₂, hE] at this
    simpa using this
  have htel : ∀ u (n : ℕ), (E.h (u, n * b₁ u)).2 =
      (E.h (u, 0)).2 + b₂ (α u) * ∑ i ∈ Finset.range n, E.τ (u, i * b₁ u) 1 := by
    intro u n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : ((n + 1 : ℕ) : ℝ) * b₁ u = n * b₁ u + b₁ u := by push_cast; ring
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← ih, ← hstep, hn]
  -- a bound for `τ(·, 1)` on a compact neighbourhood of `{c} × [0, 1]`
  have hcont : Continuous fun p : ℝ × ℝ => E.τ p 1 :=
    E.τ_continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (c - 1) (c + 1) ×ˢ Icc (0:ℝ) 1) hcont.continuousOn
  set x : ℕ → ℝ := fun k => (E.h (v k, 1)).2 - (E.h (v k, 0)).2 with hx
  have hnear : ∀ᶠ k : ℕ in atTop, v k ∈ Icc (c - 1) (c + 1) :=
    hv.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hbound : ∀ᶠ k : ℕ in atTop, ‖x k‖ ≤ C * |(k : ℝ) * b₂ (α (v k))| := by
    filter_upwards [hb, hnear, eventually_ge_atTop 1] with k hbk hvk hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hb0 : 0 ≤ b₁ (v k) := by rw [hbk]; positivity
    have h1 : (k : ℝ) * b₁ (v k) = 1 := by rw [hbk]; field_simp
    have := htel (v k) k
    rw [h1] at this
    have hxk : x k = b₂ (α (v k)) * ∑ i ∈ Finset.range k, E.τ (v k, i * b₁ (v k)) 1 := by
      simp only [hx]; linarith
    have hterm : ∀ i ∈ Finset.range k, |E.τ (v k, i * b₁ (v k)) 1| ≤ C := by
      intro i hi
      have hi' : (i : ℝ) < k := by exact_mod_cast Finset.mem_range.1 hi
      have hmem : (v k, (i : ℝ) * b₁ (v k)) ∈ Icc (c - 1) (c + 1) ×ˢ Icc (0:ℝ) 1 := by
        refine ⟨hvk, ⟨mul_nonneg i.cast_nonneg hb0, ?_⟩⟩
        exact (mul_le_mul_of_nonneg_right hi'.le hb0).trans h1.le
      have := hC _ hmem
      rwa [Real.norm_eq_abs] at this
    have hsum : |∑ i ∈ Finset.range k, E.τ (v k, i * b₁ (v k)) 1| ≤ k * C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hxk, Real.norm_eq_abs, abs_mul]
    calc |b₂ (α (v k))| * |∑ i ∈ Finset.range k, E.τ (v k, i * b₁ (v k)) 1|
        ≤ |b₂ (α (v k))| * (k * C) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = C * |(k : ℝ) * b₂ (α (v k))| := by rw [abs_mul, abs_of_nonneg hk0.le]; ring
  have hx0 : Tendsto x atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k : ℕ => C * |(k : ℝ) * b₂ (α (v k))|) hbound ?_
    simpa using (hratio.abs.const_mul C)
  have hlim : Tendsto x atTop (𝓝 ((E.h (c, 1)).2 - (E.h (c, 0)).2)) := by
    have ht1 : Tendsto (fun k : ℕ => E.h (v k, 1)) atTop (𝓝 (E.h (c, 1))) :=
      (E.h.continuous.tendsto _).comp (hv.prodMk_nhds tendsto_const_nhds)
    have ht0 : Tendsto (fun k : ℕ => E.h (v k, 0)) atTop (𝓝 (E.h (c, 0))) :=
      (E.h.continuous.tendsto _).comp (hv.prodMk_nhds tendsto_const_nhds)
    exact ((continuous_snd.tendsto _).comp ht1).sub ((continuous_snd.tendsto _).comp ht0)
  have heq2 : (E.h (c, 1)).2 = (E.h (c, 0)).2 := sub_eq_zero.1 (tendsto_nhds_unique hlim hx0)
  have heq : E.h (c, 1) = E.h (c, 0) := Prod.ext (by rw [hE, hE]) heq2
  have := congrArg Prod.snd (E.h.injective heq)
  norm_num at this

/-- No skew-product equivalence `h(v, w) = (α(v), β(v, w))` exists from the flow of
`v̇ = 0, ẇ = v` to the flow of `v̇ = 0, ẇ = b₂(v)` when `k · b₂(α(1/k)) → 0`, i.e. when the speed
ratio `(1/k) / b₂(α(1/k))` tends to infinity in absolute value. Valid for any compactification
and vertex set. The case `b₁(v) = v`, `v_k = 1/k` of `not_exists_skew_of_seq`. -/
theorem not_exists_skew_of_ratio {Xbar : Type*} [TopologicalSpace Xbar] {emb : ℝ × ℝ → Xbar}
    {V : Set Xbar} {b₂ : ℝ → ℝ} {φ₁ φ₂ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h₁ : IsPhaseFlow (decoupled (fun _ => 0) (fun v => v)) φ₁)
    (h₂ : IsPhaseFlow (decoupled (fun _ => 0) b₂) φ₂) (α : ℝ → ℝ)
    (hratio : Tendsto (fun k : ℕ => (k : ℝ) * b₂ (α (1 / k))) atTop (𝓝 0)) :
    ¬ ∃ E : VertexPreservingEquiv emb V φ₁ φ₂, ∀ z, (E.h z).1 = α z.1 :=
  not_exists_skew_of_seq h₁ h₂ α (fun k : ℕ => (1 : ℝ) / k) tendsto_one_div_atTop_nhds_zero_nat
    (Eventually.of_forall fun _ => rfl) hratio

/-- `v ↦ v³` is an increasing homeomorphism of `ℝ`, fixing `0`. -/
noncomputable def cubeIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) (Odd.strictMono_pow (by decide)) <| by
    refine Continuous.surjective (by fun_prop) (tendsto_pow_atTop (by norm_num)) ?_
    have : Tendsto (fun x : ℝ => -((-x) ^ 3)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop)
    refine this.congr fun x => ?_
    ring

@[simp] lemma cubeIso_apply (x : ℝ) : cubeIso x = x ^ 3 := rfl

/-- `v ↦ c₂ + (v - c₁)³` is an increasing homeomorphism of `ℝ` carrying `c₁` to `c₂`. -/
noncomputable def shiftCubeIso (c₁ c₂ : ℝ) : ℝ ≃o ℝ :=
  (OrderIso.subRight c₁).trans (cubeIso.trans (OrderIso.addLeft c₂))

@[simp] lemma shiftCubeIso_apply (c₁ c₂ x : ℝ) : shiftCubeIso c₁ c₂ x = c₂ + (x - c₁) ^ 3 := by
  simp [shiftCubeIso]

/-- The game used below: agent A fully indifferent (all payoffs `0`), agent B a pure
coordination game, `(R, S, T, P) = (1, 0, 0, 1)`, so `Δ₀ᴮ = -1`, `Δ₁ᴮ = 1`. It lies in `ℰ`. -/
def step0Game : Game := ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩⟩

lemma step0Game_not_InD : ¬ step0Game.InD := by
  simp [Game.InD, Payoffs.CondP, step0Game, Payoffs.Δ₀, Payoffs.Δ₁]

lemma sigmoid_eq_exp_mul (v : ℝ) : Real.sigmoid v = Real.exp v * Real.sigmoid (-v) := by
  rw [Real.sigmoid_def, Real.sigmoid_def, neg_neg]
  have h1 : (0 : ℝ) < 1 + Real.exp (-v) := by positivity
  have h2 : (0 : ℝ) < 1 + Real.exp v := by positivity
  field_simp
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]

/-- `v̇_Log = ln y₁ - ln y₂ = v` for `Δ₀ = -1`, `Δ₁ = 1`. -/
lemma vLog_neg_one_one (v : ℝ) : vLog (-1) 1 v = v := by
  have h1 := Real.sigmoid_pos v
  have h2 := Real.sigmoid_pos (-v)
  have h3 : Real.log (Real.sigmoid v) = v + Real.log (Real.sigmoid (-v)) := by
    rw [sigmoid_eq_exp_mul v, Real.log_mul (Real.exp_pos v).ne' h2.ne', Real.log_exp]
  simp only [vLog, ← Real.sigmoid_neg, h3]
  ring

lemma vLin_neg_one_one (v : ℝ) : vLin (-1) 1 v = 2 * Real.sigmoid v - 1 := by
  simp only [vLin]; ring

lemma step0Game_fieldLog : step0Game.fieldLog = decoupled (fun _ => 0) (fun v => v) := by
  have hA : vLog step0Game.A.Δ₀ step0Game.A.Δ₁ = fun _ => 0 := by
    funext w; simp [vLog, step0Game, Payoffs.Δ₀, Payoffs.Δ₁]
  have hB : vLog step0Game.B.Δ₀ step0Game.B.Δ₁ = fun v => v := by
    funext v
    have e0 : step0Game.B.Δ₀ = -1 := by norm_num [step0Game, Payoffs.Δ₀]
    have e1 : step0Game.B.Δ₁ = 1 := by norm_num [step0Game, Payoffs.Δ₁]
    rw [e0, e1, vLog_neg_one_one]
  simp only [Game.fieldLog, hA, hB]

lemma step0Game_fieldLin :
    step0Game.fieldLin = decoupled (fun _ => 0) (fun v => 2 * Real.sigmoid v - 1) := by
  have hA : vLin step0Game.A.Δ₀ step0Game.A.Δ₁ = fun _ => 0 := by
    funext w; simp [vLin, step0Game, Payoffs.Δ₀, Payoffs.Δ₁]
  have hB : vLin step0Game.B.Δ₀ step0Game.B.Δ₁ = fun v => 2 * Real.sigmoid v - 1 := by
    funext v
    have e0 : step0Game.B.Δ₀ = -1 := by norm_num [step0Game, Payoffs.Δ₀]
    have e1 : step0Game.B.Δ₁ = 1 := by norm_num [step0Game, Payoffs.Δ₁]
    rw [e0, e1, vLin_neg_one_one]
  simp only [Game.fieldLin, hA, hB]

/-- Agent B's two velocities in `step0Game` have the same rest line `v = 0`, which `v ↦ v³`
carries to itself. -/
lemma step0Game_rest_lines (v : ℝ) :
    (vLog (-1) 1 v = 0 ↔ v = 0) ∧ (vLin (-1) 1 v = 0 ↔ v = 0) := by
  refine ⟨by rw [vLog_neg_one_one], ?_⟩
  rw [vLin_neg_one_one, sub_eq_zero]
  constructor
  · intro h
    have : Real.sigmoid v = Real.sigmoid 0 := by rw [Real.sigmoid_zero]; linarith
    exact Real.sigmoid_injective this
  · rintro rfl
    rw [Real.sigmoid_zero]; norm_num

lemma two_sigmoid_sub_one_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 2 * Real.sigmoid x - 1 := by
  have := Real.sigmoid_le_iff.2 hx
  rw [Real.sigmoid_zero] at this
  linarith

lemma two_sigmoid_sub_one_le {x : ℝ} (hx : 0 ≤ x) : 2 * Real.sigmoid x - 1 ≤ x := by
  have he := Real.exp_pos (-x)
  have h1 := Real.add_one_le_exp (-x)
  rw [Real.sigmoid_def, ← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx he.le]

/-- **Step 0 with `α(v) = v³` fails.** For the game `step0Game` (agent A fully indifferent,
agent B with `Δ₀ᴮ = -1`, `Δ₁ᴮ = 1`; it lies in `ℰ`), the map `α(v) = v³` is an increasing
homeomorphism of `ℝ` carrying agent B's log-linear rest line `v = 0` to its linear rest line
`v = 0` (`cubeIso`, `step0Game_rest_lines`), yet no vertex-preserving topological equivalence
from the log-linear flow to the linear flow has a homeomorphism of the skew-product form
`h(v, w) = (α(v), β(v, w))` with this `α`. This is the closing parenthetical of Step 0: such a
map is not enough. What is shown: for skew products, the speed ratio `b₁(v) / b₂(α(v))` (here
`v / (2σ(v³) - 1) ~ 2 / v²`) must not tend to infinity along a sequence approaching the rest
line (`not_exists_skew_of_ratio`, `not_exists_skew_of_seq`); for product-form `h(v, w) = (α(v), w)`
it must extend to a continuous positive function across the rest line
(`exists_prod_equiv_indiffA_iff`), in particular stay away from `0`. The game itself is
equivalent (`step0Game_topEquiv`, with `α = id`).

In this example `Δ₀ᴮ = -Δ₁ᴮ`, so the two rest lines coincide (the case "unless the opponent has
`Δ₀ = -Δ₁`" of Step 0). An example with distinct rest lines (agent B the Stag Hunt agent,
`Δ₀ᴮ = -2 ≠ -3 = -Δ₁ᴮ`) is `Sufficiency.step0_distinct_restLines_not_skew`. -/
theorem step0_cube_not_skew {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow step0Game.fieldLog φLog) (hLin : IsPhaseFlow step0Game.fieldLin φLin) :
    ¬ ∃ E : VertexPreservingEquiv cemb corners φLog φLin, ∀ z, (E.h z).1 = cubeIso z.1 := by
  rw [step0Game_fieldLog] at hLog
  rw [step0Game_fieldLin] at hLin
  refine not_exists_skew_of_ratio hLog hLin _ ?_
  have hk : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  refine squeeze_zero' ?_ ?_ hk
  · filter_upwards with k
    simp only [cubeIso_apply]
    exact mul_nonneg k.cast_nonneg (two_sigmoid_sub_one_nonneg (by positivity))
  · filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    simp only [cubeIso_apply]
    calc (k : ℝ) * (2 * Real.sigmoid ((1 / k) ^ 3) - 1) ≤ k * (1 / k) ^ 3 :=
          mul_le_mul_of_nonneg_left (two_sigmoid_sub_one_le (by positivity)) k.cast_nonneg
      _ = (1 / k) * (1 / k) := by field_simp
      _ ≤ 1 / k := by
          refine mul_le_of_le_one_left (by positivity) ?_
          rw [div_le_one hk0]; exact hk1'

/-- A fortiori there is no product-form equivalence `h(v, w) = (v³, w)` for `step0Game`; by
`exists_prod_equiv_indiffA_iff` this is the statement that `v / (2σ(v³) - 1)` has no continuous
positive extension across `v = 0`. -/
theorem step0_cube_not_prod {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow step0Game.fieldLog φLog) (hLin : IsPhaseFlow step0Game.fieldLin φLin) :
    ¬ ∃ E : VertexPreservingEquiv cemb corners φLog φLin, ∀ z, E.h z = (cubeIso z.1, z.2) := by
  rintro ⟨E, hE⟩
  exact step0_cube_not_skew hLog hLin ⟨E, fun z => by rw [hE]⟩

/-! ### The game `step0Game` is nevertheless equivalent (with `α = id`) -/

/-- The speed ratio `v / (2σ(v) - 1)` of agent B's log-linear and linear velocities in
`step0Game` at matched points for `α = id`, extended by its limit `2` at the rest line. -/
noncomputable def step0Ratio (v : ℝ) : ℝ := if v = 0 then 2 else v / (2 * Real.sigmoid v - 1)

lemma two_sigmoid_sub_one_pos_iff {v : ℝ} : 0 < 2 * Real.sigmoid v - 1 ↔ 0 < v := by
  have := Real.sigmoid_lt_iff (a := 0) (b := v)
  rw [Real.sigmoid_zero] at this
  constructor
  · intro h; exact this.1 (by linarith)
  · intro h; linarith [this.2 h]

lemma two_sigmoid_sub_one_neg_iff {v : ℝ} : 2 * Real.sigmoid v - 1 < 0 ↔ v < 0 := by
  have := Real.sigmoid_lt_iff (a := v) (b := 0)
  rw [Real.sigmoid_zero] at this
  constructor
  · intro h; exact this.1 (by linarith)
  · intro h; linarith [this.2 h]

lemma step0Ratio_pos (v : ℝ) : 0 < step0Ratio v := by
  unfold step0Ratio
  split_ifs with hv
  · norm_num
  · rcases lt_or_gt_of_ne hv with h | h
    · exact div_pos_of_neg_of_neg h (two_sigmoid_sub_one_neg_iff.2 h)
    · exact div_pos h (two_sigmoid_sub_one_pos_iff.2 h)

lemma step0Ratio_mul (v : ℝ) : v = step0Ratio v * (2 * Real.sigmoid v - 1) := by
  unfold step0Ratio
  split_ifs with hv
  · subst hv; rw [Real.sigmoid_zero]; norm_num
  · have : 2 * Real.sigmoid v - 1 ≠ 0 := by
      rcases lt_or_gt_of_ne hv with h | h
      · exact (two_sigmoid_sub_one_neg_iff.2 h).ne
      · exact (two_sigmoid_sub_one_pos_iff.2 h).ne'
    field_simp

lemma continuous_step0Ratio : Continuous step0Ratio := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases hv : v = 0
  · subst hv
    have hd : HasDerivAt (fun v => 2 * Real.sigmoid v - 1) (1 / 2) 0 := by
      have := ((Real.hasDerivAt_sigmoid 0).const_mul 2).sub_const 1
      convert this using 1
      rw [Real.sigmoid_zero]; norm_num
    have hinv := (hasDerivAt_iff_tendsto_slope.1 hd).inv₀ (by norm_num)
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt,
      show step0Ratio 0 = (1 / 2)⁻¹ by norm_num [step0Ratio]]
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    rw [slope_def_field, Real.sigmoid_zero]
    simp [step0Ratio, hu']
  · have hne : 2 * Real.sigmoid v - 1 ≠ 0 := by
      rcases lt_or_gt_of_ne hv with h | h
      · exact (two_sigmoid_sub_one_neg_iff.2 h).ne
      · exact (two_sigmoid_sub_one_pos_iff.2 h).ne'
    have heq : (fun u => u / (2 * Real.sigmoid u - 1)) =ᶠ[𝓝 v] step0Ratio := by
      filter_upwards [isOpen_ne.mem_nhds hv] with u hu
      simp [step0Ratio, hu]
    refine ContinuousAt.congr ?_ heq
    exact continuousAt_id.div (by fun_prop) hne

/-- The phase flows of `step0Game` exist (and are explicit), so `step0_cube_not_skew` is not
vacuous. -/
lemma step0Game_isPhaseFlow :
    IsPhaseFlow step0Game.fieldLog (fun z t => (z.1, z.2 + z.1 * t)) ∧
      IsPhaseFlow step0Game.fieldLin
        (fun z t => (z.1, z.2 + (2 * Real.sigmoid z.1 - 1) * t)) := by
  rw [step0Game_fieldLog, step0Game_fieldLin]
  exact ⟨isPhaseFlow_indiffA_iff.2 fun _ _ => rfl, isPhaseFlow_indiffA_iff.2 fun _ _ => rfl⟩

/-- The two flows of `step0Game` are equivalent in the sense of Definition 3.1, with the
product homeomorphism `h = id` and `τ((v, w), t) = r(v) t`, `r = step0Ratio`. So the failure of
`α(v) = v³` in `step0_cube_not_skew` is a failure of that choice of `α`, not of the
equivalence. -/
theorem step0Game_topEquiv {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow step0Game.fieldLog φLog) (hLin : IsPhaseFlow step0Game.fieldLin φLin) :
    TopologicallyEquivalent cemb corners φLog φLin := by
  rw [step0Game_fieldLog] at hLog
  rw [step0Game_fieldLin] at hLin
  exact topEquiv_indiffA hLog hLin (OrderIso.refl ℝ) step0Ratio continuous_step0Ratio
    step0Ratio_pos fun v => step0Ratio_mul v

end OrbitEquivalence

end DominanceInversion

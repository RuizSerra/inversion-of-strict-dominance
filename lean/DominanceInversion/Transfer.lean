import DominanceInversion.Reduction
import DominanceInversion.Equivalence

/-!
# The two models of Definition 3.1 agree (Sections 3.1 and 3.2)

Definition 3.1 and Theorem 3.1 are printed on the joint strategy space `𝓜 = 𝓢°₂ × 𝓢°₂` with
closure `𝓜̄ = 𝓢₂ × 𝓢₂` and the pure-strategy vertices (`JointInterior`, `JointClosure`,
`jointIncl`, `pureProfiles`, `IsSimplexFlow` in `Defs.lean`); the paper argues in the log-odds
coordinates `(v, w) ∈ ℝ²`, compactified to `[-∞, ∞]²` (`cemb`, `corners`, `IsPhaseFlow` of
`Game.fieldLog`, `Game.fieldLin`). This file proves that the two models are the same, by the
homeomorphism of Proposition 3.1 applied to each agent.

* `logOddsHomeo : 𝓜 ≃ₜ ℝ²`, `logOddsHomeoBar : 𝓜̄ ≃ₜ [-∞, ∞]²`;
  `logOddsHomeoBar_jointIncl`: the second extends the first;
  `logOddsHomeoBar_image_pureProfiles`: it carries the pure-strategy vertices onto the four
  corners `(±∞, ±∞)`; `Transfer.logOddsHomeoBar_image_face_*`: the faces `{x₁ = 1}`, `{x₁ = 0}`,
  `{y₁ = 1}`, `{y₁ = 0}` of `𝓜̄` go to `{v = +∞}`, `{v = -∞}`, `{w = +∞}`, `{w = -∞}`.
* `Transfer.isEmbedding_jointIncl`, `Transfer.denseRange_jointIncl`: `𝓜 ⊆ 𝓜̄` is a dense
  embedding; `Transfer.val_image_pureProfiles`: the pure profiles are the four points with
  `x, y ∈ {(1, 0), (0, 1)}`.
* `toPlane`, `ofPlane`: conjugation of flows by `logOddsHomeo`, mutually inverse.
* `isSimplexFlow_log_iff`, `isSimplexFlow_lin_iff`: a map `φ : 𝓜 × ℝ → 𝓜` is the phase flow of
  the coupled replicator dynamics eq. (3) (log-linear, resp. linear fitness) iff its conjugate is
  the phase flow of `𝒳_Log`, resp. `𝒳_Lin`, in `ℝ²`.
* `topEquiv_simplex_iff`, `topEquiv_plane_iff`: Definition 3.1 in one model is Definition 3.1
  in the other.
* `Transfer.existsUnique_simplexFlow_log_iff` and companions: existence and uniqueness of phase
  flows transfer between the two models (planar existence and uniqueness are proved in
  `Flow.lean`).
-/

open Set Filter Topology

namespace DominanceInversion

open LogOdds Reduction

/-! ### The homeomorphisms `𝓜 ≃ ℝ²` and `𝓜̄ ≃ [-∞, ∞]²` -/

/-- Proposition 3.1 for each agent: `𝓜 = 𝓢°₂ × 𝓢°₂ ≃ₜ ℝ²`, `(x, y) ↦ (ℓ(x), ℓ(y))`. -/
noncomputable def logOddsHomeo : JointInterior (Fin 2) (Fin 2) ≃ₜ ℝ × ℝ :=
  (Homeomorph.Set.prod (openSimplex (Fin 2)) (openSimplex (Fin 2))).trans
    (ellHomeo.prodCongr ellHomeo)

/-- Proposition 3.1 for each agent: `𝓜̄ = 𝓢₂ × 𝓢₂ ≃ₜ [-∞, ∞]²`, `(x, y) ↦ (ℓ̄(x), ℓ̄(y))`. -/
noncomputable def logOddsHomeoBar : JointClosure (Fin 2) (Fin 2) ≃ₜ EReal × EReal :=
  (Homeomorph.Set.prod (closedSimplex (Fin 2)) (closedSimplex (Fin 2))).trans
    (ellBarHomeo.prodCongr ellBarHomeo)

namespace Transfer

lemma logOddsHomeo_apply (z : JointInterior (Fin 2) (Fin 2)) :
    logOddsHomeo z = (lodds z.1.1, lodds z.1.2) := rfl

lemma logOddsHomeo_symm_apply (p : ℝ × ℝ) :
    ((logOddsHomeo.symm p : JointInterior (Fin 2) (Fin 2)) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) =
      (sig p.1, sig p.2) := rfl

lemma logOddsHomeoBar_apply (p : JointClosure (Fin 2) (Fin 2)) :
    logOddsHomeoBar p = (ellBar ⟨p.1.1, p.2.1⟩, ellBar ⟨p.1.2, p.2.2⟩) := by
  show (ellBarHomeo ⟨p.1.1, p.2.1⟩, ellBarHomeo ⟨p.1.2, p.2.2⟩) = _
  rw [ellBarHomeo_apply, ellBarHomeo_apply]

lemma logOddsHomeoBar_fst (p : JointClosure (Fin 2) (Fin 2)) :
    (logOddsHomeoBar p).1 = ellBar ⟨p.1.1, p.2.1⟩ := by
  rw [logOddsHomeoBar_apply]

lemma logOddsHomeoBar_snd (p : JointClosure (Fin 2) (Fin 2)) :
    (logOddsHomeoBar p).2 = ellBar ⟨p.1.2, p.2.2⟩ := by
  rw [logOddsHomeoBar_apply]

end Transfer

open Transfer

/-- `logOddsHomeoBar` extends `logOddsHomeo`: `ℓ̄ × ℓ̄` restricted to `𝓜` is `ℓ × ℓ`. -/
theorem logOddsHomeoBar_jointIncl (z : JointInterior (Fin 2) (Fin 2)) :
    logOddsHomeoBar (jointIncl z) = cemb (logOddsHomeo z) := by
  rw [logOddsHomeoBar_apply]
  exact Prod.ext (ellBar_incl ⟨z.1.1, z.2.1⟩) (ellBar_incl ⟨z.1.2, z.2.2⟩)

namespace Transfer

/-! ### Faces and vertices of `𝓜̄` -/

lemma image_eq_of_forall_iff {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) {S : Set α} {T : Set β} (h : ∀ p, e p ∈ T ↔ p ∈ S) : e '' S = T := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (h p).2 hp
  · intro hq
    refine ⟨e.symm q, (h _).1 ?_, e.apply_symm_apply q⟩
    rwa [e.apply_symm_apply]

/-- The face `{x₁ = 1}` of `𝓜̄` is `{v = +∞}`. -/
theorem logOddsHomeoBar_fst_eq_top_iff (p : JointClosure (Fin 2) (Fin 2)) :
    (logOddsHomeoBar p).1 = ⊤ ↔ p.1.1 0 = 1 := by
  rw [logOddsHomeoBar_fst, ellBar_eq_top_iff]

/-- The face `{x₁ = 0}` of `𝓜̄` is `{v = -∞}`. -/
theorem logOddsHomeoBar_fst_eq_bot_iff (p : JointClosure (Fin 2) (Fin 2)) :
    (logOddsHomeoBar p).1 = ⊥ ↔ p.1.1 0 = 0 := by
  rw [logOddsHomeoBar_fst, ellBar_eq_bot_iff]

/-- The face `{y₁ = 1}` of `𝓜̄` is `{w = +∞}`. -/
theorem logOddsHomeoBar_snd_eq_top_iff (p : JointClosure (Fin 2) (Fin 2)) :
    (logOddsHomeoBar p).2 = ⊤ ↔ p.1.2 0 = 1 := by
  rw [logOddsHomeoBar_snd, ellBar_eq_top_iff]

/-- The face `{y₁ = 0}` of `𝓜̄` is `{w = -∞}`. -/
theorem logOddsHomeoBar_snd_eq_bot_iff (p : JointClosure (Fin 2) (Fin 2)) :
    (logOddsHomeoBar p).2 = ⊥ ↔ p.1.2 0 = 0 := by
  rw [logOddsHomeoBar_snd, ellBar_eq_bot_iff]

/-- `logOddsHomeoBar` maps the face `{x₁ = 1}` of `𝓜̄` onto `{v = +∞}`. -/
theorem logOddsHomeoBar_image_face_fst_top :
    logOddsHomeoBar '' {p | p.1.1 0 = 1} = {q | q.1 = ⊤} :=
  image_eq_of_forall_iff _ logOddsHomeoBar_fst_eq_top_iff

/-- `logOddsHomeoBar` maps the face `{x₁ = 0}` of `𝓜̄` onto `{v = -∞}`. -/
theorem logOddsHomeoBar_image_face_fst_bot :
    logOddsHomeoBar '' {p | p.1.1 0 = 0} = {q | q.1 = ⊥} :=
  image_eq_of_forall_iff _ logOddsHomeoBar_fst_eq_bot_iff

/-- `logOddsHomeoBar` maps the face `{y₁ = 1}` of `𝓜̄` onto `{w = +∞}`. -/
theorem logOddsHomeoBar_image_face_snd_top :
    logOddsHomeoBar '' {p | p.1.2 0 = 1} = {q | q.2 = ⊤} :=
  image_eq_of_forall_iff _ logOddsHomeoBar_snd_eq_top_iff

/-- `logOddsHomeoBar` maps the face `{y₁ = 0}` of `𝓜̄` onto `{w = -∞}`. -/
theorem logOddsHomeoBar_image_face_snd_bot :
    logOddsHomeoBar '' {p | p.1.2 0 = 0} = {q | q.2 = ⊥} :=
  image_eq_of_forall_iff _ logOddsHomeoBar_snd_eq_bot_iff

lemma single_zero_eq : (Pi.single 0 1 : Fin 2 → ℝ) = ![1, 0] := by
  funext i; fin_cases i <;> simp

lemma single_one_eq : (Pi.single 1 1 : Fin 2 → ℝ) = ![0, 1] := by
  funext i; fin_cases i <;> simp

/-- A point of `𝓜̄` is a pure profile iff `x₁ ∈ {0, 1}` and `y₁ ∈ {0, 1}`. -/
theorem mem_pureProfiles_iff (p : JointClosure (Fin 2) (Fin 2)) :
    p ∈ pureProfiles ↔ (p.1.1 0 = 1 ∨ p.1.1 0 = 0) ∧ (p.1.2 0 = 1 ∨ p.1.2 0 = 0) := by
  have e1 := eq_single_zero_iff ⟨p.1.1, p.2.1⟩
  have e2 := eq_single_one_iff ⟨p.1.1, p.2.1⟩
  have e3 := eq_single_zero_iff ⟨p.1.2, p.2.2⟩
  have e4 := eq_single_one_iff ⟨p.1.2, p.2.2⟩
  simp only at e1 e2 e3 e4
  simp only [pureProfiles, mem_ofPred_eq, Fin.exists_fin_two]
  rw [← e1, ← e2, ← e3, ← e4]
  tauto

/-- The pure profiles of `𝓜̄` are the four points with `x, y ∈ {(1, 0), (0, 1)}`: the
"pure-strategy vertices" of Section 3.2. -/
theorem val_image_pureProfiles :
    Subtype.val '' (pureProfiles : Set (JointClosure (Fin 2) (Fin 2))) =
      {(![1, 0], ![1, 0]), (![1, 0], ![0, 1]), (![0, 1], ![1, 0]), (![0, 1], ![0, 1])} := by
  ext q
  simp only [pureProfiles, mem_image, mem_ofPred_eq, Fin.exists_fin_two, single_zero_eq,
    single_one_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      simp [Prod.ext_iff, h1, h2]
  · have hv : ![(1 : ℝ), 0] ∈ closedSimplex (Fin 2) := mem_closedSimplex_iff.2 (by simp)
    have hw : ![(0 : ℝ), 1] ∈ closedSimplex (Fin 2) := mem_closedSimplex_iff.2 (by simp)
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨_, hv, hv⟩, by simp, rfl⟩
    · exact ⟨⟨_, hv, hw⟩, by simp, rfl⟩
    · exact ⟨⟨_, hw, hv⟩, by simp, rfl⟩
    · exact ⟨⟨_, hw, hw⟩, by simp, rfl⟩

end Transfer

/-- `logOddsHomeoBar` carries the pure-strategy vertices of `𝓜̄` onto the four corners
`(±∞, ±∞)` of `[-∞, ∞]²`. -/
theorem logOddsHomeoBar_image_pureProfiles : logOddsHomeoBar '' pureProfiles = corners := by
  refine image_eq_of_forall_iff _ fun p => ?_
  rw [mem_pureProfiles_iff]
  simp only [corners, mem_ofPred_eq, logOddsHomeoBar_fst_eq_top_iff,
    logOddsHomeoBar_fst_eq_bot_iff, logOddsHomeoBar_snd_eq_top_iff,
    logOddsHomeoBar_snd_eq_bot_iff]

namespace Transfer

/-! ### `𝓜 ⊆ 𝓜̄` is a dense embedding -/

lemma continuous_jointIncl {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (jointIncl : JointInterior ι κ → JointClosure ι κ) :=
  continuous_subtype_val.subtype_mk _

/-- The inclusion `𝓜 ⊆ 𝓜̄` is a topological embedding (for any numbers of actions). -/
theorem isEmbedding_jointIncl {ι κ : Type*} [Fintype ι] [Fintype κ] :
    IsEmbedding (jointIncl : JointInterior ι κ → JointClosure ι κ) := by
  refine ⟨IsInducing.of_comp continuous_jointIncl continuous_subtype_val ?_, ?_⟩
  · exact IsEmbedding.subtypeVal.isInducing
  · intro z z' h
    have h' : (jointIncl z).1 = (jointIncl z').1 := congrArg Subtype.val h
    exact Subtype.ext h'

lemma isEmbedding_cemb : IsEmbedding cemb :=
  EReal.isEmbedding_coe.prodMap EReal.isEmbedding_coe

lemma denseRange_cemb : DenseRange cemb :=
  denseRange_coe_ereal.prodMap denseRange_coe_ereal

lemma jointIncl_eq : (jointIncl : JointInterior (Fin 2) (Fin 2) → JointClosure (Fin 2) (Fin 2)) =
    logOddsHomeoBar.symm ∘ cemb ∘ logOddsHomeo := by
  funext z
  simp only [Function.comp_apply]
  rw [← logOddsHomeoBar_jointIncl, Homeomorph.symm_apply_apply]

/-- `𝓜` is dense in `𝓜̄` (two actions each). -/
theorem denseRange_jointIncl :
    DenseRange (jointIncl : JointInterior (Fin 2) (Fin 2) → JointClosure (Fin 2) (Fin 2)) := by
  have h : DenseRange (cemb ∘ logOddsHomeo) := by
    rw [DenseRange, logOddsHomeo.surjective.range_comp]
    exact denseRange_cemb
  rw [jointIncl_eq]
  exact logOddsHomeoBar.symm.surjective.denseRange.comp h logOddsHomeoBar.symm.continuous

end Transfer

/-! ### Flows on `𝓜` and on `ℝ²` -/

/-- The conjugate of a flow on `𝓜` to `ℝ²` (log-odds). -/
noncomputable def toPlane (φ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)) :
    ℝ × ℝ → ℝ → ℝ × ℝ := fun z t => logOddsHomeo (φ (logOddsHomeo.symm z) t)

/-- The conjugate of a flow on `ℝ²` (log-odds) to `𝓜`. -/
noncomputable def ofPlane (ψ : ℝ × ℝ → ℝ → ℝ × ℝ) :
    JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2) :=
  fun z t => logOddsHomeo.symm (ψ (logOddsHomeo z) t)

theorem toPlane_ofPlane (ψ : ℝ × ℝ → ℝ → ℝ × ℝ) : toPlane (ofPlane ψ) = ψ := by
  funext z t
  simp [toPlane, ofPlane]

theorem ofPlane_toPlane (φ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)) :
    ofPlane (toPlane φ) = φ := by
  funext z t
  simp [toPlane, ofPlane]

/-- `logOddsHomeo` conjugates `φ` to `toPlane φ`. -/
theorem toPlane_conj (φ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2))
    (z : JointInterior (Fin 2) (Fin 2)) (t : ℝ) :
    toPlane φ (logOddsHomeo z) t = logOddsHomeo (φ z t) := by
  simp [toPlane]

namespace Transfer

/-- `toPlane` as a bijection between maps `𝓜 × ℝ → 𝓜` and maps `ℝ² × ℝ → ℝ²`. -/
noncomputable def planeEquiv :
    (JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)) ≃
      (ℝ × ℝ → ℝ → ℝ × ℝ) where
  toFun := toPlane
  invFun := ofPlane
  left_inv := ofPlane_toPlane
  right_inv := toPlane_ofPlane

/-- For fitnesses whose differences are functions `a(w)`, `b(v)` of the opponent's log-odds,
`φ` is the phase flow of eq. (3) on `𝓜` iff `toPlane φ` is the phase flow of the decoupled
field `(a(w), b(v))`. -/
theorem isSimplexFlow_iff {fA fB : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ} {a b : ℝ → ℝ}
    (hA : ∀ x y, x ∈ openSimplex (Fin 2) → y ∈ openSimplex (Fin 2) →
      fA x y 0 - fA x y 1 = a (lodds y))
    (hB : ∀ x y, x ∈ openSimplex (Fin 2) → y ∈ openSimplex (Fin 2) →
      fB x y 0 - fB x y 1 = b (lodds x))
    (φ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)) :
    IsSimplexFlow fA fB φ ↔ IsPhaseFlow (decoupled a b) (toPlane φ) := by
  constructor
  · intro h z
    obtain ⟨h0, hsol⟩ := h (logOddsHomeo.symm z)
    refine ⟨by simp [toPlane, h0], fun t => ?_⟩
    exact (isCoupledSolution_univ_iff_field hA hB
      (fun t => ⟨(φ (logOddsHomeo.symm z) t).1.1, (φ (logOddsHomeo.symm z) t).2.1⟩)
      (fun t => ⟨(φ (logOddsHomeo.symm z) t).1.2, (φ (logOddsHomeo.symm z) t).2.2⟩)).1 hsol t
  · intro h z
    obtain ⟨h0, hder⟩ := h (logOddsHomeo z)
    refine ⟨?_, ?_⟩
    · apply logOddsHomeo.injective
      rw [← h0, toPlane, Homeomorph.symm_apply_apply]
    · refine (isCoupledSolution_univ_iff_field hA hB
        (fun t => ⟨(φ z t).1.1, (φ z t).2.1⟩) (fun t => ⟨(φ z t).1.2, (φ z t).2.2⟩)).2 ?_
      intro t
      have := hder t
      rw [show toPlane φ (logOddsHomeo z) = fun t => logOddsHomeo (φ z t) from
        funext fun t => toPlane_conj φ z t] at this
      exact this

end Transfer

/-- Section 3.2: "Consider the continuous phase flows `φ_Lin : 𝓜 × ℝ → 𝓜` and
`φ_Log : 𝓜 × ℝ → 𝓜`, generated by the linear vector field `𝒳_Lin` and the log-linear vector
field `𝒳_Log`"; "In any such game the vector field in log-odds coordinates is orthogonally
decoupled". Log-linear model: `φ` is the phase flow on `𝓜` of the coupled replicator dynamics
eq. (3) with log-linear fitness eq. (5) iff its conjugate `toPlane φ` is the phase flow of the
decoupled field `𝒳_Log = Game.fieldLog` in log-odds coordinates. -/
theorem isSimplexFlow_log_iff (G : Game)
    (φ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)) :
    IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x) φ ↔
      IsPhaseFlow G.fieldLog (toPlane φ) :=
  Transfer.isSimplexFlow_iff (fun _ _ _ hy => logFit_sub_eq_vLog G.A hy)
    (fun _ _ hx _ => logFit_sub_eq_vLog G.B hx) φ

/-- Section 3.2: "Consider the continuous phase flows `φ_Lin : 𝓜 × ℝ → 𝓜` and
`φ_Log : 𝓜 × ℝ → 𝓜`, generated by the linear vector field `𝒳_Lin` and the log-linear vector
field `𝒳_Log`". Linear model: `φ` is the phase flow on `𝓜` of the coupled replicator dynamics
eq. (3) with linear fitness eq. (4) iff its conjugate `toPlane φ` is the phase flow of the
decoupled field `𝒳_Lin = Game.fieldLin` in log-odds coordinates. -/
theorem isSimplexFlow_lin_iff (G : Game)
    (φ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)) :
    IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x) φ ↔
      IsPhaseFlow G.fieldLin (toPlane φ) :=
  Transfer.isSimplexFlow_iff (fun _ _ _ hy => linFit_sub_eq_vLin G.A hy)
    (fun _ _ hx _ => linFit_sub_eq_vLin G.B hx) φ

/-- Definition 3.1 in the two models. Definition 3.1 is stated on `𝓜`, with "a continuous
extension `h̄ : 𝓜̄ → 𝓜̄` satisfying `h̄(z) = z` for every pure-strategy vertex `z` of `𝓜̄`"; and
"The behaviour at the boundary enters only through the limits of Proposition 3.1" (Section 3.2).
Flows `φ, ψ` on `𝓜` are topologically equivalent in this sense (closure `𝓜̄`, pure-strategy
vertices) iff their conjugates `toPlane φ`, `toPlane ψ` are, for the closure `[-∞, ∞]²` of `ℝ²`
and its four corners `(±∞, ±∞)`. -/
theorem topEquiv_simplex_iff
    (φ ψ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)) :
    TopologicallyEquivalent jointIncl pureProfiles φ ψ ↔
      TopologicallyEquivalent cemb corners (toPlane φ) (toPlane ψ) :=
  topologicallyEquivalent_transfer_iff logOddsHomeo logOddsHomeoBar logOddsHomeoBar_jointIncl
    logOddsHomeoBar_image_pureProfiles (toPlane_conj φ) (toPlane_conj ψ)

/-- Definition 3.1 in the two models, starting from flows on `ℝ²`. -/
theorem topEquiv_plane_iff (φ ψ : ℝ × ℝ → ℝ → ℝ × ℝ) :
    TopologicallyEquivalent cemb corners φ ψ ↔
      TopologicallyEquivalent jointIncl pureProfiles (ofPlane φ) (ofPlane ψ) := by
  rw [topEquiv_simplex_iff, toPlane_ofPlane, toPlane_ofPlane]

namespace Transfer

/-! ### Existence and uniqueness of the flows transfer between the models -/

/-- Log-linear model: there is exactly one phase flow of eq. (3) on `𝓜` iff there is exactly
one phase flow of `𝒳_Log` on `ℝ²`. -/
theorem existsUnique_simplexFlow_log_iff (G : Game) :
    (∃! φ, IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x) φ)
      ↔ ∃! ψ, IsPhaseFlow G.fieldLog ψ :=
  planeEquiv.existsUnique_congr (isSimplexFlow_log_iff G)

/-- Linear model: there is exactly one phase flow of eq. (3) on `𝓜` iff there is exactly one
phase flow of `𝒳_Lin` on `ℝ²`. -/
theorem existsUnique_simplexFlow_lin_iff (G : Game) :
    (∃! φ, IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x) φ)
      ↔ ∃! ψ, IsPhaseFlow G.fieldLin ψ :=
  planeEquiv.existsUnique_congr (isSimplexFlow_lin_iff G)

/-- Log-linear model: existence and uniqueness of the phase flow on `ℝ²` give existence and
uniqueness of the phase flow `φ_Log : 𝓜 × ℝ → 𝓜`. -/
theorem existsUnique_simplexFlow_log (G : Game) (h : ∃! ψ, IsPhaseFlow G.fieldLog ψ) :
    ∃! φ, IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x) φ :=
  (existsUnique_simplexFlow_log_iff G).2 h

/-- Linear model: existence and uniqueness of the phase flow on `ℝ²` give existence and
uniqueness of the phase flow `φ_Lin : 𝓜 × ℝ → 𝓜`. -/
theorem existsUnique_simplexFlow_lin (G : Game) (h : ∃! ψ, IsPhaseFlow G.fieldLin ψ) :
    ∃! φ, IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x) φ :=
  (existsUnique_simplexFlow_lin_iff G).2 h

/-- Log-linear model: a planar phase flow gives a phase flow on `𝓜`, namely `ofPlane ψ`. -/
theorem isSimplexFlow_log_ofPlane (G : Game) {ψ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow G.fieldLog ψ) :
    IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x)
      (ofPlane ψ) := by
  rw [isSimplexFlow_log_iff, toPlane_ofPlane]
  exact h

/-- Linear model: a planar phase flow gives a phase flow on `𝓜`, namely `ofPlane ψ`. -/
theorem isSimplexFlow_lin_ofPlane (G : Game) {ψ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow G.fieldLin ψ) :
    IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x)
      (ofPlane ψ) := by
  rw [isSimplexFlow_lin_iff, toPlane_ofPlane]
  exact h

/-- Log-linear model: existence of a planar phase flow gives existence on `𝓜`. -/
theorem exists_simplexFlow_log (G : Game) (h : ∃ ψ, IsPhaseFlow G.fieldLog ψ) :
    ∃ φ, IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x) φ :=
  h.elim fun ψ hψ => ⟨ofPlane ψ, isSimplexFlow_log_ofPlane G hψ⟩

/-- Linear model: existence of a planar phase flow gives existence on `𝓜`. -/
theorem exists_simplexFlow_lin (G : Game) (h : ∃ ψ, IsPhaseFlow G.fieldLin ψ) :
    ∃ φ, IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x) φ :=
  h.elim fun ψ hψ => ⟨ofPlane ψ, isSimplexFlow_lin_ofPlane G hψ⟩

/-- Log-linear model: uniqueness of the phase flow on `ℝ²` gives uniqueness on `𝓜`. -/
theorem simplexFlow_log_unique (G : Game)
    (h : ∀ ψ₁ ψ₂, IsPhaseFlow G.fieldLog ψ₁ → IsPhaseFlow G.fieldLog ψ₂ → ψ₁ = ψ₂)
    {φ₁ φ₂ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)}
    (h₁ : IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x) φ₁)
    (h₂ : IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x) φ₂) :
    φ₁ = φ₂ := by
  have := h _ _ ((isSimplexFlow_log_iff G φ₁).1 h₁) ((isSimplexFlow_log_iff G φ₂).1 h₂)
  rw [← ofPlane_toPlane φ₁, this, ofPlane_toPlane]

/-- Linear model: uniqueness of the phase flow on `ℝ²` gives uniqueness on `𝓜`. -/
theorem simplexFlow_lin_unique (G : Game)
    (h : ∀ ψ₁ ψ₂, IsPhaseFlow G.fieldLin ψ₁ → IsPhaseFlow G.fieldLin ψ₂ → ψ₁ = ψ₂)
    {φ₁ φ₂ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)}
    (h₁ : IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x) φ₁)
    (h₂ : IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x) φ₂) :
    φ₁ = φ₂ := by
  have := h _ _ ((isSimplexFlow_lin_iff G φ₁).1 h₁) ((isSimplexFlow_lin_iff G φ₂).1 h₂)
  rw [← ofPlane_toPlane φ₁, this, ofPlane_toPlane]

end Transfer

end DominanceInversion

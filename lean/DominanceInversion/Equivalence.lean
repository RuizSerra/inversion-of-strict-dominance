import DominanceInversion.Defs

/-!
# Definition 3.1: first properties

General facts about the vertex-preserving topological equivalence of Definition 3.1
(`VertexPreservingEquiv`, `TopologicallyEquivalent` in `Defs.lean`), for an arbitrary state space
`X` with compactification `emb : X → Xbar` and vertex set `V ⊆ Xbar`.

* `VertexPreservingEquiv.refl`, `TopologicallyEquivalent.refl`: every flow is equivalent to
  itself (`h = id`, `τ(z, t) = t`). So the definition can be satisfied.
* `VertexPreservingEquiv.transfer`, `TopologicallyEquivalent.transfer`,
  `topologicallyEquivalent_transfer_iff`: the definition is invariant under a change of
  coordinates, that is a homeomorphism `e : X ≃ₜ Y` with an extension `ebar : Xbar ≃ₜ Ybar` to
  the compactifications that carries vertices to vertices and conjugates the flows. This is used
  twice: for the passage between the joint strategy space `𝓜 ⊆ 𝓜̄` and the log-odds coordinates
  `ℝ² ⊆ [-∞, ∞]²` (Proposition 3.1), and for the relabelling of agents and strategies in
  Appendix A ("relabelling strategies or agents as necessary").
-/

open Set Filter Topology

namespace DominanceInversion

variable {X Y Xbar Ybar : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Xbar] [TopologicalSpace Ybar]

/-- Every flow is equivalent to itself in the sense of Definition 3.1: take `h = id`,
`τ(z, t) = t` and `h̄ = id`. -/
def VertexPreservingEquiv.refl (emb : X → Xbar) (V : Set Xbar) (φ : X → ℝ → X) :
    VertexPreservingEquiv emb V φ φ where
  h := Homeomorph.refl X
  τ := fun _ t => t
  orbit_eq := fun z => by simp
  τ_continuous := continuous_snd
  τ_strictMono := fun _ => strictMono_id
  τ_zero := fun _ => rfl
  conj := fun _ _ => rfl
  hbar := id
  hbar_continuous := continuous_id
  hbar_emb := fun _ => rfl
  hbar_vertex := fun _ _ => rfl

theorem TopologicallyEquivalent.refl (emb : X → Xbar) (V : Set Xbar) (φ : X → ℝ → X) :
    TopologicallyEquivalent emb V φ φ :=
  ⟨VertexPreservingEquiv.refl emb V φ⟩

/-- Change of coordinates in Definition 3.1. Let `e : X ≃ₜ Y` be a homeomorphism of the state
spaces and `ebar : Xbar ≃ₜ Ybar` a homeomorphism of the compactifications that extends it
(`ebar ∘ emb = emb' ∘ e`) and maps the vertices `V` onto the vertices `V'` (it is enough that
`ebar⁻¹` maps `V'` into `V`). If `e` conjugates `φ` to `φ'` and `ψ` to `ψ'`, an equivalence from
`φ` to `ψ` gives one from `φ'` to `ψ'`: `h' = e ∘ h ∘ e⁻¹`, `τ'(y, t) = τ(e⁻¹ y, t)`,
`h̄' = ebar ∘ h̄ ∘ ebar⁻¹`. -/
def VertexPreservingEquiv.transfer {emb : X → Xbar} {emb' : Y → Ybar} {V : Set Xbar}
    {V' : Set Ybar} {φ ψ : X → ℝ → X} {φ' ψ' : Y → ℝ → Y} (e : X ≃ₜ Y) (ebar : Xbar ≃ₜ Ybar)
    (hemb : ∀ z, ebar (emb z) = emb' (e z)) (hV : ∀ p ∈ V', ebar.symm p ∈ V)
    (hφ : ∀ z t, φ' (e z) t = e (φ z t)) (hψ : ∀ z t, ψ' (e z) t = e (ψ z t))
    (E : VertexPreservingEquiv emb V φ ψ) : VertexPreservingEquiv emb' V' φ' ψ' where
  h := (e.symm.trans E.h).trans e
  τ := fun y t => E.τ (e.symm y) t
  orbit_eq := fun y => by
    have h1 : Set.range (φ' y) = e '' Set.range (φ (e.symm y)) := by
      ext q
      simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, by rw [← hφ, e.apply_symm_apply]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, by rw [← hφ, e.apply_symm_apply]⟩
    have h2 : Set.range (ψ' (e (E.h (e.symm y)))) = e '' Set.range (ψ (E.h (e.symm y))) := by
      ext q
      simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, by rw [← hψ]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, by rw [← hψ]⟩
    have h3 : ((e.symm.trans E.h).trans e) '' (e '' Set.range (φ (e.symm y)))
        = e '' (E.h '' Set.range (φ (e.symm y))) := by
      ext q
      simp only [Set.mem_image, exists_exists_and_eq_and, Homeomorph.trans_apply,
        Homeomorph.symm_apply_apply]
    show ((e.symm.trans E.h).trans e) '' Set.range (φ' y)
      = Set.range (ψ' (((e.symm.trans E.h).trans e) y))
    rw [h1, h3, E.orbit_eq (e.symm y)]
    simp only [Homeomorph.trans_apply]
    exact h2.symm
  τ_continuous := by
    have : Continuous fun p : Y × ℝ => Function.uncurry E.τ (e.symm p.1, p.2) :=
      E.τ_continuous.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd)
    exact this
  τ_strictMono := fun y => E.τ_strictMono (e.symm y)
  τ_zero := fun y => E.τ_zero (e.symm y)
  conj := fun y t => by
    show e (E.h (e.symm (φ' y t))) = ψ' (e (E.h (e.symm y))) (E.τ (e.symm y) t)
    have h1 : φ' y t = e (φ (e.symm y) t) := by rw [← hφ, e.apply_symm_apply]
    rw [h1, e.symm_apply_apply, E.conj, hψ]
  hbar := fun p => ebar (E.hbar (ebar.symm p))
  hbar_continuous := ebar.continuous.comp (E.hbar_continuous.comp ebar.symm.continuous)
  hbar_emb := fun y => by
    show ebar (E.hbar (ebar.symm (emb' y))) = emb' (e (E.h (e.symm y)))
    have h1 : emb' y = ebar (emb (e.symm y)) := by rw [hemb, e.apply_symm_apply]
    rw [h1, ebar.symm_apply_apply, E.hbar_emb, hemb]
  hbar_vertex := fun p hp => by
    show ebar (E.hbar (ebar.symm p)) = p
    rw [E.hbar_vertex _ (hV p hp), ebar.apply_symm_apply]

/-- Change of coordinates in Definition 3.1, as a statement about `TopologicallyEquivalent`. -/
theorem TopologicallyEquivalent.transfer {emb : X → Xbar} {emb' : Y → Ybar} {V : Set Xbar}
    {V' : Set Ybar} {φ ψ : X → ℝ → X} {φ' ψ' : Y → ℝ → Y} (e : X ≃ₜ Y) (ebar : Xbar ≃ₜ Ybar)
    (hemb : ∀ z, ebar (emb z) = emb' (e z)) (hV : ∀ p ∈ V', ebar.symm p ∈ V)
    (hφ : ∀ z t, φ' (e z) t = e (φ z t)) (hψ : ∀ z t, ψ' (e z) t = e (ψ z t))
    (h : TopologicallyEquivalent emb V φ ψ) : TopologicallyEquivalent emb' V' φ' ψ' :=
  h.elim fun E => ⟨E.transfer e ebar hemb hV hφ hψ⟩

/-- Change of coordinates in Definition 3.1, in both directions: if `ebar` maps `V` onto `V'`,
the flows `φ, ψ` are equivalent iff their conjugates `φ', ψ'` are. -/
theorem topologicallyEquivalent_transfer_iff {emb : X → Xbar} {emb' : Y → Ybar} {V : Set Xbar}
    {V' : Set Ybar} {φ ψ : X → ℝ → X} {φ' ψ' : Y → ℝ → Y} (e : X ≃ₜ Y) (ebar : Xbar ≃ₜ Ybar)
    (hemb : ∀ z, ebar (emb z) = emb' (e z)) (hV : ebar '' V = V')
    (hφ : ∀ z t, φ' (e z) t = e (φ z t)) (hψ : ∀ z t, ψ' (e z) t = e (ψ z t)) :
    TopologicallyEquivalent emb V φ ψ ↔ TopologicallyEquivalent emb' V' φ' ψ' := by
  constructor
  · refine TopologicallyEquivalent.transfer e ebar hemb (fun p hp => ?_) hφ hψ
    rw [← hV] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rwa [ebar.symm_apply_apply]
  · refine TopologicallyEquivalent.transfer e.symm ebar.symm (fun y => ?_) (fun p hp => ?_)
      (fun y t => ?_) (fun y t => ?_)
    · have := hemb (e.symm y)
      rw [e.apply_symm_apply] at this
      rw [← this, ebar.symm_apply_apply]
    · rw [← hV]
      exact ⟨p, hp, rfl⟩
    · have := hφ (e.symm y) t
      rw [e.apply_symm_apply] at this
      rw [this, e.symm_apply_apply]
    · have := hψ (e.symm y) t
      rw [e.apply_symm_apply] at this
      rw [this, e.symm_apply_apply]

end DominanceInversion

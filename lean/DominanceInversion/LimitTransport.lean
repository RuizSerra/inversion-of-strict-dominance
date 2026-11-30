import DominanceInversion.Defs
import DominanceInversion.Equivalence

/-!
# Lemma A.1 (limit transport) and the two contradiction mechanisms of Appendix A

Appendix A, Part I, of the paper proves that no vertex-preserving topological equivalence
(Definition 3.1) exists on `𝒟`. It rests on Lemma A.1 and on two mechanisms, "Vertex limit" and
"Sweep". This file states and proves them for the generic Definition 3.1 of `Defs.lean`
(a state space `X`, a compactification `emb : X → Xbar`, a set of vertices `V ⊆ Xbar`), and
then gives a toolkit for the log-odds model `X = ℝ²`, `Xbar = [-∞, ∞]²`, `V = corners`.

Contents (numbers as printed in the paper). Auxiliary lemmas are in the namespace
`DominanceInversion.LimitTransport`.

* Limit sets `T^±(z, φ)` (Appendix A, "the non-empty closed set of limit points"):
  `LimitTransport.isClosed_limitSet`, `LimitTransport.limitSet_nonempty` (for a compact `Xbar`),
  `LimitTransport.limitSet_subset_of_eventually`, `LimitTransport.limitSet_eq_singleton_of_tendsto`,
  `LimitTransport.mem_limitSet_of_tendsto`, `LimitTransport.limitSet_subset_closure_range`.
* Lemma A.1 (i): `lemma_A_1_i` (and `VertexPreservingEquiv.hbar_boundary`); the general form
  `LimitTransport.hbar_not_mem_range`.
* Lemma A.1 (ii): `lemma_A_1_ii` (`T⁺`), `lemma_A_1_ii_bwd` (`T⁻`), and the dot-notation
  forms `VertexPreservingEquiv.hbar_mem_limitSet`, `VertexPreservingEquiv.hbar_mem_limitSet_bwd`;
  general forms `LimitTransport.hbar_mem_limitSet_atTop`, `LimitTransport.hbar_mem_limitSet_atBot`.
* The mechanisms of Appendix A, Part I: `not_equiv_of_vertex_limit`,
  `not_equiv_of_vertex_limit_bwd`, `not_equiv_of_sweep`, `not_equiv_of_sweep_bwd`, and the forms
  `not_topEquiv_of_vertex_limit(_bwd)`, `not_topEquiv_of_sweep(_bwd)` with conclusion
  `¬ TopologicallyEquivalent emb V φ ψ`.
* The log-odds model (Proposition 3.1 identifies `𝓜̄` with `[-∞, ∞]²`): the faces `faceF1`,
  `faceF0`, `faceG1`, `faceG0` (the paper's `F₁ = {x₁ = 1}`, `F₀ = {x₁ = 0}`, `G₁ = {y₁ = 1}`,
  `G₀ = {y₁ = 0}`); in `LimitTransport`: `isEmbedding_cemb`, `denseRange_cemb`,
  `compactSpace_ereal_prod`, `t2Space_ereal_prod`, `mem_range_cemb_iff`, `not_mem_range_cemb_iff`,
  `corners_not_mem_range`, `corners_eq` and the four corners, `isClosed_faceF1` (and siblings),
  `faceF1_subset_boundary` (and siblings), `boundary_eq_faces`; limit sets computed from the
  asymptotics of the two coordinates: `limitSet_subset_faceF1` (`v → +∞`) and its three siblings,
  `limitSet_fst_eq`, `limitSet_snd_eq` (convergence in `[-∞, ∞]`), `limitSet_fst_eq_coe`,
  `limitSet_snd_eq_coe` (finite limits), `limitSet_eq_singleton_cemb`, `mem_limitSet_cemb`,
  `limitSet_fst_le`, `limitSet_le_fst`, `limitSet_snd_le`, `limitSet_le_snd` (eventual bounds),
  `mem_closure_of_seq_limitSet`, `continuous_of_isPhaseFlow`. The mechanisms in this model,
  `not_topEquiv_cemb_of_vertex_limit(_bwd)` and `not_topEquiv_cemb_of_sweep(_bwd)`, need only
  that the curves of `ψ` are continuous.

Which clauses of Definition 3.1 Lemma A.1 uses. Part (i) uses only that `h` is a homeomorphism
(continuity of `h⁻¹`), that `h̄` is continuous, and that `h̄` extends `h`. Part (ii) uses in
addition the time change, `h(φ(z, t)) = ψ(h(z), τ(z, t))`, and that `τ(z, ·)` is monotone. Neither
part uses the orbit condition `h(𝒪(z, φ)) = 𝒪(h(z), ψ)`, the continuity of `τ` on `X × ℝ`,
`τ(z, 0) = 0`, nor that `h̄` fixes the vertices. The vertices enter only in the two mechanisms.
About the compactification, (i) uses that `emb` is inducing, that `Xbar` is Hausdorff and that
the point lies in the closure of `X` (automatic for a dense `emb`); (ii) does not need density,
since a limit point always lies in the closure of `X`, but needs `t ↦ ψ(h(z), t)` continuous.
-/

open Set Filter Topology

namespace DominanceInversion

section Generic

variable {X Xbar : Type*} [TopologicalSpace Xbar]

namespace LimitTransport

/-! ### Limit sets -/

/-- Appendix A: the set `T^±(z, φ)` of limit points is closed (in any space). -/
theorem isClosed_limitSet (emb : X → Xbar) (φ : X → ℝ → X) (l : Filter ℝ) (z : X) :
    IsClosed (limitSet emb φ l z) :=
  isClosed_setOfPred_clusterPt

/-- Appendix A: the set `T^±(z, φ)` of limit points is non-empty when the closure
`Xbar` is compact (as `𝓜̄` is), for any non-trivial filter of times, in particular `atTop` and
`atBot`. -/
theorem limitSet_nonempty [CompactSpace Xbar] (emb : X → Xbar) (φ : X → ℝ → X) (l : Filter ℝ)
    [NeBot l] (z : X) : (limitSet emb φ l z).Nonempty :=
  exists_clusterPt_of_compactSpace _

/-- If the curve eventually stays in a closed set `C`, so do its limit points. -/
theorem limitSet_subset_of_eventually {emb : X → Xbar} {φ : X → ℝ → X} {l : Filter ℝ} {z : X}
    {C : Set Xbar} (hC : IsClosed C) (h : ∀ᶠ t in l, emb (φ z t) ∈ C) :
    limitSet emb φ l z ⊆ C :=
  fun _ hp => hC.mem_of_mapClusterPt hp h

/-- Limit points lie in the closure of the state space. -/
theorem limitSet_subset_closure_range (emb : X → Xbar) (φ : X → ℝ → X) (l : Filter ℝ) (z : X) :
    limitSet emb φ l z ⊆ closure (range emb) :=
  limitSet_subset_of_eventually isClosed_closure
    (Eventually.of_forall fun _ => subset_closure (mem_range_self _))

/-- The limit of a convergent curve is a limit point. -/
theorem mem_limitSet_of_tendsto {emb : X → Xbar} {φ : X → ℝ → X} {l : Filter ℝ} [NeBot l]
    {z : X} {p : Xbar} (h : Tendsto (fun t => emb (φ z t)) l (𝓝 p)) :
    p ∈ limitSet emb φ l z :=
  h.mapClusterPt

/-- In a Hausdorff closure, a convergent curve has its limit as its only limit point. -/
theorem limitSet_eq_singleton_of_tendsto [T2Space Xbar] {emb : X → Xbar} {φ : X → ℝ → X}
    {l : Filter ℝ} [NeBot l] {z : X} {p : Xbar} (h : Tendsto (fun t => emb (φ z t)) l (𝓝 p)) :
    limitSet emb φ l z = {p} := by
  ext q
  constructor
  · intro hq
    exact eq_of_nhds_neBot (hq.clusterPt.mono h)
  · rintro rfl
    exact h.mapClusterPt

variable [TopologicalSpace X]

/-! ### Lemma A.1 (i) -/

/-- Lemma A.1 (i), general form: if `emb` is inducing and `Xbar` is Hausdorff, `h̄` maps every
boundary point `p ∉ X` that lies in the closure of `X` to a boundary point. Uses only that `h` is
a homeomorphism, `h̄` is continuous and `h̄ ∘ emb = emb ∘ h`. -/
theorem hbar_not_mem_range [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (E : VertexPreservingEquiv emb V φ ψ) (hemb : IsInducing emb) {p : Xbar}
    (hcl : p ∈ closure (range emb)) (hp : p ∉ range emb) : E.hbar p ∉ range emb := by
  rintro ⟨q, hq⟩
  -- interior states `x → p`, as the filter `comap emb (𝓝 p)` on `X`
  set F : Filter X := comap emb (𝓝 p) with hFdef
  have : NeBot F := comap_neBot fun t ht => by
    obtain ⟨_, hxt, x, rfl⟩ := mem_closure_iff_nhds.1 hcl t ht
    exact ⟨x, hxt⟩
  have h1 : Tendsto emb F (𝓝 p) := tendsto_comap
  have h2 : Tendsto (fun x => E.hbar (emb x)) F (𝓝 (E.hbar p)) :=
    (E.hbar_continuous.tendsto p).comp h1
  have h3 : Tendsto (emb ∘ E.h) F (𝓝 (emb q)) := by
    rw [hq]
    refine h2.congr fun x => ?_
    simp [E.hbar_emb]
  -- `h(x) → q` in `X`, hence `x → h⁻¹(q)`
  have h4 : Tendsto E.h F (𝓝 q) := hemb.tendsto_nhds_iff.2 h3
  have h5 : Tendsto (fun x => E.h.symm (E.h x)) F (𝓝 (E.h.symm q)) :=
    (E.h.symm.continuous.tendsto q).comp h4
  simp only [Homeomorph.symm_apply_apply] at h5
  have h6 : Tendsto emb F (𝓝 (emb (E.h.symm q))) := (hemb.continuous.tendsto _).comp h5
  exact hp ⟨_, (tendsto_nhds_unique h1 h6).symm⟩

/-! ### Lemma A.1 (ii) -/

/-- The image under `h̄` of a limit point of `φ(z, ·)` along `l` is a limit point of
`ψ(h(z), ·)` along `l'`, as soon as the time change `τ(z, ·)` tends to `l'` along `l`. -/
theorem hbar_mem_limitSet_of_tendsto_time {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (E : VertexPreservingEquiv emb V φ ψ) {l l' : Filter ℝ} {z : X} {p : Xbar}
    (hp : p ∈ limitSet emb φ l z) (hτ : Tendsto (E.τ z) l l') :
    E.hbar p ∈ limitSet emb ψ l' (E.h z) := by
  have h1 : MapClusterPt (E.hbar p) l (E.hbar ∘ fun t => emb (φ z t)) :=
    MapClusterPt.continuousAt_comp E.hbar_continuous.continuousAt hp
  have h2 : (E.hbar ∘ fun t => emb (φ z t)) = (fun s => emb (ψ (E.h z) s)) ∘ E.τ z := by
    funext t
    simp [E.hbar_emb, E.conj]
  rw [h2] at h1
  exact MapClusterPt.of_comp hτ h1

/-- If the time change `τ(z, ·)` converges to a finite `L` along `l`, then `h̄` maps every limit
point of `φ(z, ·)` along `l` to the interior point `ψ(h(z), L)`. -/
theorem hbar_eq_of_tendsto_time [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar}
    {φ ψ : X → ℝ → X} (E : VertexPreservingEquiv emb V φ ψ) (hembc : Continuous emb)
    {l : Filter ℝ} {z : X} {p : Xbar} (hp : p ∈ limitSet emb φ l z) {L : ℝ}
    (hτ : Tendsto (E.τ z) l (𝓝 L)) (hψ : ContinuousAt (ψ (E.h z)) L) :
    E.hbar p = emb (ψ (E.h z) L) := by
  have h1 : MapClusterPt (E.hbar p) l (E.hbar ∘ fun t => emb (φ z t)) :=
    MapClusterPt.continuousAt_comp E.hbar_continuous.continuousAt hp
  have h2 : (E.hbar ∘ fun t => emb (φ z t)) = (fun s => emb (ψ (E.h z) s)) ∘ E.τ z := by
    funext t
    simp [E.hbar_emb, E.conj]
  rw [h2] at h1
  have h3 : Tendsto ((fun s => emb (ψ (E.h z) s)) ∘ E.τ z) l (𝓝 (emb (ψ (E.h z) L))) :=
    ((hembc.tendsto _).comp hψ).comp hτ
  exact eq_of_nhds_neBot (h1.clusterPt.mono h3)

/-- Lemma A.1 (ii) for `T⁺`, general form. Hypotheses on the compactification: `emb` inducing,
`Xbar` Hausdorff (no density needed). On the flows: `t ↦ ψ(h(z), t)` continuous. Clauses of
Definition 3.1 used: `h` homeomorphism, `h̄` continuous extension, `h(φ(z,t)) = ψ(h(z), τ(z,t))`,
`τ(z, ·)` monotone. -/
theorem hbar_mem_limitSet_atTop [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar}
    {φ ψ : X → ℝ → X} (E : VertexPreservingEquiv emb V φ ψ) (hemb : IsInducing emb) {z : X}
    (hψ : Continuous (ψ (E.h z))) {p : Xbar} (hp : p ∈ limitSet emb φ atTop z)
    (hb : p ∉ range emb) : E.hbar p ∈ limitSet emb ψ atTop (E.h z) := by
  have hmono : Monotone (E.τ z) := (E.τ_strictMono z).monotone
  by_cases hbdd : BddAbove (range (E.τ z))
  · exfalso
    have hτ : Tendsto (E.τ z) atTop (𝓝 (⨆ t, E.τ z t)) := tendsto_atTop_ciSup hmono hbdd
    have heq := hbar_eq_of_tendsto_time E hemb.continuous hp hτ hψ.continuousAt
    exact hbar_not_mem_range E hemb (limitSet_subset_closure_range emb φ atTop z hp) hb
      ⟨_, heq.symm⟩
  · have hτ : Tendsto (E.τ z) atTop atTop := by
      refine tendsto_atTop_atTop_of_monotone hmono fun b => ?_
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hbdd b
      exact ⟨a, ha.le⟩
    exact hbar_mem_limitSet_of_tendsto_time E hp hτ

/-- Lemma A.1 (ii) for `T⁻`, general form (same hypotheses as `hbar_mem_limitSet_atTop`). -/
theorem hbar_mem_limitSet_atBot [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar}
    {φ ψ : X → ℝ → X} (E : VertexPreservingEquiv emb V φ ψ) (hemb : IsInducing emb) {z : X}
    (hψ : Continuous (ψ (E.h z))) {p : Xbar} (hp : p ∈ limitSet emb φ atBot z)
    (hb : p ∉ range emb) : E.hbar p ∈ limitSet emb ψ atBot (E.h z) := by
  have hmono : Monotone (E.τ z) := (E.τ_strictMono z).monotone
  by_cases hbdd : BddBelow (range (E.τ z))
  · exfalso
    have hτ : Tendsto (E.τ z) atBot (𝓝 (⨅ t, E.τ z t)) := tendsto_atBot_ciInf hmono hbdd
    have heq := hbar_eq_of_tendsto_time E hemb.continuous hp hτ hψ.continuousAt
    exact hbar_not_mem_range E hemb (limitSet_subset_closure_range emb φ atBot z hp) hb
      ⟨_, heq.symm⟩
  · have hτ : Tendsto (E.τ z) atBot atBot := by
      refine tendsto_atBot_atBot_of_monotone hmono fun b => ?_
      rw [not_bddBelow_iff] at hbdd
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hbdd b
      exact ⟨a, ha.le⟩
    exact hbar_mem_limitSet_of_tendsto_time E hp hτ

end LimitTransport

variable [TopologicalSpace X]

/-! ### Lemma A.1 as printed -/

/-- **Lemma A.1 (i)** (Limit transport under vertex-preserving equivalence). "Let `h` be a
topological equivalence from `(𝓜, 𝒳_Log)` to `(𝓜, 𝒳_Lin)` [with] a continuous extension `h̄`
as in Definition 3.1. Then: (i) `h̄` maps boundary points of `𝓜̄` to boundary points".
(One word of the printed statement is replaced by "[with]", as this file avoids it.)

Here for the generic Definition 3.1: `emb : X → Xbar` an embedding with dense range into a
Hausdorff space; a boundary point is a point outside `Set.range emb`. -/
theorem lemma_A_1_i {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar] [T2Space Xbar]
    {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X} (E : VertexPreservingEquiv emb V φ ψ)
    (hemb : IsEmbedding emb) (hd : DenseRange emb) {p : Xbar} (hp : p ∉ Set.range emb) :
    E.hbar p ∉ Set.range emb :=
  LimitTransport.hbar_not_mem_range E hemb.isInducing (hd.closure_eq ▸ mem_univ p) hp

/-- **Lemma A.1 (ii)**, forward limit sets. "(ii) if `p ∈ T⁺(z, φ_Log)` is a boundary point, then
`h̄(p) ∈ T⁺(h(z), φ_Lin)`".

The density of `emb` is not used (see `LimitTransport.hbar_mem_limitSet_atTop`, which also needs
continuity of the single curve `ψ(h(z), ·)` only). -/
theorem lemma_A_1_ii {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]
    [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (E : VertexPreservingEquiv emb V φ ψ) (hemb : IsEmbedding emb) (hd : DenseRange emb)
    (hψ : ∀ z, Continuous (ψ z)) {z : X} {p : Xbar} (hp : p ∈ limitSet emb φ atTop z)
    (hb : p ∉ Set.range emb) : E.hbar p ∈ limitSet emb ψ atTop (E.h z) :=
  have _ := hd
  LimitTransport.hbar_mem_limitSet_atTop E hemb.isInducing (hψ _) hp hb

/-- **Lemma A.1 (ii)**, backward limit sets: "and likewise for `T⁻`". -/
theorem lemma_A_1_ii_bwd {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]
    [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (E : VertexPreservingEquiv emb V φ ψ) (hemb : IsEmbedding emb) (hd : DenseRange emb)
    (hψ : ∀ z, Continuous (ψ z)) {z : X} {p : Xbar} (hp : p ∈ limitSet emb φ atBot z)
    (hb : p ∉ Set.range emb) : E.hbar p ∈ limitSet emb ψ atBot (E.h z) :=
  have _ := hd
  LimitTransport.hbar_mem_limitSet_atBot E hemb.isInducing (hψ _) hp hb

/-- Lemma A.1 (i), dot notation. -/
theorem VertexPreservingEquiv.hbar_boundary [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar}
    {φ ψ : X → ℝ → X} (E : VertexPreservingEquiv emb V φ ψ) (hemb : IsEmbedding emb)
    (hd : DenseRange emb) {p : Xbar} (hp : p ∉ Set.range emb) : E.hbar p ∉ Set.range emb :=
  lemma_A_1_i E hemb hd hp

/-- Lemma A.1 (ii) for `T⁺`, dot notation. -/
theorem VertexPreservingEquiv.hbar_mem_limitSet [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar}
    {φ ψ : X → ℝ → X} (E : VertexPreservingEquiv emb V φ ψ) (hemb : IsEmbedding emb)
    (hψ : ∀ z, Continuous (ψ z)) {z : X} {p : Xbar} (hp : p ∈ limitSet emb φ atTop z)
    (hb : p ∉ Set.range emb) : E.hbar p ∈ limitSet emb ψ atTop (E.h z) :=
  LimitTransport.hbar_mem_limitSet_atTop E hemb.isInducing (hψ _) hp hb

/-- Lemma A.1 (ii) for `T⁻`, dot notation. -/
theorem VertexPreservingEquiv.hbar_mem_limitSet_bwd [T2Space Xbar] {emb : X → Xbar}
    {V : Set Xbar} {φ ψ : X → ℝ → X} (E : VertexPreservingEquiv emb V φ ψ)
    (hemb : IsEmbedding emb) (hψ : ∀ z, Continuous (ψ z)) {z : X} {p : Xbar}
    (hp : p ∈ limitSet emb φ atBot z) (hb : p ∉ Set.range emb) :
    E.hbar p ∈ limitSet emb ψ atBot (E.h z) :=
  LimitTransport.hbar_mem_limitSet_atBot E hemb.isInducing (hψ _) hp hb

/-! ### The two contradiction mechanisms (Appendix A, Part I) -/

namespace LimitTransport

/-- The sweep mechanism for an arbitrary filter `l` of times along which Lemma A.1 (ii) holds. -/
theorem sweep_core {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (E : VertexPreservingEquiv emb V φ ψ) {l : Filter ℝ}
    (htrans : ∀ z p, p ∈ limitSet emb φ l z → p ∉ range emb →
      E.hbar p ∈ limitSet emb ψ l (E.h z))
    {C : Set Xbar} (hC : IsClosed C) (hlim : ∀ z', limitSet emb ψ l z' ⊆ C) {p : Xbar}
    (hpV : p ∈ V) (hpC : p ∉ C)
    (hacc : p ∈ closure {q | q ∉ range emb ∧ ∃ z, q ∈ limitSet emb φ l z}) : False := by
  have hS : E.hbar '' {q | q ∉ range emb ∧ ∃ z, q ∈ limitSet emb φ l z} ⊆ C := by
    rintro _ ⟨q, ⟨hqb, z, hqz⟩, rfl⟩
    exact hlim _ (htrans z q hqz hqb)
  have h1 : E.hbar p ∈ closure (E.hbar '' {q | q ∉ range emb ∧ ∃ z, q ∈ limitSet emb φ l z}) :=
    image_closure_subset_closure_image E.hbar_continuous (mem_image_of_mem _ hacc)
  have h2 : E.hbar p ∈ C := hC.closure_subset (closure_mono hS h1)
  rw [E.hbar_vertex p hpV] at h2
  exact hpC h2

end LimitTransport

/-- **Vertex limit** (Appendix A, Part I): "If some log-linear orbit converges forwards to
a vertex `V ∈ F₁` ..., then `h̄(V) = V` lies in a set containing no point of `F₁` ..., which is
impossible." Generic form: a vertex `p` outside `X` that is a forward limit point of some orbit
of `φ` and a forward limit point of no orbit of `ψ` rules out every equivalence. -/
theorem not_equiv_of_vertex_limit {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]
    [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (E : VertexPreservingEquiv emb V φ ψ) (hemb : IsEmbedding emb) (hd : DenseRange emb)
    (hψ : ∀ z, Continuous (ψ z)) {p : Xbar} (hpV : p ∈ V) (hpb : p ∉ Set.range emb) {z : X}
    (hpz : p ∈ limitSet emb φ atTop z) (hnot : ∀ z', p ∉ limitSet emb ψ atTop z') : False := by
  have h := lemma_A_1_ii E hemb hd hψ hpz hpb
  rw [E.hbar_vertex p hpV] at h
  exact hnot _ h

/-- **Vertex limit**, backward time ("or backwards to a vertex `V ∈ F₀`"). -/
theorem not_equiv_of_vertex_limit_bwd {X Xbar : Type*} [TopologicalSpace X]
    [TopologicalSpace Xbar] [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (E : VertexPreservingEquiv emb V φ ψ) (hemb : IsEmbedding emb) (hd : DenseRange emb)
    (hψ : ∀ z, Continuous (ψ z)) {p : Xbar} (hpV : p ∈ V) (hpb : p ∉ Set.range emb) {z : X}
    (hpz : p ∈ limitSet emb φ atBot z) (hnot : ∀ z', p ∉ limitSet emb ψ atBot z') : False := by
  have h := lemma_A_1_ii_bwd E hemb hd hψ hpz hpb
  rw [E.hbar_vertex p hpV] at h
  exact hnot _ h

/-- **Sweep** (Appendix A, Part I): "If forward limit points of a family of log-linear
orbits accumulate at a vertex `V`, their `h̄`-images lie in the closed corridor ... and
continuity of `h̄` then places `h̄(V) = V` in that closed set, which is impossible whenever the
set excludes `V`." Generic form: `C` is a closed set containing every forward limit set of `ψ`,
and the vertex `p ∉ C` is in the closure of the boundary points that are forward limit points of
`φ`. (The density of `emb` is not used.) -/
theorem not_equiv_of_sweep {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]
    [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (E : VertexPreservingEquiv emb V φ ψ) (hemb : IsEmbedding emb) (hd : DenseRange emb)
    (hψ : ∀ z, Continuous (ψ z)) {C : Set Xbar} (hC : IsClosed C)
    (hlim : ∀ z', limitSet emb ψ atTop z' ⊆ C) {p : Xbar} (hpV : p ∈ V) (hpC : p ∉ C)
    (hacc : p ∈ closure {q | q ∉ Set.range emb ∧ ∃ z, q ∈ limitSet emb φ atTop z}) : False :=
  LimitTransport.sweep_core E (fun _ _ hq hb => lemma_A_1_ii E hemb hd hψ hq hb) hC hlim hpV
    hpC hacc

/-- **Sweep**, backward time. -/
theorem not_equiv_of_sweep_bwd {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]
    [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (E : VertexPreservingEquiv emb V φ ψ) (hemb : IsEmbedding emb) (hd : DenseRange emb)
    (hψ : ∀ z, Continuous (ψ z)) {C : Set Xbar} (hC : IsClosed C)
    (hlim : ∀ z', limitSet emb ψ atBot z' ⊆ C) {p : Xbar} (hpV : p ∈ V) (hpC : p ∉ C)
    (hacc : p ∈ closure {q | q ∉ Set.range emb ∧ ∃ z, q ∈ limitSet emb φ atBot z}) : False :=
  LimitTransport.sweep_core E (fun _ _ hq hb => lemma_A_1_ii_bwd E hemb hd hψ hq hb) hC hlim hpV
    hpC hacc

/-- Vertex limit, as non-equivalence. -/
theorem not_topEquiv_of_vertex_limit {X Xbar : Type*} [TopologicalSpace X]
    [TopologicalSpace Xbar] [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (hemb : IsEmbedding emb) (hd : DenseRange emb) (hψ : ∀ z, Continuous (ψ z)) {p : Xbar}
    (hpV : p ∈ V) (hpb : p ∉ Set.range emb) {z : X} (hpz : p ∈ limitSet emb φ atTop z)
    (hnot : ∀ z', p ∉ limitSet emb ψ atTop z') : ¬ TopologicallyEquivalent emb V φ ψ :=
  fun ⟨E⟩ => not_equiv_of_vertex_limit E hemb hd hψ hpV hpb hpz hnot

/-- Vertex limit in backward time, as non-equivalence. -/
theorem not_topEquiv_of_vertex_limit_bwd {X Xbar : Type*} [TopologicalSpace X]
    [TopologicalSpace Xbar] [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (hemb : IsEmbedding emb) (hd : DenseRange emb) (hψ : ∀ z, Continuous (ψ z)) {p : Xbar}
    (hpV : p ∈ V) (hpb : p ∉ Set.range emb) {z : X} (hpz : p ∈ limitSet emb φ atBot z)
    (hnot : ∀ z', p ∉ limitSet emb ψ atBot z') : ¬ TopologicallyEquivalent emb V φ ψ :=
  fun ⟨E⟩ => not_equiv_of_vertex_limit_bwd E hemb hd hψ hpV hpb hpz hnot

/-- Sweep, as non-equivalence. -/
theorem not_topEquiv_of_sweep {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]
    [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (hemb : IsEmbedding emb) (hd : DenseRange emb) (hψ : ∀ z, Continuous (ψ z))
    {C : Set Xbar} (hC : IsClosed C) (hlim : ∀ z', limitSet emb ψ atTop z' ⊆ C) {p : Xbar}
    (hpV : p ∈ V) (hpC : p ∉ C)
    (hacc : p ∈ closure {q | q ∉ Set.range emb ∧ ∃ z, q ∈ limitSet emb φ atTop z}) :
    ¬ TopologicallyEquivalent emb V φ ψ :=
  fun ⟨E⟩ => not_equiv_of_sweep E hemb hd hψ hC hlim hpV hpC hacc

/-- Sweep in backward time, as non-equivalence. -/
theorem not_topEquiv_of_sweep_bwd {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]
    [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X}
    (hemb : IsEmbedding emb) (hd : DenseRange emb) (hψ : ∀ z, Continuous (ψ z))
    {C : Set Xbar} (hC : IsClosed C) (hlim : ∀ z', limitSet emb ψ atBot z' ⊆ C) {p : Xbar}
    (hpV : p ∈ V) (hpC : p ∉ C)
    (hacc : p ∈ closure {q | q ∉ Set.range emb ∧ ∃ z, q ∈ limitSet emb φ atBot z}) :
    ¬ TopologicallyEquivalent emb V φ ψ :=
  fun ⟨E⟩ => not_equiv_of_sweep_bwd E hemb hd hψ hC hlim hpV hpC hacc

end Generic

/-! ## The log-odds model: `X = ℝ²`, `Xbar = [-∞, ∞]²`, vertices `corners` -/

section LogOdds

/-- The faces of `[-∞, ∞]²` named in Appendix A, Part I, "writing `F₁ = {x₁ = 1}`,
`F₀ = {x₁ = 0}`, `G₁ = {y₁ = 1}` and `G₀ = {y₁ = 0}` for the boundary faces". In log-odds
coordinates `x₁ = σ(v)`, `y₁ = σ(w)`: `F₁ = {v = +∞}`. -/
def faceF1 : Set (EReal × EReal) := {p | p.1 = ⊤}

/-- The face `F₀ = {x₁ = 0}`, that is `{v = -∞}`. -/
def faceF0 : Set (EReal × EReal) := {p | p.1 = ⊥}

/-- The face `G₁ = {y₁ = 1}`, that is `{w = +∞}`. -/
def faceG1 : Set (EReal × EReal) := {p | p.2 = ⊤}

/-- The face `G₀ = {y₁ = 0}`, that is `{w = -∞}`. -/
def faceG0 : Set (EReal × EReal) := {p | p.2 = ⊥}

namespace LimitTransport

theorem denseRange_coe_ereal : DenseRange ((↑) : ℝ → EReal) := by
  rw [DenseRange, Dense]
  intro x
  rw [EReal.range_coe_eq_Ioo, closure_Ioo bot_lt_top.ne, Icc_bot_top]
  exact mem_univ x

/-- The curves of a phase flow are continuous. -/
theorem continuous_of_isPhaseFlow {F : ℝ × ℝ → ℝ × ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow F φ) (z : ℝ × ℝ) : Continuous (φ z) :=
  continuous_iff_continuousAt.2 fun t => ((hφ z).2 t).continuousAt

/-- The closure `[-∞, ∞]²` is compact. -/
theorem compactSpace_ereal_prod : CompactSpace (EReal × EReal) := inferInstance

/-- The closure `[-∞, ∞]²` is Hausdorff. -/
theorem t2Space_ereal_prod : T2Space (EReal × EReal) := inferInstance

/-- `cemb : ℝ² → [-∞, ∞]²` is a topological embedding. -/
theorem isEmbedding_cemb : IsEmbedding cemb :=
  EReal.isEmbedding_coe.prodMap EReal.isEmbedding_coe

/-- `cemb : ℝ² → [-∞, ∞]²` has dense range. -/
theorem denseRange_cemb : DenseRange cemb :=
  LimitTransport.denseRange_coe_ereal.prodMap LimitTransport.denseRange_coe_ereal

/-- A point of `[-∞, ∞]²` is an interior point iff both coordinates are finite. -/
theorem mem_range_cemb_iff {p : EReal × EReal} :
    p ∈ range cemb ↔ (p.1 ≠ ⊤ ∧ p.1 ≠ ⊥) ∧ (p.2 ≠ ⊤ ∧ p.2 ≠ ⊥) := by
  constructor
  · rintro ⟨z, rfl⟩
    simp [cemb]
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨(p.1.toReal, p.2.toReal), ?_⟩
    simp only [cemb, EReal.coe_toReal h1 h2, EReal.coe_toReal h3 h4]

/-- A point of `[-∞, ∞]²` is a boundary point iff one of its coordinates is infinite. -/
theorem not_mem_range_cemb_iff {p : EReal × EReal} :
    p ∉ range cemb ↔ p.1 = ⊤ ∨ p.1 = ⊥ ∨ p.2 = ⊤ ∨ p.2 = ⊥ := by
  rw [mem_range_cemb_iff]
  tauto

/-- The vertices are boundary points. -/
theorem corners_not_mem_range {p : EReal × EReal} (hp : p ∈ corners) : p ∉ range cemb := by
  rw [not_mem_range_cemb_iff]
  rcases hp.1 with h | h <;> simp [h]

/-- `corners` is disjoint from the interior. -/
theorem disjoint_corners_range : Disjoint corners (range cemb) :=
  Set.disjoint_left.2 fun _ hp => corners_not_mem_range hp

theorem top_top_mem_corners : ((⊤ : EReal), (⊤ : EReal)) ∈ corners := by simp [corners]
theorem top_bot_mem_corners : ((⊤ : EReal), (⊥ : EReal)) ∈ corners := by simp [corners]
theorem bot_top_mem_corners : ((⊥ : EReal), (⊤ : EReal)) ∈ corners := by simp [corners]
theorem bot_bot_mem_corners : ((⊥ : EReal), (⊥ : EReal)) ∈ corners := by simp [corners]

/-- `corners` consists of exactly the four points `(±∞, ±∞)`. -/
theorem corners_eq : corners = {(⊤, ⊤), (⊤, ⊥), (⊥, ⊤), (⊥, ⊥)} := by
  ext ⟨a, b⟩
  simp only [corners, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  tauto

theorem isClosed_faceF1 : IsClosed faceF1 := isClosed_eq continuous_fst continuous_const
theorem isClosed_faceF0 : IsClosed faceF0 := isClosed_eq continuous_fst continuous_const
theorem isClosed_faceG1 : IsClosed faceG1 := isClosed_eq continuous_snd continuous_const
theorem isClosed_faceG0 : IsClosed faceG0 := isClosed_eq continuous_snd continuous_const

theorem faceF1_subset_boundary : faceF1 ⊆ (range cemb)ᶜ := fun _ hp =>
  not_mem_range_cemb_iff.2 (Or.inl hp)
theorem faceF0_subset_boundary : faceF0 ⊆ (range cemb)ᶜ := fun _ hp =>
  not_mem_range_cemb_iff.2 (Or.inr (Or.inl hp))
theorem faceG1_subset_boundary : faceG1 ⊆ (range cemb)ᶜ := fun _ hp =>
  not_mem_range_cemb_iff.2 (Or.inr (Or.inr (Or.inl hp)))
theorem faceG0_subset_boundary : faceG0 ⊆ (range cemb)ᶜ := fun _ hp =>
  not_mem_range_cemb_iff.2 (Or.inr (Or.inr (Or.inr hp)))

/-- The boundary of `[-∞, ∞]²` is the union of the four faces. -/
theorem boundary_eq_faces : (range cemb)ᶜ = faceF1 ∪ faceF0 ∪ faceG1 ∪ faceG0 := by
  ext p
  simp only [mem_compl_iff, not_mem_range_cemb_iff, faceF1, faceF0, faceG1, faceG0, mem_union,
    mem_ofPred_eq]
  tauto

/-! ### Limit sets from the asymptotics of the two coordinates

For `φ : ℝ² → ℝ → ℝ²`, `limitSet cemb φ l z` is the set of cluster points of
`t ↦ ((φ z t).1, (φ z t).2) ∈ [-∞, ∞]²` along `l` (`atTop` for `T⁺`, `atBot` for `T⁻`). To use
these lemmas for a single curve `γ : ℝ → ℝ²`, take `φ := fun _ => γ`. -/

section Coordinates

variable {φ : ℝ × ℝ → ℝ → ℝ × ℝ} {l : Filter ℝ} {z : ℝ × ℝ}

/-- If the first coordinate tends to `a ∈ [-∞, ∞]`, every limit point has first coordinate `a`. -/
theorem limitSet_fst_eq {a : EReal} (h : Tendsto (fun t => ((φ z t).1 : EReal)) l (𝓝 a)) :
    ∀ p ∈ limitSet cemb φ l z, p.1 = a := by
  intro p hp
  have h1 : MapClusterPt p.1 l (Prod.fst ∘ fun t => cemb (φ z t)) :=
    MapClusterPt.continuousAt_comp continuous_fst.continuousAt hp
  exact eq_of_nhds_neBot (h1.clusterPt.mono h)

/-- If the second coordinate tends to `b ∈ [-∞, ∞]`, every limit point has second coordinate
`b`. -/
theorem limitSet_snd_eq {b : EReal} (h : Tendsto (fun t => ((φ z t).2 : EReal)) l (𝓝 b)) :
    ∀ p ∈ limitSet cemb φ l z, p.2 = b := by
  intro p hp
  have h1 : MapClusterPt p.2 l (Prod.snd ∘ fun t => cemb (φ z t)) :=
    MapClusterPt.continuousAt_comp continuous_snd.continuousAt hp
  exact eq_of_nhds_neBot (h1.clusterPt.mono h)

/-- If `v → +∞`, every limit point lies on `F₁`. -/
theorem limitSet_subset_faceF1 (h : Tendsto (fun t => (φ z t).1) l atTop) :
    limitSet cemb φ l z ⊆ faceF1 :=
  limitSet_fst_eq (EReal.tendsto_coe_nhds_top_iff.2 h)

/-- If `v → -∞`, every limit point lies on `F₀`. -/
theorem limitSet_subset_faceF0 (h : Tendsto (fun t => (φ z t).1) l atBot) :
    limitSet cemb φ l z ⊆ faceF0 :=
  limitSet_fst_eq (EReal.tendsto_coe_nhds_bot_iff.2 h)

/-- If `w → +∞`, every limit point lies on `G₁`. -/
theorem limitSet_subset_faceG1 (h : Tendsto (fun t => (φ z t).2) l atTop) :
    limitSet cemb φ l z ⊆ faceG1 :=
  limitSet_snd_eq (EReal.tendsto_coe_nhds_top_iff.2 h)

/-- If `w → -∞`, every limit point lies on `G₀`. -/
theorem limitSet_subset_faceG0 (h : Tendsto (fun t => (φ z t).2) l atBot) :
    limitSet cemb φ l z ⊆ faceG0 :=
  limitSet_snd_eq (EReal.tendsto_coe_nhds_bot_iff.2 h)

/-- If `v → a ∈ ℝ`, every limit point has first coordinate `a`. -/
theorem limitSet_fst_eq_coe {a : ℝ} (h : Tendsto (fun t => (φ z t).1) l (𝓝 a)) :
    ∀ p ∈ limitSet cemb φ l z, p.1 = (a : EReal) :=
  limitSet_fst_eq (EReal.tendsto_coe.2 h)

/-- If `w → b ∈ ℝ`, every limit point has second coordinate `b`. -/
theorem limitSet_snd_eq_coe {b : ℝ} (h : Tendsto (fun t => (φ z t).2) l (𝓝 b)) :
    ∀ p ∈ limitSet cemb φ l z, p.2 = (b : EReal) :=
  limitSet_snd_eq (EReal.tendsto_coe.2 h)

/-- If both coordinates converge in `[-∞, ∞]` (to finite or infinite values), the limit set is
the single limit point. -/
theorem limitSet_eq_singleton_cemb [NeBot l] {a b : EReal}
    (h1 : Tendsto (fun t => ((φ z t).1 : EReal)) l (𝓝 a))
    (h2 : Tendsto (fun t => ((φ z t).2 : EReal)) l (𝓝 b)) :
    limitSet cemb φ l z = {(a, b)} :=
  limitSet_eq_singleton_of_tendsto (h1.prodMk_nhds h2)

/-- If both coordinates converge in `[-∞, ∞]`, the limit is a limit point. -/
theorem mem_limitSet_cemb [NeBot l] {a b : EReal}
    (h1 : Tendsto (fun t => ((φ z t).1 : EReal)) l (𝓝 a))
    (h2 : Tendsto (fun t => ((φ z t).2 : EReal)) l (𝓝 b)) :
    (a, b) ∈ limitSet cemb φ l z :=
  mem_limitSet_of_tendsto (h1.prodMk_nhds h2)

/-- If eventually `v ≤ c`, every limit point has first coordinate `≤ c`. -/
theorem limitSet_fst_le {c : ℝ} (h : ∀ᶠ t in l, (φ z t).1 ≤ c) :
    ∀ p ∈ limitSet cemb φ l z, p.1 ≤ (c : EReal) :=
  fun _ hp => limitSet_subset_of_eventually (C := {q : EReal × EReal | q.1 ≤ c})
    (isClosed_le continuous_fst continuous_const)
    (h.mono fun _ ht => EReal.coe_le_coe_iff.2 ht) hp

/-- If eventually `c ≤ v`, every limit point has first coordinate `≥ c`. -/
theorem limitSet_le_fst {c : ℝ} (h : ∀ᶠ t in l, c ≤ (φ z t).1) :
    ∀ p ∈ limitSet cemb φ l z, (c : EReal) ≤ p.1 :=
  fun _ hp => limitSet_subset_of_eventually (C := {q : EReal × EReal | (c : EReal) ≤ q.1})
    (isClosed_le continuous_const continuous_fst)
    (h.mono fun _ ht => EReal.coe_le_coe_iff.2 ht) hp

/-- If eventually `w ≤ c`, every limit point has second coordinate `≤ c`. -/
theorem limitSet_snd_le {c : ℝ} (h : ∀ᶠ t in l, (φ z t).2 ≤ c) :
    ∀ p ∈ limitSet cemb φ l z, p.2 ≤ (c : EReal) :=
  fun _ hp => limitSet_subset_of_eventually (C := {q : EReal × EReal | q.2 ≤ c})
    (isClosed_le continuous_snd continuous_const)
    (h.mono fun _ ht => EReal.coe_le_coe_iff.2 ht) hp

/-- If eventually `c ≤ w`, every limit point has second coordinate `≥ c`. -/
theorem limitSet_le_snd {c : ℝ} (h : ∀ᶠ t in l, c ≤ (φ z t).2) :
    ∀ p ∈ limitSet cemb φ l z, (c : EReal) ≤ p.2 :=
  fun _ hp => limitSet_subset_of_eventually (C := {q : EReal × EReal | (c : EReal) ≤ q.2})
    (isClosed_le continuous_const continuous_snd)
    (h.mono fun _ ht => EReal.coe_le_coe_iff.2 ht) hp

end Coordinates

/-- A sufficient condition for the accumulation hypothesis of the sweep: boundary points
`q n ∈ T(z n)` converging to `p`. -/
theorem mem_closure_of_seq_limitSet {X Xbar : Type*} [TopologicalSpace Xbar] {emb : X → Xbar}
    {φ : X → ℝ → X} {l : Filter ℝ} {p : Xbar} (q : ℕ → Xbar) (zs : ℕ → X)
    (hq : ∀ n, q n ∈ limitSet emb φ l (zs n)) (hqb : ∀ n, q n ∉ Set.range emb)
    (hlim : Tendsto q atTop (𝓝 p)) :
    p ∈ closure {r | r ∉ Set.range emb ∧ ∃ z, r ∈ limitSet emb φ l z} :=
  mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨hqb n, zs n, hq n⟩)

end LimitTransport

/-! ### The mechanisms in the log-odds model -/

/-- Vertex limit in the log-odds model (forward time): a corner that is a forward limit point of
an orbit of `φ` and of no orbit of `ψ`. -/
theorem not_topEquiv_cemb_of_vertex_limit {φ ψ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hψ : ∀ z, Continuous (ψ z)) {p : EReal × EReal} (hpV : p ∈ corners) {z : ℝ × ℝ}
    (hpz : p ∈ limitSet cemb φ atTop z) (hnot : ∀ z', p ∉ limitSet cemb ψ atTop z') :
    ¬ TopologicallyEquivalent cemb corners φ ψ :=
  not_topEquiv_of_vertex_limit LimitTransport.isEmbedding_cemb LimitTransport.denseRange_cemb hψ
    hpV (LimitTransport.corners_not_mem_range hpV) hpz hnot

/-- Vertex limit in the log-odds model (backward time). -/
theorem not_topEquiv_cemb_of_vertex_limit_bwd {φ ψ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hψ : ∀ z, Continuous (ψ z)) {p : EReal × EReal} (hpV : p ∈ corners) {z : ℝ × ℝ}
    (hpz : p ∈ limitSet cemb φ atBot z) (hnot : ∀ z', p ∉ limitSet cemb ψ atBot z') :
    ¬ TopologicallyEquivalent cemb corners φ ψ :=
  not_topEquiv_of_vertex_limit_bwd LimitTransport.isEmbedding_cemb
    LimitTransport.denseRange_cemb hψ hpV (LimitTransport.corners_not_mem_range hpV) hpz hnot

/-- Sweep in the log-odds model (forward time). -/
theorem not_topEquiv_cemb_of_sweep {φ ψ : ℝ × ℝ → ℝ → ℝ × ℝ} (hψ : ∀ z, Continuous (ψ z))
    {C : Set (EReal × EReal)} (hC : IsClosed C) (hlim : ∀ z', limitSet cemb ψ atTop z' ⊆ C)
    {p : EReal × EReal} (hpV : p ∈ corners) (hpC : p ∉ C)
    (hacc : p ∈ closure {q | q ∉ Set.range cemb ∧ ∃ z, q ∈ limitSet cemb φ atTop z}) :
    ¬ TopologicallyEquivalent cemb corners φ ψ :=
  not_topEquiv_of_sweep LimitTransport.isEmbedding_cemb LimitTransport.denseRange_cemb hψ hC hlim
    hpV hpC hacc

/-- Sweep in the log-odds model (backward time). -/
theorem not_topEquiv_cemb_of_sweep_bwd {φ ψ : ℝ × ℝ → ℝ → ℝ × ℝ} (hψ : ∀ z, Continuous (ψ z))
    {C : Set (EReal × EReal)} (hC : IsClosed C) (hlim : ∀ z', limitSet cemb ψ atBot z' ⊆ C)
    {p : EReal × EReal} (hpV : p ∈ corners) (hpC : p ∉ C)
    (hacc : p ∈ closure {q | q ∉ Set.range cemb ∧ ∃ z, q ∈ limitSet cemb φ atBot z}) :
    ¬ TopologicallyEquivalent cemb corners φ ψ :=
  not_topEquiv_of_sweep_bwd LimitTransport.isEmbedding_cemb LimitTransport.denseRange_cemb hψ hC
    hlim hpV hpC hacc

end LogOdds

end DominanceInversion

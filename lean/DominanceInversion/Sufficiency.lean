import DominanceInversion.Energy
import DominanceInversion.OrbitEquivalence
import DominanceInversion.Flow
import DominanceInversion.Transfer
import DominanceInversion.Symmetry
import DominanceInversion.Characterisation
import DominanceInversion.Displacement
import DominanceInversion.StagHunt

/-!
# Theorem 3.1: the games of `ℰ` have equivalent flows (Appendix A, Part II)

Theorem 3.1 (Section 3.2): "The log-linear flow of a `2 × 2` bimatrix game is not topologically
equivalent to its linear flow, in the vertex-preserving sense of Definition 3.1, if and only if
at least one agent satisfies the one-dimensional non-equivalence condition
`𝒫_i : (Δ₀ⁱ · Δ₁ⁱ > 0) ∨ (Δ₀ⁱ · Δ₁ⁱ = 0 ∧ Δ₀ⁱ ≠ Δ₁ⁱ)`. The entire parameter space `ℝ^{4×2}` is
thereby partitioned into the set `𝒟` of topologically non-equivalent games, [...] and its
complement, `ℰ = ℝ^{4×2} \ 𝒟`, containing topologically equivalent flows."

This file proves the direction "`ℰ` ⇒ equivalent" (Appendix A, Part II, "Sufficiency"), in both
models of Definition 3.1, and the glue that turns it into the full Theorem 3.1 once the other
direction is supplied.

Contents.

* One agent: `Sufficiency.exists_agentMatch`, `Sufficiency.exists_energyMatch_of_not_condP`:
  every agent that fails `𝒫_i` (eq. (8)) has an energy match `v̇_Log = r · v̇_Lin ∘ α`, with
  `α` an increasing homeomorphism of `ℝ`, `α' = r`, `r` continuous and bounded below by a
  positive constant (Step 5 for `Δ₀Δ₁ < 0`; the identity for a fully indifferent agent).
* Rest points: `Sufficiency.rest_iff_rest` (any equivalence of Definition 3.1 maps rest points
  to rest points and nothing else to them), `Sufficiency.image_restSet` (in log-odds
  coordinates it maps the zero set of `𝒳_Log` onto that of `𝒳_Lin`).
* **Theorem 3.1, `ℰ` ⇒ equivalent**: `thm_3_1_equiv` (log-odds model), `thm_3_1_equiv_simplex`
  (on `𝓜 = 𝓢°₂ × 𝓢°₂` as printed); the description of the constructed equivalence,
  `Sufficiency.IsStep5Equiv` and `thm_3_1_equiv_spec` (Appendix A, Part II, Step 5).
* The reverse direction on `ℰ` (Definition 3.1 is directional): `thm_3_1_equiv_rev`,
  `thm_3_1_equiv_simplex_rev`.
* Step 0 ("Degenerate agents"): `Sufficiency.step0_velocity_vanishes`,
  `Sufficiency.step0_flow_indiffA`, `Sufficiency.step0_flow_indiffB`,
  `Sufficiency.step0_both_indifferent`, `Sufficiency.step0_restLines_A`,
  `Sufficiency.step0_restLines_B`, `Sufficiency.step0_not_fixed_A`,
  `Sufficiency.step0_not_fixed_B`, the paper's translation `Sufficiency.step0_speedRatio`,
  `Sufficiency.step0_translation_A`, `Sufficiency.step0_translation_B`, the example
  `Sufficiency.step0Example`
  (`Sufficiency.step0Example_not_fixed`, `Sufficiency.step0_distinct_restLines_not_skew`), and
  the opposite case `Sufficiency.step0Game_identity` (the rest lines coincide and `h = id`
  works).
* The flows exist, are unique and are continuous in both models (footnote 7 to Section 3.2):
  `Game.existsUnique_simplexFlow_log`, `Game.existsUnique_simplexFlow_lin`,
  `Game.continuous_simplexFlow_log`, `Game.continuous_simplexFlow_lin` (the statements in log-odds
  coordinates are in `Flow.lean`).
* Glue for Theorem 3.1: `thm_3_1_of_necessity`, `thm_3_1_simplex_of_necessity`,
  `thm_3_1_rev_of_necessity`, `thm_3_1_simplex_rev_of_necessity`. They carry the necessity
  direction as an explicit hypothesis.
* Sanity of the encoding: `Sufficiency.exists_game_E_flows_ne` (a game of `ℰ` whose two flows
  differ), `Sufficiency.stagHunt_not_identity` (for the Stag Hunt `(5, 0, 3, 3)` no
  equivalence has `h = id`), `Sufficiency.corollary_3_1_restPoint` (Corollary 3.1, "The
  interior saddle is preserved").

On Step 0 of Appendix A, Part II.

* The closing parenthetical of Step 0, "A homeomorphism of the frozen coordinate that merely
  carries one rest line to the other is not enough", is illustrated by
  `OrbitEquivalence.step0_cube_not_skew` (coincident rest lines) and
  `Sufficiency.step0_distinct_restLines_not_skew` (distinct rest lines): for such a map there
  may be no equivalence at all whose homeomorphism has it as first component. The paper's
  translation works (`Sufficiency.step0_translation_A`), and so does the energy-matching map
  used in `thm_3_1_equiv`.
* "The rest lines `{v = c_Log}` and `{v = c_Lin}` sit at different values of the frozen
  coordinate unless the opponent has `Δ₀ = -Δ₁`": `Sufficiency.step0_restLines_A`; when they
  differ no equivalence fixes the frozen coordinate pointwise (`Sufficiency.step0_not_fixed_A`);
  for `Δ₀ = -Δ₁` they coincide and an equivalence with `h = id` exists
  (`Sufficiency.step0Game_identity`).
-/

open Set Filter Topology

namespace DominanceInversion

namespace Sufficiency

/-! ## One agent: the energy match -/

/-- **The energy match of one agent of `ℰ`.** Every agent that fails `𝒫_i` (eq. (8)) has an
increasing homeomorphism `α` of `ℝ` and a continuous rate `r`, bounded below by a positive
constant, with `α' = r` everywhere and `v̇_Log = r · v̇_Lin ∘ α`. For `Δ₀Δ₁ < 0` these are the
energy-matching map and the speed ratio of Appendix A, Part II, Step 5 (with all the properties
of `Energy.IsEnergyMatch`); for a fully indifferent agent (`Δ₀ = Δ₁ = 0`, Step 0) they are the
identity and `r = 1`. -/
theorem exists_agentMatch (a : Payoffs) (h : ¬ a.CondP) :
    ∃ (α : ℝ ≃o ℝ) (r : ℝ → ℝ), Continuous r ∧ (∃ c > 0, ∀ v, c ≤ r v) ∧
      (∀ v, HasDerivAt α (r v) v) ∧ (∀ v, vLog a.Δ₀ a.Δ₁ v = r v * vLin a.Δ₀ a.Δ₁ (α v)) ∧
      (a.Δ₀ * a.Δ₁ < 0 → ∃ cLog cLin, Energy.IsEnergyMatch a.Δ₀ a.Δ₁ α r cLog cLin) ∧
      (a.Δ₀ = 0 ∧ a.Δ₁ = 0 → α = OrderIso.refl ℝ ∧ ∀ v, r v = 1) := by
  rcases Characterisation.trichotomy a.Δ₀ a.Δ₁ with hp | hn | ⟨e0, e1⟩
  · exact absurd hp h
  · obtain ⟨α, r, cLog, cLin, hm⟩ := Energy.exists_isEnergyMatch hn
    refine ⟨α, r, hm.continuous, hm.lower, hm.hasDerivAt, hm.velocity,
      fun _ => ⟨cLog, cLin, hm⟩, ?_⟩
    rintro ⟨e0, -⟩
    rw [e0, zero_mul] at hn
    exact absurd hn (lt_irrefl 0)
  · refine ⟨OrderIso.refl ℝ, fun _ => 1, continuous_const, ⟨1, one_pos, fun _ => le_rfl⟩,
      fun v => hasDerivAt_id v, fun v => ?_, fun hn => ?_, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    · simp [vLog, vLin, e0, e1]
    · rw [e0, zero_mul] at hn
      exact absurd hn (lt_irrefl 0)

/-- **Every agent that fails `𝒫_i` has an energy match** (the interface of
`exists_energyMatch` of `Energy.lean`, extended from `Δ₀Δ₁ < 0` to all of `¬ 𝒫_i`, i.e. with
the fully indifferent agents of Step 0 included). -/
theorem exists_energyMatch_of_not_condP (a : Payoffs) (h : ¬ a.CondP) :
    ∃ (α : ℝ ≃o ℝ) (r : ℝ → ℝ), Continuous r ∧ (∃ c > 0, ∀ v, c ≤ r v) ∧
      (∀ v, HasDerivAt α (r v) v) ∧ ∀ v, vLog a.Δ₀ a.Δ₁ v = r v * vLin a.Δ₀ a.Δ₁ (α v) := by
  obtain ⟨α, r, h1, h2, h3, h4, -, -⟩ := exists_agentMatch a h
  exact ⟨α, r, h1, h2, h3, h4⟩

/-- A positive rate matches the zeros: `v̇_Log(w) = 0 ↔ v̇_Lin(α(w)) = 0`. -/
lemma zero_iff_of_velocity {f g : ℝ → ℝ} {α : ℝ → ℝ} {r : ℝ → ℝ} (hr : ∃ c > 0, ∀ v, c ≤ r v)
    (hv : ∀ v, f v = r v * g (α v)) (v : ℝ) : f v = 0 ↔ g (α v) = 0 := by
  obtain ⟨c, hc, hcr⟩ := hr
  rw [hv v, mul_eq_zero, or_iff_right (hc.trans_le (hcr v)).ne']

/-- Off the nullcline the rate is the paper's speed ratio `|v̇_Log(w)| / |v̇_Lin(α(w))|`. -/
lemma ratio_of_velocity {f g : ℝ → ℝ} {α : ℝ → ℝ} {r : ℝ → ℝ} (hr : ∃ c > 0, ∀ v, c ≤ r v)
    (hv : ∀ v, f v = r v * g (α v)) (v : ℝ) (hf : f v ≠ 0) : r v = |f v| / |g (α v)| := by
  obtain ⟨c, hc, hcr⟩ := hr
  have hpos : 0 < r v := hc.trans_le (hcr v)
  have hg : g (α v) ≠ 0 := fun h0 => hf (by rw [hv v, h0, mul_zero])
  rw [hv v, abs_mul, abs_of_pos hpos, mul_div_assoc, div_self (abs_ne_zero.2 hg), mul_one]

/-! ## Rest points under an equivalence of Definition 3.1 -/

/-- In an equivalence of Definition 3.1 (for any state space and compactification), `z` is a
rest point of `φ` iff `h(z)` is a rest point of `ψ`. This is the orbit clause
`h(𝒪(z, φ)) = 𝒪(h(z), ψ)` applied to a one-point orbit; no property of flows is needed. -/
theorem rest_iff_rest {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]
    {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X} (E : VertexPreservingEquiv emb V φ ψ)
    (z : X) : (∀ t, φ z t = z) ↔ ∀ s, ψ (E.h z) s = E.h z := by
  have key := E.orbit_eq z
  constructor
  · intro hz s
    have hmem : ψ (E.h z) s ∈ Set.range (ψ (E.h z)) := ⟨s, rfl⟩
    rw [← key] at hmem
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hmem
    rw [← ht, hz]
  · intro hz t
    have hmem : E.h (φ z t) ∈ E.h '' Set.range (φ z) := ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [key] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact E.h.injective (by rw [← hs, hz])

/-- The image of a zero set under a homeomorphism that matches the zeros. -/
lemma image_zeroSet {X Y : ℝ × ℝ → ℝ × ℝ} (h : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (hXY : ∀ z, X z = 0 ↔ Y (h z) = 0) : h '' {z | X z = 0} = {z | Y z = 0} := by
  ext y
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hXY z).1 hz
  · intro hy
    exact ⟨h.symm y, (hXY _).2 (by rwa [h.apply_symm_apply]), h.apply_symm_apply y⟩

/-- "sending equilibrium to equilibrium" (Appendix A, Part II, Step 5), for EVERY equivalence of
Definition 3.1 in log-odds coordinates (any compactification and vertex set): `h` maps the set
of rest points of `𝒳_Log` onto the set of rest points of `𝒳_Lin`. -/
theorem image_restSet (G : Game) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin)
    {Xbar : Type*} [TopologicalSpace Xbar] {emb : ℝ × ℝ → Xbar} {V : Set Xbar}
    (E : VertexPreservingEquiv emb V φLog φLin) :
    E.h '' {z | G.fieldLog z = 0} = {z | G.fieldLin z = 0} :=
  image_zeroSet E.h fun z => by
    rw [← hLog.rest_iff G.lipschitzWith_fieldLog, ← hLin.rest_iff G.lipschitzWith_fieldLin,
      rest_iff_rest E z]

/-! ## The equivalence of Step 5 and what is proved about it

Appendix A, Part II, Step 5 ("Explicit Vertex-Fixing Equivalence"), sentence by sentence, and
where each claim is in the formalisation (`E` the equivalence of `thm_3_1_equiv_spec`).

* "we construct the homeomorphism directly, quadrant by quadrant, in energy coordinates";
  "Define `h` on each closed quadrant as the energy-coordinate transport
  `h ≜ (p_Lin, q_Lin)⁻¹ ∘ (p_Log, q_Log)`, matching quadrants by their sign pattern": here `h` is
  defined globally as the product `h(v, w) = (α_B(v), α_A(w))` of the two energy matchings
  (`IsStep5Equiv.h_apply`). For an agent with `Δ₀Δ₁ < 0` the matching `α` satisfies
  `Energy.IsEnergyMatch` (`IsStep5Equiv.energy_A`, `energy_B`): its fields `level` and `unique`
  say that `α(w)` is the unique point on the matching side of `w*_Lin` with the same energy
  offset, i.e. on each quadrant `h` IS the paper's transport. The quadrant-by-quadrant
  construction itself, and the claim that `(v, w) ↦ (p, q)` maps each closed quadrant
  homeomorphically onto `[0, ∞)²`, are not restated here (the energy coordinates are in
  `Energy.lean`, `absEnergy_props_log`, `absEnergy_props_lin`).
* "so `h` is a homeomorphism of [`ℝ²`] sending equilibrium to equilibrium": `E.h` is a
  homeomorphism (a field of Definition 3.1); `IsStep5Equiv.image_rest` (the set of rest points of
  `𝒳_Log` onto that of `𝒳_Lin`; for fully indifferent agents these sets are lines or the whole
  plane). For any equivalence at all this is `image_restSet`.
* "It maps orbits onto orbits": the orbit clause of Definition 3.1. "in energy coordinates the
  conserved quantity reads, up to an overall sign, `H - H* = q + p` [...] each log-linear level
  curve is carried onto the linear level curve of the same energy offset, component by
  component": component by component
  this is `Energy.IsEnergyMatch.level` (`energy_A`, `energy_B`), and for the joint energy
  `Energy.exists_energyHomeomorph`. NOT proved: "Orbits coincide with these level curves" (Step 4)
  and "separatrices map to separatrices". They are not used: the orbit clause follows from the
  conjugacy and the ontoness of `τ(z, ·)`.
* "Time orientation is preserved because within each quadrant the signs of `(v̇, ẇ)` [...] agree
  between the two models": `velocity_A`, `velocity_B` with positive rates (so the signs agree,
  `Energy.IsEnergyMatch.pos_iff`), and `τ(z, ·)` strictly increasing.
* "the ratio of the two speeds at corresponding points [...] factorises as
  `R(v, w) = R_B(v) R_A(w)` with `R_A(w) = |g_A'(w)| / |h_A'(w̃(w))|`": `ratio_A`, `ratio_B` (off
  the nullcline) and the integrand of `τ_eq`. "Each factor extends to a continuous strictly
  positive function on all of `ℝ`": `continuous_rA`, `lower_rA` (bounded below by a positive
  constant, which is more). "with ratio tending to `√(|g_A''(w*_Log)|/|h_A''(w*_Lin)|)`":
  `Energy.IsEnergyMatch.tendsto` and `ratio_zero` (`energy_A`).
* "Setting `τ(z, t) = ∫₀ᵗ R(φ_Log(z, s)) ds` then gives a jointly continuous function, strictly
  increasing in `t` with `τ(z, 0) = 0`, and `h(φ_Log(z, t)) = φ_Lin(h(z), τ(z, t))`": `τ_eq`,
  `hasDerivAt_τ`, and the fields `τ_continuous`, `τ_strictMono`, `τ_zero`, `conj` of Definition
  3.1. The proof is not the paper's ("both sides [...] traverse the same `(p, q)`-path at equal
  speeds") but `h_* 𝒳_Log = R · 𝒳_Lin ∘ h` and uniqueness of solutions (`OrbitEquivalence.lean`).
  Also proved, not stated in the paper: every `τ(z, ·)` is onto `ℝ` (`τ_surjective`).
* "coercivity extends each coordinate map to a homeomorphism of the compactified quadrant
  `[0, ∞]²`, so `h` extends continuously to `h̄ : 𝓜̄ → 𝓜̄`, carrying each boundary face onto
  itself and fixing every vertex": `hbar_apply` (the product of the extensions of `α_B`, `α_A` to
  `[-∞, ∞]` fixing `±∞`), `hbar_homeomorph` (`h̄` is a homeomorphism of `[-∞, ∞]²`),
  `face_fst_top`, ..., `face_snd_bot`, and the field `hbar_vertex`. The extension comes from `α`
  being an order isomorphism, not from coercivity.
* "This gives the vertex-preserving topological equivalence required by Definition 3.1":
  `thm_3_1_equiv`. "Together with Step 0, this completes the proof": Step 0 is covered by the same
  construction (`indiff_A`, `indiff_B`).
* NOT proved anywhere in the formalisation (none of it is used by the proof of Theorem 3.1; see
  also the header of `Energy.lean`):
  - Step 4: "the flow is a global centre with no limit cycles";
  - Step 4: "every level set above the minimum is a simple closed convex curve encircling it"
    (proved instead: strict convexity, coercivity, unique minimum, compact convex sublevel sets,
    `Energy.centre_case`);
  - Step 4: the four separatrix branches as curves and as orbits, and their corners (proved
    instead: "exactly two points, one on each side of `w*`", `Energy.saddle_case`);
  - Step 4: the centre and saddle structure of the linear model as orbit structures, and "the
    same computation for `h_A`, `h_B` assigns the linear separatrices to the same four corners"
    (only the energy statements `Energy.centre_case_lin`, `Energy.saddle_case_lin`);
  - Step 4: "Orbits coincide with these level curves" (only "orbit ⊆ level set", by
    conservation, `Energy.conserved_fieldLog`, `Energy.conserved_fieldLin`);
  - Step 5: "`(v, w) ↦ (p, q)` restricts to a homeomorphism from each closed quadrant ... onto
    `[0, ∞)²`" (only the one-variable properties, `Energy.absEnergy_props_log`,
    `Energy.absEnergy_props_lin`);
  - Step 5: "in particular, separatrices map to separatrices". -/

/-- What is proved about the equivalence `E` built for a game `G` of `ℰ` (Appendix A, Part II,
Step 5): `α_A`, `α_B` are the energy matchings of agents A and B (acting on `w` and on `v`
respectively, as `v̇` depends on `w` and `ẇ` on `v`), `r_A = α_A'`, `r_B = α_B'` the speed
ratios. -/
structure IsStep5Equiv (G : Game) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (E : VertexPreservingEquiv cemb corners φLog φLin) (αA αB : ℝ ≃o ℝ) (rA rB : ℝ → ℝ) :
    Prop where
  /-- `R_A` is continuous on all of `ℝ`. -/
  continuous_rA : Continuous rA
  /-- `R_B` is continuous on all of `ℝ`. -/
  continuous_rB : Continuous rB
  /-- `R_A` is bounded below by a positive constant. -/
  lower_rA : ∃ c > 0, ∀ w, c ≤ rA w
  /-- `R_B` is bounded below by a positive constant. -/
  lower_rB : ∃ c > 0, ∀ v, c ≤ rB v
  /-- `α_A' = R_A` everywhere. -/
  hasDerivAt_αA : ∀ w, HasDerivAt αA (rA w) w
  /-- `α_B' = R_B` everywhere. -/
  hasDerivAt_αB : ∀ v, HasDerivAt αB (rB v) v
  /-- Agent A's velocities are matched: `v̇_Log(w) = R_A(w) v̇_Lin(α_A(w))`. -/
  velocity_A : ∀ w, vLog G.A.Δ₀ G.A.Δ₁ w = rA w * vLin G.A.Δ₀ G.A.Δ₁ (αA w)
  /-- Agent B's velocities are matched: `ẇ_Log(v) = R_B(v) ẇ_Lin(α_B(v))`. -/
  velocity_B : ∀ v, vLog G.B.Δ₀ G.B.Δ₁ v = rB v * vLin G.B.Δ₀ G.B.Δ₁ (αB v)
  /-- Off the nullcline, `R_A(w) = |g_A'(w)| / |h_A'(w̃(w))|`. -/
  ratio_A : ∀ w, vLog G.A.Δ₀ G.A.Δ₁ w ≠ 0 →
    rA w = |vLog G.A.Δ₀ G.A.Δ₁ w| / |vLin G.A.Δ₀ G.A.Δ₁ (αA w)|
  /-- Off the nullcline, `R_B(v) = |g_B'(v)| / |h_B'(ṽ(v))|`. -/
  ratio_B : ∀ v, vLog G.B.Δ₀ G.B.Δ₁ v ≠ 0 →
    rB v = |vLog G.B.Δ₀ G.B.Δ₁ v| / |vLin G.B.Δ₀ G.B.Δ₁ (αB v)|
  /-- For `Δ₀ᴬΔ₁ᴬ < 0`, `α_A` is the energy-matching map of Step 5. -/
  energy_A : G.A.Δ₀ * G.A.Δ₁ < 0 → ∃ cLog cLin, Energy.IsEnergyMatch G.A.Δ₀ G.A.Δ₁ αA rA cLog cLin
  /-- For `Δ₀ᴮΔ₁ᴮ < 0`, `α_B` is the energy-matching map of Step 5. -/
  energy_B : G.B.Δ₀ * G.B.Δ₁ < 0 → ∃ cLog cLin, Energy.IsEnergyMatch G.B.Δ₀ G.B.Δ₁ αB rB cLog cLin
  /-- For a fully indifferent agent A (Step 0), `α_A = id` and `R_A = 1`. -/
  indiff_A : G.A.Δ₀ = 0 ∧ G.A.Δ₁ = 0 → αA = OrderIso.refl ℝ ∧ ∀ w, rA w = 1
  /-- For a fully indifferent agent B (Step 0), `α_B = id` and `R_B = 1`. -/
  indiff_B : G.B.Δ₀ = 0 ∧ G.B.Δ₁ = 0 → αB = OrderIso.refl ℝ ∧ ∀ v, rB v = 1
  /-- `h` is the product map `(v, w) ↦ (α_B(v), α_A(w))`. -/
  h_apply : ∀ z, E.h z = (αB z.1, αA z.2)
  /-- "sending equilibrium to equilibrium". -/
  image_rest : E.h '' {z | G.fieldLog z = 0} = {z | G.fieldLin z = 0}
  /-- `τ(z, t) = ∫₀ᵗ R(φ_Log(z, s)) ds`, `R(v, w) = R_B(v) R_A(w)`. -/
  τ_eq : ∀ z t, E.τ z t = ∫ s in (0:ℝ)..t, rA (φLog z s).2 * rB (φLog z s).1
  /-- `∂τ/∂t = R(φ_Log(z, t))`. -/
  hasDerivAt_τ : ∀ z t, HasDerivAt (E.τ z) (rA (φLog z t).2 * rB (φLog z t).1) t
  /-- Every `τ(z, ·)` is onto `ℝ`. -/
  τ_surjective : ∀ z, Function.Surjective (E.τ z)
  /-- `h̄(p, q) = (ᾱ_B(p), ᾱ_A(q))`, with `ᾱ` the extension of `α` to `[-∞, ∞]` fixing `±∞`. -/
  hbar_apply : ∀ p, E.hbar p =
    (OrbitEquivalence.extendEReal αB p.1, OrbitEquivalence.extendEReal αA p.2)
  /-- `h̄` is a homeomorphism of `[-∞, ∞]²`. -/
  hbar_homeomorph : ∃ H : (EReal × EReal) ≃ₜ (EReal × EReal), ⇑H = E.hbar
  /-- `h̄` carries the face `{v = +∞}` onto itself. -/
  face_fst_top : E.hbar '' {p | p.1 = ⊤} = {p | p.1 = ⊤}
  /-- `h̄` carries the face `{v = -∞}` onto itself. -/
  face_fst_bot : E.hbar '' {p | p.1 = ⊥} = {p | p.1 = ⊥}
  /-- `h̄` carries the face `{w = +∞}` onto itself. -/
  face_snd_top : E.hbar '' {p | p.2 = ⊤} = {p | p.2 = ⊤}
  /-- `h̄` carries the face `{w = -∞}` onto itself. -/
  face_snd_bot : E.hbar '' {p | p.2 = ⊥} = {p | p.2 = ⊥}

/-- `h̄` is injective. -/
theorem IsStep5Equiv.hbar_injective {G : Game} {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    {E : VertexPreservingEquiv cemb corners φLog φLin} {αA αB : ℝ ≃o ℝ} {rA rB : ℝ → ℝ}
    (hE : IsStep5Equiv G E αA αB rA rB) : Function.Injective E.hbar := by
  obtain ⟨H, hH⟩ := hE.hbar_homeomorph
  rw [← hH]
  exact H.injective

end Sufficiency

open Sufficiency

/-! ## Theorem 3.1, the direction `ℰ` ⇒ equivalent -/

/-! DEVIATION: (Step 0 of Appendix A, Part II, fully indifferent agents) the paper's Step 0
uses the translation `h(v, w) = (v + c_Lin - c_Log, w)` of the frozen coordinate, with
`τ(z, t) = R(v) t` for the speed ratio `R`, which "extends to a continuous, strictly positive
function on `ℝ`". Here no separate construction is used: if agent A is fully indifferent its
coordinate `v` is frozen, and `h(v, w) = (α_B(v), w)`, i.e. the identity in the moving
coordinate `w` and in the frozen coordinate the energy-matching map `α_B` of the opponent in
place of the translation. It carries the opponent's log-linear rest line `{v = c_Log}` to its
linear one `{v = c_Lin}` and is differentiable with `α_B' = r_B` continuous and positive, so its
speed ratio has the property that Step 0 checks for the translation
(`OrbitEquivalence.exists_prod_equiv_indiffA_iff`; symmetrically for B). This is a different
proof of the same statement, not a change of the statement. The paper's construction with the
translation is proved separately (`Sufficiency.step0_translation_A`,
`Sufficiency.step0_translation_B`). -/

/-- **Theorem 3.1, sufficiency (`ℰ` ⇒ topologically equivalent), log-odds model.** "The
log-linear flow of a `2 × 2` bimatrix game is not topologically equivalent to its linear flow,
in the vertex-preserving sense of Definition 3.1, if and only if at least one agent satisfies
the one-dimensional non-equivalence condition `𝒫_i` [...] and its complement,
`ℰ = ℝ^{4×2} \ 𝒟`,
containing topologically equivalent flows." Appendix A, Part II: "on the complement `ℰ`,
boundary sign agreement dictates identical global phase portraits."

For every game of `ℰ` (no agent satisfies `𝒫_i`) and all phase flows `φ_Log`, `φ_Lin` of the two
fields in log-odds coordinates (they exist and are unique, `Game.existsUnique_phaseFlow_log`,
`Game.existsUnique_phaseFlow_lin`), the log-linear flow is topologically equivalent to the
linear flow in the sense of Definition 3.1, with `[-∞, ∞]²` as `𝓜̄` and its four corners as the
pure-strategy vertices (the same as Definition 3.1 on `𝓜`, `thm_3_1_equiv_simplex`). No
hypothesis beyond `¬ G.InD`.

The proof is shorter than the paper's: `h(v, w) = (α_B(v), α_A(w))` is the product of the two
energy matchings (`Sufficiency.exists_energyMatch_of_not_condP`), and
`OrbitEquivalence.topEquiv_of_match` builds `τ` and `h̄` (see `thm_3_1_equiv_spec`).

The treatment of Step 0 differs from the paper's: see the DEVIATION note above. -/
theorem thm_3_1_equiv (G : Game) (hG : ¬ G.InD) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    TopologicallyEquivalent cemb corners φLog φLin := by
  obtain ⟨αA, rA, hrA, hlA, hdA, hvA⟩ :=
    exists_energyMatch_of_not_condP G.A fun h => hG (Or.inl h)
  obtain ⟨αB, rB, hrB, hlB, hdB, hvB⟩ :=
    exists_energyMatch_of_not_condP G.B fun h => hG (Or.inr h)
  exact topEquiv_of_match (a₁ := vLog G.A.Δ₀ G.A.Δ₁) (b₁ := vLog G.B.Δ₀ G.B.Δ₁)
    (a₂ := vLin G.A.Δ₀ G.A.Δ₁) (b₂ := vLin G.B.Δ₀ G.B.Δ₁) G.lipschitzWith_fieldLin hLog hLin
    (hLog.continuous G.lipschitzWith_fieldLog) αB αA rA rB hrA hrB hlA hlB hdB hdA hvA hvB

/-- **Theorem 3.1, sufficiency, with the equivalence described (Appendix A, Part II, Step 5).**
For every game of `ℰ` and all phase flows there is an equivalence `E` in the sense of
Definition 3.1 with all the properties of `Sufficiency.IsStep5Equiv`: "`h` is a homeomorphism
of [`ℝ²`] sending equilibrium to equilibrium" (a product map `(v, w) ↦ (α_B(v), α_A(w))`
that maps the rest points of `𝒳_Log` onto those of `𝒳_Lin`); "`τ(z, t) = ∫₀ᵗ R(φ_Log(z, s)) ds`"
with "`R(v, w) = R_B(v) R_A(w)`", each factor continuous and bounded below by a positive constant;
every `τ(z, ·)` onto `ℝ`; "`h` extends continuously to `h̄`, carrying each boundary face onto
itself and fixing every vertex", `h̄` a homeomorphism of `[-∞, ∞]²`. The correspondence with the
sentences of Step 5 is in the section docstring above `Sufficiency.IsStep5Equiv`. -/
theorem thm_3_1_equiv_spec (G : Game) (hG : ¬ G.InD) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ∃ (E : VertexPreservingEquiv cemb corners φLog φLin) (αA αB : ℝ ≃o ℝ) (rA rB : ℝ → ℝ),
      IsStep5Equiv G E αA αB rA rB := by
  obtain ⟨αA, rA, hrA, hlA, hdA, hvA, heA, hiA⟩ := exists_agentMatch G.A fun h => hG (Or.inl h)
  obtain ⟨αB, rB, hrB, hlB, hdB, hvB, heB, hiB⟩ := exists_agentMatch G.B fun h => hG (Or.inr h)
  have hL : LipschitzWith _ (decoupled (vLin G.A.Δ₀ G.A.Δ₁) (vLin G.B.Δ₀ G.B.Δ₁)) :=
    G.lipschitzWith_fieldLin
  have h₁ : IsPhaseFlow (decoupled (vLog G.A.Δ₀ G.A.Δ₁) (vLog G.B.Δ₀ G.B.Δ₁)) φLog := hLog
  have h₂ : IsPhaseFlow (decoupled (vLin G.A.Δ₀ G.A.Δ₁) (vLin G.B.Δ₀ G.B.Δ₁)) φLin := hLin
  have hc : Continuous (Function.uncurry φLog) := hLog.continuous G.lipschitzWith_fieldLog
  obtain ⟨hh, hτ, hτd, hτs, hbar, f1, f2, f3, f4⟩ := OrbitEquivalence.matchEquiv_spec hL h₁ h₂
    hc αB αA rA rB hrA hrB hlA hlB hdB hdA hvA hvB
  refine ⟨OrbitEquivalence.matchEquiv hL h₁ h₂ hc αB αA rA rB hrA hrB hlA hlB hdB hdA hvA hvB,
    αA, αB, rA, rB,
    { continuous_rA := hrA
      continuous_rB := hrB
      lower_rA := hlA
      lower_rB := hlB
      hasDerivAt_αA := hdA
      hasDerivAt_αB := hdB
      velocity_A := hvA
      velocity_B := hvB
      ratio_A := ratio_of_velocity hlA hvA
      ratio_B := ratio_of_velocity hlB hvB
      energy_A := heA
      energy_B := heB
      indiff_A := hiA
      indiff_B := hiB
      h_apply := hh
      image_rest := image_restSet G hLog hLin _
      τ_eq := hτ
      hasDerivAt_τ := hτd
      τ_surjective := hτs
      hbar_apply := hbar
      hbar_homeomorph := ⟨OrbitEquivalence.hbarHomeo αB αA, funext fun p => (hbar p).symm⟩
      face_fst_top := f1
      face_fst_bot := f2
      face_snd_top := f3
      face_snd_bot := f4 }⟩

/-! ## The reverse direction on `ℰ`

Definition 3.1 defines "`(𝓜, 𝒳_Log)` is topologically equivalent to `(𝓜, 𝒳_Lin)`"; it is
directional and not symmetric in general (`Symmetry.definition_3_1_not_symmetric`), because `h̄`
need only be continuous. For the equivalence of Step 5, `h̄` is a homeomorphism of `[-∞, ∞]²`
and every `τ(z, ·)` is onto `ℝ`, so it can be inverted
(`Symmetry.topologicallyEquivalent_symm_of_injective`). -/

/-- **Theorem 3.1, sufficiency, in the reverse direction.** On `ℰ` the linear flow is also
topologically equivalent to the log-linear flow in the sense of Definition 3.1 (with the roles of
`φ_Log` and `φ_Lin` exchanged). The paper states only the direction Log to Lin. -/
theorem thm_3_1_equiv_rev (G : Game) (hG : ¬ G.InD) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    TopologicallyEquivalent cemb corners φLin φLog := by
  obtain ⟨E, αA, αB, rA, rB, hE⟩ := thm_3_1_equiv_spec G hG φLog φLin hLog hLin
  exact Symmetry.topologicallyEquivalent_symm_of_injective E Transfer.denseRange_cemb
    hE.hbar_injective hE.τ_surjective

/-! ## The model as printed: flows on `𝓜 = 𝓢°₂ × 𝓢°₂` -/

/-- **Theorem 3.1, sufficiency, on `𝓜` as printed.** "Let `𝓜 = 𝓢°ₙ × 𝓢°ₘ` define the open
joint strategy manifold [...] Consider the continuous phase flows `φ_Lin : 𝓜 × ℝ → 𝓜` and
`φ_Log : 𝓜 × ℝ → 𝓜`" (Section 3.2), and Theorem 3.1: `ℰ` contains "topologically equivalent
flows". For every game of `ℰ` and all phase flows `φ_Log`, `φ_Lin` on `𝓜` of the coupled
replicator dynamics eq. (3) with log-linear fitness eq. (5), resp. linear fitness eq. (4)
(they exist and are unique, `Game.existsUnique_simplexFlow_log`,
`Game.existsUnique_simplexFlow_lin`), the log-linear flow is topologically equivalent to the
linear flow in the sense of Definition 3.1, with closure `𝓜̄ = 𝓢₂ × 𝓢₂` and the pure-strategy
vertices. No hypothesis beyond `¬ G.InD`. -/
theorem thm_3_1_equiv_simplex (G : Game) (hG : ¬ G.InD)
    (φLog φLin : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2))
    (hLog : IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x)
      φLog)
    (hLin : IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x)
      φLin) :
    TopologicallyEquivalent jointIncl pureProfiles φLog φLin :=
  (topEquiv_simplex_iff φLog φLin).2 (thm_3_1_equiv G hG _ _
    ((isSimplexFlow_log_iff G φLog).1 hLog) ((isSimplexFlow_lin_iff G φLin).1 hLin))

/-- **Theorem 3.1, sufficiency, on `𝓜`, in the reverse direction**: on `ℰ` the linear flow on
`𝓜` is also equivalent to the log-linear flow in the sense of Definition 3.1. -/
theorem thm_3_1_equiv_simplex_rev (G : Game) (hG : ¬ G.InD)
    (φLog φLin : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2))
    (hLog : IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x)
      φLog)
    (hLin : IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x)
      φLin) :
    TopologicallyEquivalent jointIncl pureProfiles φLin φLog :=
  (topEquiv_simplex_iff φLin φLog).2 (thm_3_1_equiv_rev G hG _ _
    ((isSimplexFlow_log_iff G φLog).1 hLog) ((isSimplexFlow_lin_iff G φLin).1 hLin))

/-! ## The flows on `𝓜` exist, are unique and continuous (footnote 7 to Section 3.2) -/

/-- **Footnote 7 to Section 3.2, log-linear model on `𝓜`.** "The phase flow `φ : 𝓜 × ℝ → 𝓜`
represents the global integration of the vector field `𝒳`. [...] Both flows are complete
(defined for all times) on the interior". For every `2 × 2` game the coupled replicator
dynamics eq. (3) with log-linear fitness eq. (5) has exactly one phase flow on `𝓜`. -/
theorem Game.existsUnique_simplexFlow_log (G : Game) :
    ∃! φ, IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x) φ :=
  Transfer.existsUnique_simplexFlow_log G G.existsUnique_phaseFlow_log

/-- **Footnote 7 to Section 3.2, linear model on `𝓜`.** For every `2 × 2` game the coupled
replicator dynamics eq. (3) with linear fitness eq. (4) has exactly one phase flow on `𝓜`. -/
theorem Game.existsUnique_simplexFlow_lin (G : Game) :
    ∃! φ, IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x) φ :=
  Transfer.existsUnique_simplexFlow_lin G G.existsUnique_phaseFlow_lin

namespace Sufficiency

/-- A map `𝓜 × ℝ → 𝓜` whose conjugate in log-odds coordinates is jointly continuous is jointly
continuous. -/
lemma continuous_of_toPlane
    {φ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)}
    (hc : Continuous (Function.uncurry (toPlane φ))) : Continuous (Function.uncurry φ) := by
  have e : Function.uncurry φ = fun p : JointInterior (Fin 2) (Fin 2) × ℝ =>
      logOddsHomeo.symm (Function.uncurry (toPlane φ) (logOddsHomeo p.1, p.2)) := by
    funext p
    simp [toPlane, Function.uncurry]
  rw [e]
  exact logOddsHomeo.symm.continuous.comp
    (hc.comp ((logOddsHomeo.continuous.comp continuous_fst).prodMk continuous_snd))

end Sufficiency

/-- **Section 3.2, "Consider the continuous phase flows `φ_Lin : 𝓜 × ℝ → 𝓜` and
`φ_Log : 𝓜 × ℝ → 𝓜`"**, log-linear model: the phase flow on `𝓜` is jointly continuous. -/
theorem Game.continuous_simplexFlow_log (G : Game)
    {φ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)}
    (h : IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x) φ) :
    Continuous (Function.uncurry φ) :=
  continuous_of_toPlane (((isSimplexFlow_log_iff G φ).1 h).continuous G.lipschitzWith_fieldLog)

/-- **Section 3.2, "Consider the continuous phase flows `φ_Lin : 𝓜 × ℝ → 𝓜` and
`φ_Log : 𝓜 × ℝ → 𝓜`"**, linear model: the phase flow on `𝓜` is jointly continuous. -/
theorem Game.continuous_simplexFlow_lin (G : Game)
    {φ : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)}
    (h : IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x) φ) :
    Continuous (Function.uncurry φ) :=
  continuous_of_toPlane (((isSimplexFlow_lin_iff G φ).1 h).continuous G.lipschitzWith_fieldLin)

/-! ## Theorem 3.1 from its necessity direction

The two directions of Theorem 3.1 assembled, with the necessity direction (`𝒟` ⇒
non-equivalent, Appendix A, Part I) as an explicit hypothesis `hnec`, to be discharged by the
files that prove it. -/

/-- **Theorem 3.1, log-odds model, given its necessity direction.** "The log-linear flow of a
`2 × 2` bimatrix game is not topologically equivalent to its linear flow, in the
vertex-preserving sense of Definition 3.1, if and only if at least one agent satisfies the
one-dimensional non-equivalence condition `𝒫_i`". The hypothesis `hnec` is the direction
`𝒟` ⇒ non-equivalent;
the direction `ℰ` ⇒ equivalent is `thm_3_1_equiv`. -/
theorem thm_3_1_of_necessity
    (hnec : ∀ G : Game, G.InD → ∀ φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ, IsPhaseFlow G.fieldLog φLog →
      IsPhaseFlow G.fieldLin φLin → ¬ TopologicallyEquivalent cemb corners φLog φLin)
    (G : Game) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ) (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLog φLin ↔ G.InD :=
  ⟨fun hne => Classical.byContradiction fun hG => hne (thm_3_1_equiv G hG φLog φLin hLog hLin),
    fun hD => hnec G hD φLog φLin hLog hLin⟩

/-- **Theorem 3.1 on `𝓜` as printed, given its necessity direction in the log-odds model.**
The hypothesis `hnec` is the direction `𝒟` ⇒ non-equivalent for flows in log-odds coordinates
(it transfers to `𝓜` by `topEquiv_simplex_iff`). -/
theorem thm_3_1_simplex_of_necessity
    (hnec : ∀ G : Game, G.InD → ∀ φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ, IsPhaseFlow G.fieldLog φLog →
      IsPhaseFlow G.fieldLin φLin → ¬ TopologicallyEquivalent cemb corners φLog φLin)
    (G : Game) (φLog φLin : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2))
    (hLog : IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x)
      φLog)
    (hLin : IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x)
      φLin) :
    ¬ TopologicallyEquivalent jointIncl pureProfiles φLog φLin ↔ G.InD := by
  rw [topEquiv_simplex_iff]
  exact thm_3_1_of_necessity hnec G _ _ ((isSimplexFlow_log_iff G φLog).1 hLog)
    ((isSimplexFlow_lin_iff G φLin).1 hLin)

/-- **Theorem 3.1 in the reverse direction of Definition 3.1, log-odds model, given its
necessity direction**: the linear flow is not equivalent to the log-linear flow iff the game is
in `𝒟`. The hypothesis `hnec_rev` is the direction `𝒟` ⇒ (Lin not equivalent to Log); the
direction `ℰ` ⇒ (Lin equivalent to Log) is `thm_3_1_equiv_rev`. -/
theorem thm_3_1_rev_of_necessity
    (hnec_rev : ∀ G : Game, G.InD → ∀ φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ,
      IsPhaseFlow G.fieldLog φLog → IsPhaseFlow G.fieldLin φLin →
        ¬ TopologicallyEquivalent cemb corners φLin φLog)
    (G : Game) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ) (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLin φLog ↔ G.InD :=
  ⟨fun hne => Classical.byContradiction fun hG =>
      hne (thm_3_1_equiv_rev G hG φLog φLin hLog hLin),
    fun hD => hnec_rev G hD φLog φLin hLog hLin⟩

/-- **Theorem 3.1 in the reverse direction of Definition 3.1, on `𝓜`, given its necessity
direction in the log-odds model.** -/
theorem thm_3_1_simplex_rev_of_necessity
    (hnec_rev : ∀ G : Game, G.InD → ∀ φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ,
      IsPhaseFlow G.fieldLog φLog → IsPhaseFlow G.fieldLin φLin →
        ¬ TopologicallyEquivalent cemb corners φLin φLog)
    (G : Game) (φLog φLin : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2))
    (hLog : IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x)
      φLog)
    (hLin : IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x)
      φLin) :
    ¬ TopologicallyEquivalent jointIncl pureProfiles φLin φLog ↔ G.InD := by
  rw [topEquiv_simplex_iff]
  exact thm_3_1_rev_of_necessity hnec_rev G _ _ ((isSimplexFlow_log_iff G φLog).1 hLog)
    ((isSimplexFlow_lin_iff G φLin).1 hLin)

namespace Sufficiency

/-! ## Step 0: degenerate agents (Appendix A, Part II)

"Step 0: Degenerate agents. If an agent is fully degenerate, its velocity vanishes identically
under both models, and the joint dynamics reduce to a family of one-dimensional flows in the
opponent's coordinate with the degenerate agent's coordinate constant. If the opponent is also
degenerate, both joint fields are identically zero and the flows are trivially equivalent.
Otherwise the opponent satisfies `Δ₀Δ₁ < 0`. Say Agent A is the degenerate one, so that `v̇ = 0`
and `ẇ = b(v)` under either model [...]. The rest lines `{v = c_Log}` and `{v = c_Lin}` sit at
different values of the frozen coordinate unless the opponent has `Δ₀ = -Δ₁` (Remark 3.2). Let
`h(v, w) = (v + c_Lin - c_Log, w)`. The ratio `R(v) = b_Log(v) / b_Lin(v + c_Lin - c_Log)` [...]
extends to a continuous, strictly positive function on `ℝ`. With `τ(z, t) = R(v) t`, each orbit
of the log-linear flow [...] is carried onto the corresponding orbit of the linear flow [...].
(A homeomorphism of the frozen coordinate that merely carries one rest line to the other is not
enough: `τ` is continuous only if this speed ratio stays bounded and positive across the rest
line.)"

The equivalence with the paper's translation is `step0_translation_A` (and
`step0_translation_B`), below; `thm_3_1_equiv` uses another map (see its DEVIATION note). This
section also proves the other sentences. "sit at different values of the frozen coordinate unless the opponent has
`Δ₀ = -Δ₁`": `step0_restLines_A`; when the lines differ the frozen coordinate cannot be fixed
pointwise (`step0_not_fixed_A`, example `step0Example`); when `Δ₀ = -Δ₁` they coincide and
`h = id` works (`step0Game_identity`). The closing parenthetical:
`step0_distinct_restLines_not_skew`. -/

/-- **Step 0**, "If an agent is fully degenerate, its velocity vanishes identically under both
models", with the converse: an agent's velocity vanishes identically under both models iff
`Δ₀ = Δ₁ = 0`. -/
theorem step0_velocity_vanishes (a : Payoffs) :
    (a.Δ₀ = 0 ∧ a.Δ₁ = 0) ↔ (∀ w, vLog a.Δ₀ a.Δ₁ w = 0) ∧ ∀ w, vLin a.Δ₀ a.Δ₁ w = 0 := by
  constructor
  · rintro ⟨e0, e1⟩
    exact ⟨fun w => by simp [vLog, e0, e1], fun w => by simp [vLin, e0, e1]⟩
  · rintro ⟨h, -⟩
    exact (Characterisation.zeroSet_vLog_eq_univ_iff a.Δ₀ a.Δ₁).1 (eq_univ_iff_forall.2 h)

lemma vLog_indiff {a : Payoffs} (h : a.Δ₀ = 0 ∧ a.Δ₁ = 0) : vLog a.Δ₀ a.Δ₁ = fun _ => 0 :=
  funext ((step0_velocity_vanishes a).1 h).1

lemma vLin_indiff {a : Payoffs} (h : a.Δ₀ = 0 ∧ a.Δ₁ = 0) : vLin a.Δ₀ a.Δ₁ = fun _ => 0 :=
  funext ((step0_velocity_vanishes a).1 h).2

/-- **Step 0, agent A fully indifferent**: "the joint dynamics reduce to a family of
one-dimensional flows in the opponent's coordinate with the degenerate agent's coordinate
constant". Agent A's coordinate `v` is frozen and `w` moves at the constant speed `ẇ(v)`:
`φ((v, w), t) = (v, w + ẇ(v) t)` in both models. -/
theorem step0_flow_indiffA (G : Game) (hA : G.A.Δ₀ = 0 ∧ G.A.Δ₁ = 0)
    {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ} (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) :
    (∀ z t, φLog z t = (z.1, z.2 + vLog G.B.Δ₀ G.B.Δ₁ z.1 * t)) ∧
      ∀ z t, φLin z t = (z.1, z.2 + vLin G.B.Δ₀ G.B.Δ₁ z.1 * t) := by
  have e1 : G.fieldLog = decoupled (fun _ => 0) (vLog G.B.Δ₀ G.B.Δ₁) := by
    rw [Game.fieldLog, vLog_indiff hA]
  have e2 : G.fieldLin = decoupled (fun _ => 0) (vLin G.B.Δ₀ G.B.Δ₁) := by
    rw [Game.fieldLin, vLin_indiff hA]
  rw [e1] at hLog
  rw [e2] at hLin
  exact ⟨OrbitEquivalence.isPhaseFlow_indiffA_iff.1 hLog,
    OrbitEquivalence.isPhaseFlow_indiffA_iff.1 hLin⟩

/-- **Step 0, agent B fully indifferent**: agent B's coordinate `w` is frozen and
`φ((v, w), t) = (v + v̇(w) t, w)` in both models. -/
theorem step0_flow_indiffB (G : Game) (hB : G.B.Δ₀ = 0 ∧ G.B.Δ₁ = 0)
    {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ} (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) :
    (∀ z t, φLog z t = (z.1 + vLog G.A.Δ₀ G.A.Δ₁ z.2 * t, z.2)) ∧
      ∀ z t, φLin z t = (z.1 + vLin G.A.Δ₀ G.A.Δ₁ z.2 * t, z.2) := by
  have e1 : G.fieldLog = decoupled (vLog G.A.Δ₀ G.A.Δ₁) (fun _ => 0) := by
    rw [Game.fieldLog, vLog_indiff hB]
  have e2 : G.fieldLin = decoupled (vLin G.A.Δ₀ G.A.Δ₁) (fun _ => 0) := by
    rw [Game.fieldLin, vLin_indiff hB]
  rw [e1] at hLog
  rw [e2] at hLin
  exact ⟨OrbitEquivalence.isPhaseFlow_indiffB_iff.1 hLog,
    OrbitEquivalence.isPhaseFlow_indiffB_iff.1 hLin⟩

/-- **Step 0, both agents fully indifferent**: "If the opponent is also degenerate, both joint
fields are identically zero and the flows are trivially equivalent": both fields vanish, and
there is an equivalence with `h = id`, `τ(z, t) = t`, `h̄ = id`. -/
theorem step0_both_indifferent (G : Game) (hA : G.A.Δ₀ = 0 ∧ G.A.Δ₁ = 0)
    (hB : G.B.Δ₀ = 0 ∧ G.B.Δ₁ = 0) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    G.fieldLog = 0 ∧ G.fieldLin = 0 ∧
      ∃ E : VertexPreservingEquiv cemb corners φLog φLin,
        (∀ z, E.h z = z) ∧ (∀ z t, E.τ z t = t) ∧ ∀ p, E.hbar p = p := by
  have h1 : G.fieldLog = 0 := by
    rw [Game.fieldLog, vLog_indiff hA, vLog_indiff hB]
    rfl
  have h2 : G.fieldLin = 0 := by
    rw [Game.fieldLin, vLin_indiff hA, vLin_indiff hB]
    rfl
  refine ⟨h1, h2, ?_⟩
  have e1 : ∀ z t, φLog z t = z := fun z =>
    (hLog.rest_iff G.lipschitzWith_fieldLog z).2 (by rw [h1]; rfl)
  have e2 : ∀ z t, φLin z t = z := fun z =>
    (hLin.rest_iff G.lipschitzWith_fieldLin z).2 (by rw [h2]; rfl)
  have e : φLin = φLog := funext fun z => funext fun t => (e2 z t).trans (e1 z t).symm
  subst e
  exact ⟨VertexPreservingEquiv.refl cemb corners _, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- **Step 0, agent A fully indifferent, agent B with `Δ₀ᴮΔ₁ᴮ < 0`: the rest lines.** The rest
points of each flow form a line `{v = const}` at a value of the frozen coordinate `v`:
`{v = v*_Log}` and `{v = v*_Lin}` (the paper's `c_Log`, `c_Lin`), where `v*_Log`, `v*_Lin` are
the zeros of agent B's two velocities. "The rest lines [...] sit at different values of the
frozen coordinate unless the opponent has `Δ₀ = -Δ₁` (Remark 3.2)": the lines coincide iff
`Δ₀ᴮ = -Δ₁ᴮ` (Remark 3.2's coincidence of nullclines, `Displacement.nullclines_coincide_iff`). -/
theorem step0_restLines_A (G : Game) (hA : G.A.Δ₀ = 0 ∧ G.A.Δ₁ = 0)
    (hB : G.B.Δ₀ * G.B.Δ₁ < 0) :
    ∃ vL vN : ℝ, (∀ z, G.fieldLog z = 0 ↔ z.1 = vL) ∧ (∀ z, G.fieldLin z = 0 ↔ z.1 = vN) ∧
      (vL = vN ↔ G.B.Δ₀ = -G.B.Δ₁) := by
  obtain ⟨vL, hL, uL⟩ := Characterisation.existsUnique_vLog_eq_zero hB
  obtain ⟨vN, hN, uN⟩ := Characterisation.existsUnique_vLin_eq_zero hB
  have hvA := (step0_velocity_vanishes G.A).1 hA
  refine ⟨vL, vN, fun z => ?_, fun z => ?_, ?_⟩
  · rw [Characterisation.fieldLog_eq_zero_iff, and_iff_right (hvA.1 z.2)]
    exact ⟨uL _, fun h => by rw [h]; exact hL⟩
  · rw [Characterisation.fieldLin_eq_zero_iff, and_iff_right (hvA.2 z.2)]
    exact ⟨uN _, fun h => by rw [h]; exact hN⟩
  · rw [← Displacement.nullclines_coincide_iff hB]
    constructor
    · rintro rfl
      exact ⟨vL, hN, hL⟩
    · rintro ⟨w, h1, h2⟩
      rw [← uL w h2, ← uN w h1]

/-- **Step 0, agent B fully indifferent, agent A with `Δ₀ᴬΔ₁ᴬ < 0`: the rest lines** `{w = w*_Log}`
and `{w = w*_Lin}` in the frozen coordinate `w`; they coincide iff `Δ₀ᴬ = -Δ₁ᴬ`. -/
theorem step0_restLines_B (G : Game) (hB : G.B.Δ₀ = 0 ∧ G.B.Δ₁ = 0)
    (hA : G.A.Δ₀ * G.A.Δ₁ < 0) :
    ∃ wL wN : ℝ, (∀ z, G.fieldLog z = 0 ↔ z.2 = wL) ∧ (∀ z, G.fieldLin z = 0 ↔ z.2 = wN) ∧
      (wL = wN ↔ G.A.Δ₀ = -G.A.Δ₁) := by
  obtain ⟨wL, hL, uL⟩ := Characterisation.existsUnique_vLog_eq_zero hA
  obtain ⟨wN, hN, uN⟩ := Characterisation.existsUnique_vLin_eq_zero hA
  have hvB := (step0_velocity_vanishes G.B).1 hB
  refine ⟨wL, wN, fun z => ?_, fun z => ?_, ?_⟩
  · rw [Characterisation.fieldLog_eq_zero_iff, and_iff_left (hvB.1 z.1)]
    exact ⟨uL _, fun h => by rw [h]; exact hL⟩
  · rw [Characterisation.fieldLin_eq_zero_iff, and_iff_left (hvB.2 z.1)]
    exact ⟨uN _, fun h => by rw [h]; exact hN⟩
  · rw [← Displacement.nullclines_coincide_iff hA]
    constructor
    · rintro rfl
      exact ⟨wL, hN, hL⟩
    · rintro ⟨w, h1, h2⟩
      rw [← uL w h2, ← uN w h1]

/-- **Step 0, the frozen coordinate cannot be fixed pointwise** (agent A fully indifferent): if
agent B has `Δ₀ᴮΔ₁ᴮ < 0` and `Δ₀ᴮ ≠ -Δ₁ᴮ`, no equivalence of Definition 3.1 (for any
compactification and vertex set) has a homeomorphism that fixes the frozen coordinate `v`:
`h` maps the log-linear rest line onto the linear one (`image_restSet`), and these lie at
different values of `v` (`step0_restLines_A`). -/
theorem step0_not_fixed_A (G : Game) (hA : G.A.Δ₀ = 0 ∧ G.A.Δ₁ = 0)
    (hB : G.B.Δ₀ * G.B.Δ₁ < 0) (hne : G.B.Δ₀ ≠ -G.B.Δ₁) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin)
    {Xbar : Type*} [TopologicalSpace Xbar] {emb : ℝ × ℝ → Xbar} {V : Set Xbar} :
    ¬ ∃ E : VertexPreservingEquiv emb V φLog φLin, ∀ z, (E.h z).1 = z.1 := by
  rintro ⟨E, hE⟩
  obtain ⟨vL, vN, hL, hN, hiff⟩ := step0_restLines_A G hA hB
  have hz : ((vL, (0 : ℝ)) : ℝ × ℝ) ∈ {z | G.fieldLog z = 0} := (hL _).2 rfl
  have hmem := mem_image_of_mem E.h hz
  rw [image_restSet G hLog hLin E] at hmem
  have := (hN _).1 hmem
  rw [hE] at this
  exact hne (hiff.1 this)

/-- **Step 0, the frozen coordinate cannot be fixed pointwise** (agent B fully indifferent): if
agent A has `Δ₀ᴬΔ₁ᴬ < 0` and `Δ₀ᴬ ≠ -Δ₁ᴬ`, no equivalence fixes the frozen coordinate `w`. -/
theorem step0_not_fixed_B (G : Game) (hB : G.B.Δ₀ = 0 ∧ G.B.Δ₁ = 0)
    (hA : G.A.Δ₀ * G.A.Δ₁ < 0) (hne : G.A.Δ₀ ≠ -G.A.Δ₁) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin)
    {Xbar : Type*} [TopologicalSpace Xbar] {emb : ℝ × ℝ → Xbar} {V : Set Xbar} :
    ¬ ∃ E : VertexPreservingEquiv emb V φLog φLin, ∀ z, (E.h z).2 = z.2 := by
  rintro ⟨E, hE⟩
  obtain ⟨wL, wN, hL, hN, hiff⟩ := step0_restLines_B G hB hA
  have hz : (((0 : ℝ), wL) : ℝ × ℝ) ∈ {z | G.fieldLog z = 0} := (hL _).2 rfl
  have hmem := mem_image_of_mem E.h hz
  rw [image_restSet G hLog hLin E] at hmem
  have := (hN _).1 hmem
  rw [hE] at this
  exact hne (hiff.1 this)


/-! ### Step 0 as printed: the translation of the frozen coordinate

The paper's construction for a fully indifferent agent: "Let `h(v, w) = (v + c_Lin - c_Log, w)`.
The ratio `R(v) = b_Log(v) / b_Lin(v + c_Lin - c_Log)` is positive away from `c_Log` and tends to
the ratio of the two non-zero derivatives as `v → c_Log`, so it extends to a continuous, strictly
positive function on `ℝ`. With `τ(z, t) = R(v) t` [...]". `step0_speedRatio` is the sentence on
`R`; `step0_translation_A` and `step0_translation_B` are the equivalence. (`thm_3_1_equiv` uses
a different map for these games; see its DEVIATION note.) -/

/-- A ratio of two functions that vanish at the same point `c`, with non-zero derivatives there,
extends continuously across `c` by the ratio of the derivatives. -/
lemma ratio_extends {f g : ℝ → ℝ} {c f' g' : ℝ} (hfc : Continuous f) (hgc : Continuous g)
    (hf : HasDerivAt f f' c) (hg : HasDerivAt g g' c) (hf0 : f c = 0) (hg0 : g c = 0)
    (hg' : g' ≠ 0) (hpos : ∀ v, v ≠ c → 0 < f v * g v) (hpos' : 0 < f' * g') :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ v, 0 < r v) ∧ (∀ v, f v = r v * g v) ∧
      (∀ v, v ≠ c → r v = f v / g v) ∧ r c = f' / g' := by
  have hgne : ∀ v, v ≠ c → g v ≠ 0 := fun v hv h => by
    have := hpos v hv; rw [h, mul_zero] at this; exact lt_irrefl _ this
  set r : ℝ → ℝ := Function.update (fun v => f v / g v) c (f' / g') with hr
  have hrne : ∀ v, v ≠ c → r v = f v / g v := fun v hv => by
    simp [hr, Function.update_of_ne hv]
  have hrc : r c = f' / g' := by simp [hr]
  have pos_div : ∀ a b : ℝ, 0 < a * b → 0 < a / b := fun a b h => by
    rcases lt_trichotomy b 0 with hb | hb | hb
    · exact div_pos_of_neg_of_neg (by nlinarith) hb
    · simp [hb] at h
    · exact div_pos (by nlinarith) hb
  refine ⟨r, ?_, fun v => ?_, fun v => ?_, hrne, hrc⟩
  · refine continuous_iff_continuousAt.2 fun v => ?_
    by_cases hv : v = c
    · subst hv
      rw [hr, continuousAt_update_same]
      have hsf := hasDerivAt_iff_tendsto_slope.1 hf
      have hsg := hasDerivAt_iff_tendsto_slope.1 hg
      refine (hsf.div hsg hg').congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : u - v ≠ 0 := sub_ne_zero.2 hu
      show slope f v u / slope g v u = f u / g u
      rw [slope_def_field, slope_def_field, hf0, hg0, sub_zero, sub_zero]
      field_simp
    · have hev : r =ᶠ[𝓝 v] fun u => f u / g u := by
        filter_upwards [isOpen_ne.mem_nhds hv] with u hu using hrne u hu
      exact ((hfc.continuousAt.div hgc.continuousAt (hgne v hv))).congr hev.symm
  · by_cases hv : v = c
    · rw [hv, hrc]; exact pos_div _ _ hpos'
    · rw [hrne v hv]; exact pos_div _ _ (hpos v hv)
  · by_cases hv : v = c
    · rw [hv, hf0, hg0, mul_zero]
    · rw [hrne v hv, div_mul_cancel₀ _ (hgne v hv)]

/-- Agent B's two velocities, the log-linear one at `v` and the linear one at the translated
point `v + (c_Lin - c_Log)`, are both zero at `c_Log` and have the same strict sign elsewhere. -/
lemma vLog_mul_vLin_shift_pos {Δ₀ Δ₁ cL cN : ℝ} (h : Δ₀ * Δ₁ < 0) (hL : vLog Δ₀ Δ₁ cL = 0)
    (hN : vLin Δ₀ Δ₁ cN = 0) (v : ℝ) (hv : v ≠ cL) :
    0 < vLog Δ₀ Δ₁ v * vLin Δ₀ Δ₁ (v + (cN - cL)) := by
  have key : ∀ {Δ₀ Δ₁ : ℝ}, Δ₀ < 0 → 0 < Δ₁ → vLog Δ₀ Δ₁ cL = 0 → vLin Δ₀ Δ₁ cN = 0 →
      0 < vLog Δ₀ Δ₁ v * vLin Δ₀ Δ₁ (v + (cN - cL)) := by
    intro Δ₀ Δ₁ h0 h1 hL hN
    have mL := Energy.vLog_strictMono h0 h1
    have mN := Energy.vLin_strictMono h0 h1
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · have a := mL hlt
      have b := mN (show v + (cN - cL) < cN by linarith)
      rw [hL] at a; rw [hN] at b
      exact mul_pos_of_neg_of_neg a b
    · have a := mL hgt
      have b := mN (show cN < v + (cN - cL) by linarith)
      rw [hL] at a; rw [hN] at b
      exact mul_pos a b
  rcases lt_or_gt_of_ne (show Δ₀ ≠ 0 by rintro rfl; simp at h) with h0 | h0
  · have h1 : 0 < Δ₁ := by nlinarith
    exact key h0 h1 hL hN
  · have h1 : Δ₁ < 0 := by nlinarith
    have := key (Δ₀ := -Δ₀) (Δ₁ := -Δ₁) (by linarith) (by linarith)
      (by rw [Energy.vLog_neg, hL, neg_zero]) (by rw [Energy.vLin_neg, hN, neg_zero])
    rw [Energy.vLog_neg, Energy.vLin_neg] at this
    linarith

/-- The speed ratio of Step 0 for an opponent with `Δ₀Δ₁ < 0`:
`R(v) = v̇_Log(v) / v̇_Lin(v + c_Lin - c_Log)` extends to a continuous, strictly positive
function on `ℝ`, with value `v̇_Log'(c_Log) / v̇_Lin'(c_Lin)` at `c_Log`. -/
theorem step0_speedRatio {Δ₀ Δ₁ cL cN : ℝ} (h : Δ₀ * Δ₁ < 0) (hL : vLog Δ₀ Δ₁ cL = 0)
    (hN : vLin Δ₀ Δ₁ cN = 0) :
    ∃ R : ℝ → ℝ, Continuous R ∧ (∀ v, 0 < R v) ∧
      (∀ v, vLog Δ₀ Δ₁ v = R v * vLin Δ₀ Δ₁ (v + (cN - cL))) ∧
      (∀ v, v ≠ cL → R v = vLog Δ₀ Δ₁ v / vLin Δ₀ Δ₁ (v + (cN - cL))) ∧
      R cL = Energy.dLog Δ₀ Δ₁ cL / Energy.dLin Δ₀ Δ₁ cN := by
  have hg : HasDerivAt (fun v => vLin Δ₀ Δ₁ (v + (cN - cL))) (Energy.dLin Δ₀ Δ₁ cN) cL := by
    have := (Energy.hasDerivAt_vLin' Δ₀ Δ₁ (cL + (cN - cL))).comp_add_const cL (cN - cL)
    simpa using this
  have hdpos := Energy.dLog_mul_dLin_pos h cL cN
  exact ratio_extends
    (continuous_iff_continuousAt.2 fun x => (Energy.hasDerivAt_vLog' Δ₀ Δ₁ x).continuousAt)
    (continuous_iff_continuousAt.2 fun x =>
      ((Energy.hasDerivAt_vLin' Δ₀ Δ₁ (x + (cN - cL))).comp_add_const x (cN - cL)).continuousAt)
    (Energy.hasDerivAt_vLog' Δ₀ Δ₁ cL) hg hL (by simpa using hN)
    (fun h0 => by simp [h0] at hdpos) (vLog_mul_vLin_shift_pos h hL hN) hdpos

/-- **Appendix A, Part II, Step 0, agent A fully indifferent, as printed.** If agent A is fully
indifferent and agent B has `Δ₀ᴮΔ₁ᴮ < 0`, with `c_Log`, `c_Lin` the zeros of agent B's
log-linear and linear velocities, the translation `h(v, w) = (v + c_Lin - c_Log, w)` with
`τ(z, t) = R(v) t` is a vertex-preserving topological equivalence (Definition 3.1, log-odds
coordinates), where `R(v) = b_Log(v) / b_Lin(v + c_Lin - c_Log)` for `v ≠ c_Log` and `R(c_Log)`
is the ratio of the two derivatives; `h` extends to a homeomorphism of `[-∞, ∞]²` that fixes
every vertex. -/
theorem step0_translation_A (G : Game) (hA : G.A.Δ₀ = 0 ∧ G.A.Δ₁ = 0)
    (hB : G.B.Δ₀ * G.B.Δ₁ < 0) {cL cN : ℝ} (hL : vLog G.B.Δ₀ G.B.Δ₁ cL = 0)
    (hN : vLin G.B.Δ₀ G.B.Δ₁ cN = 0) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ∃ E : VertexPreservingEquiv cemb corners φLog φLin,
      (∀ z, E.h z = (z.1 + (cN - cL), z.2)) ∧
      (∀ z t, z.1 ≠ cL →
        E.τ z t = vLog G.B.Δ₀ G.B.Δ₁ z.1 / vLin G.B.Δ₀ G.B.Δ₁ (z.1 + (cN - cL)) * t) ∧
      (∀ w t, E.τ (cL, w) t =
        Energy.dLog G.B.Δ₀ G.B.Δ₁ cL / Energy.dLin G.B.Δ₀ G.B.Δ₁ cN * t) ∧
      ∃ H : EReal × EReal ≃ₜ EReal × EReal, ∀ p, E.hbar p = H p := by
  have e1 : G.fieldLog = decoupled (fun _ => 0) (vLog G.B.Δ₀ G.B.Δ₁) := by
    rw [Game.fieldLog, vLog_indiff hA]
  have e2 : G.fieldLin = decoupled (fun _ => 0) (vLin G.B.Δ₀ G.B.Δ₁) := by
    rw [Game.fieldLin, vLin_indiff hA]
  rw [e1] at hLog
  rw [e2] at hLin
  obtain ⟨R, hRc, hRpos, hRb, hRne, hRc0⟩ := step0_speedRatio hB hL hN
  refine ⟨OrbitEquivalence.indiffAEquiv hLog hLin (OrderIso.addRight (cN - cL)) R hRc hRpos
    (fun v => by rw [hRb v]; rfl), fun z => rfl, fun z t hz => ?_, fun w t => ?_,
    ⟨_, fun _ => rfl⟩⟩
  · show R z.1 * t = _
    rw [hRne z.1 hz]
  · show R cL * t = _
    rw [hRc0]

/-- **Appendix A, Part II, Step 0, agent B fully indifferent, as printed**, the mirror image of
`step0_translation_A`: `h(v, w) = (v, w + c_Lin - c_Log)`, `τ(z, t) = R(w) t`, with `c_Log`,
`c_Lin` the zeros of agent A's two velocities. -/
theorem step0_translation_B (G : Game) (hB : G.B.Δ₀ = 0 ∧ G.B.Δ₁ = 0)
    (hA : G.A.Δ₀ * G.A.Δ₁ < 0) {cL cN : ℝ} (hL : vLog G.A.Δ₀ G.A.Δ₁ cL = 0)
    (hN : vLin G.A.Δ₀ G.A.Δ₁ cN = 0) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ∃ E : VertexPreservingEquiv cemb corners φLog φLin,
      (∀ z, E.h z = (z.1, z.2 + (cN - cL))) ∧
      (∀ z t, z.2 ≠ cL →
        E.τ z t = vLog G.A.Δ₀ G.A.Δ₁ z.2 / vLin G.A.Δ₀ G.A.Δ₁ (z.2 + (cN - cL)) * t) ∧
      (∀ v t, E.τ (v, cL) t =
        Energy.dLog G.A.Δ₀ G.A.Δ₁ cL / Energy.dLin G.A.Δ₀ G.A.Δ₁ cN * t) ∧
      ∃ H : EReal × EReal ≃ₜ EReal × EReal, ∀ p, E.hbar p = H p := by
  have e1 : G.fieldLog = decoupled (vLog G.A.Δ₀ G.A.Δ₁) (fun _ => 0) := by
    rw [Game.fieldLog, vLog_indiff hB]
  have e2 : G.fieldLin = decoupled (vLin G.A.Δ₀ G.A.Δ₁) (fun _ => 0) := by
    rw [Game.fieldLin, vLin_indiff hB]
  rw [e1] at hLog
  rw [e2] at hLin
  obtain ⟨R, hRc, hRpos, hRb, hRne, hRc0⟩ := step0_speedRatio hA hL hN
  refine ⟨OrbitEquivalence.indiffBEquiv hLog hLin (OrderIso.addRight (cN - cL)) R hRc hRpos
    (fun w => by rw [hRb w]; rfl), fun z => rfl, fun z t hz => ?_, fun v t => ?_,
    ⟨_, fun _ => rfl⟩⟩
  · show R z.2 * t = _
    rw [hRne z.2 hz]
  · show R cL * t = _
    rw [hRc0]

/-- A game of `ℰ` with one fully indifferent agent whose opponent's rest lines differ: agent A
fully indifferent (all payoffs `0`), agent B the Stag Hunt `(5, 0, 3, 3)`
(`Δ₀ᴮ = -2`, `Δ₁ᴮ = 3`, so `Δ₀ᴮ ≠ -Δ₁ᴮ`). -/
def step0Example : Game := ⟨⟨0, 0, 0, 0⟩, StagHunt.stagHunt⟩

lemma step0Example_A : step0Example.A.Δ₀ = 0 ∧ step0Example.A.Δ₁ = 0 := by
  norm_num [step0Example, Payoffs.Δ₀, Payoffs.Δ₁]

lemma step0Example_B : step0Example.B.Δ₀ = -2 ∧ step0Example.B.Δ₁ = 3 :=
  ⟨StagHunt.Δ₀_eq, StagHunt.Δ₁_eq⟩

lemma step0Example_not_InD : ¬ step0Example.InD := by
  rintro (h | h)
  · rcases h with h | ⟨-, h⟩
    · rw [step0Example_A.1, zero_mul] at h
      exact lt_irrefl 0 h
    · exact h (by rw [step0Example_A.1, step0Example_A.2])
  · rcases h with h | ⟨h, -⟩ <;> rw [step0Example_B.1, step0Example_B.2] at h <;> norm_num at h

/-- **Step 0, the example.** For `step0Example` (in `ℰ`, agent A fully indifferent) the two
flows are equivalent (`thm_3_1_equiv`), the log-linear and linear rest lines sit at different
values `v*_Log ≠ v*_Lin` of the frozen coordinate `v`, and no equivalence fixes `v` pointwise. -/
theorem step0Example_not_fixed {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow step0Example.fieldLog φLog)
    (hLin : IsPhaseFlow step0Example.fieldLin φLin) :
    TopologicallyEquivalent cemb corners φLog φLin ∧
      (∃ vL vN : ℝ, vL ≠ vN ∧ (∀ z, step0Example.fieldLog z = 0 ↔ z.1 = vL) ∧
        ∀ z, step0Example.fieldLin z = 0 ↔ z.1 = vN) ∧
      ¬ ∃ E : VertexPreservingEquiv cemb corners φLog φLin, ∀ z, (E.h z).1 = z.1 := by
  have hB : step0Example.B.Δ₀ * step0Example.B.Δ₁ < 0 := by
    rw [step0Example_B.1, step0Example_B.2]; norm_num
  have hne : step0Example.B.Δ₀ ≠ -step0Example.B.Δ₁ := by
    rw [step0Example_B.1, step0Example_B.2]; norm_num
  obtain ⟨vL, vN, hL, hN, hiff⟩ := step0_restLines_A step0Example step0Example_A hB
  exact ⟨thm_3_1_equiv _ step0Example_not_InD φLog φLin hLog hLin,
    ⟨vL, vN, fun h => hne (hiff.1 h), hL, hN⟩,
    step0_not_fixed_A step0Example step0Example_A hB hne hLog hLin⟩

/-- **Step 0: an increasing homeomorphism carrying one rest line to the other is not enough,
with distinct rest lines.** Appendix A, Part II, Step 0: "(A homeomorphism of the frozen
coordinate that merely carries one rest line to the other is not enough: `τ` is continuous only
if this speed ratio stays bounded and positive across the rest line.)"

For `step0Example` (in `ℰ`; agent A fully indifferent, agent B the Stag Hunt agent with
`Δ₀ᴮ = -2`, `Δ₁ᴮ = 3`, so the two rest lines `{v = c₁}`, `{v = c₂}` are distinct), the map
`α(v) = c₂ + (v - c₁)³` is an increasing homeomorphism of `ℝ` carrying the log-linear rest line
to the linear one, yet no vertex-preserving topological
equivalence from the log-linear flow to the linear flow has a homeomorphism of the skew-product
form `h(v, w) = (α(v), β(v, w))` with this `α`. The speed ratio
`v̇_Log(c₁ + s) / v̇_Lin(c₂ + s³)` tends to infinity as `s → 0⁺`: `v̇_Log(c₁ + s) ≥ 2s`
(its derivative is at least `2`) and `|v̇_Lin(c₂ + u)| ≤ 5|u|` (`lipschitzWith_vLin`)
(`OrbitEquivalence.not_exists_skew_of_seq`). The game itself is equivalent (`thm_3_1_equiv`).
This complements `OrbitEquivalence.step0_cube_not_skew`, whose game has coincident rest
lines. -/
theorem step0_distinct_restLines_not_skew {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow step0Example.fieldLog φLog)
    (hLin : IsPhaseFlow step0Example.fieldLin φLin) :
    ∃ c₁ c₂ : ℝ, c₁ ≠ c₂ ∧ vLog (-2) 3 c₁ = 0 ∧ vLin (-2) 3 c₂ = 0 ∧
      (∀ z, step0Example.fieldLog z = 0 ↔ z.1 = c₁) ∧
      (∀ z, step0Example.fieldLin z = 0 ↔ z.1 = c₂) ∧
      ∃ α : ℝ ≃o ℝ, (∀ v, α v = c₂ + (v - c₁) ^ 3) ∧ α c₁ = c₂ ∧
        ¬ ∃ E : VertexPreservingEquiv cemb corners φLog φLin, ∀ z, (E.h z).1 = α z.1 := by
  have hB : step0Example.B.Δ₀ * step0Example.B.Δ₁ < 0 := by
    rw [step0Example_B.1, step0Example_B.2]; norm_num
  have hne : step0Example.B.Δ₀ ≠ -step0Example.B.Δ₁ := by
    rw [step0Example_B.1, step0Example_B.2]; norm_num
  obtain ⟨c₁, c₂, hL, hN, hiff⟩ := step0_restLines_A step0Example step0Example_A hB
  have hc₁ : vLog (-2) 3 c₁ = 0 := by
    have := ((Characterisation.fieldLog_eq_zero_iff _ _).1 ((hL (c₁, 0)).2 rfl)).2
    rwa [step0Example_B.1, step0Example_B.2] at this
  have hc₂ : vLin (-2) 3 c₂ = 0 := by
    have := ((Characterisation.fieldLin_eq_zero_iff _ _).1 ((hN (c₂, 0)).2 rfl)).2
    rwa [step0Example_B.1, step0Example_B.2] at this
  refine ⟨c₁, c₂, fun h => hne (hiff.1 h), hc₁, hc₂, hL, hN,
    OrbitEquivalence.shiftCubeIso c₁ c₂, OrbitEquivalence.shiftCubeIso_apply c₁ c₂,
    by simp, ?_⟩
  -- the two flows, with agent A's velocity `0`
  have e1 : step0Example.fieldLog = decoupled (fun _ => 0) (vLog (-2) 3) := by
    rw [Game.fieldLog, vLog_indiff step0Example_A, step0Example_B.1, step0Example_B.2]
  have e2 : step0Example.fieldLin = decoupled (fun _ => 0) (vLin (-2) 3) := by
    rw [Game.fieldLin, vLin_indiff step0Example_A, step0Example_B.1, step0Example_B.2]
  rw [e1] at hLog
  rw [e2] at hLin
  -- `v̇_Log(c₁ + s) ≥ 2 s` for `s ≥ 0`: the derivative `3 y₁ + 2 y₂` is at least `2`
  have hlow : ∀ s, 0 ≤ s → 2 * s ≤ vLog (-2) 3 (c₁ + s) := by
    intro s hs
    have := mul_sub_le_image_sub_of_le_deriv (f := vLog (-2) 3)
      (fun w => (hasDerivAt_vLog (-2) 3 w).differentiableAt) (C := 2)
      (fun w => by
        rw [(Energy.hasDerivAt_vLog' (-2) 3 w).deriv]
        unfold Energy.dLog
        linarith [Real.sigmoid_pos w])
      (show c₁ ≤ c₁ + s by linarith)
    rw [hc₁] at this
    linarith
  -- points `c₁ + s_k` with `v̇_Log(c₁ + s_k) = 1/k` and `0 ≤ s_k ≤ 1/(2k)`
  have hex : ∀ k : ℕ, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / (2 * (k : ℝ)) ∧
      vLog (-2) 3 (c₁ + s) = 1 / (k : ℝ) := by
    intro k
    have hk : (0:ℝ) ≤ 1 / (2 * k) := by positivity
    have e : 2 * (1 / (2 * (k:ℝ))) = 1 / k := by
      rcases eq_or_ne (k:ℝ) 0 with h | h
      · simp [h]
      · field_simp
    obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc (show c₁ ≤ c₁ + 1 / (2 * k) by linarith)
      (continuous_vLog (-2) 3).continuousOn
      (show (1 : ℝ) / k ∈ Icc (vLog (-2) 3 c₁) (vLog (-2) 3 (c₁ + 1 / (2 * k))) from
        ⟨by rw [hc₁]; positivity, by linarith [hlow _ hk]⟩)
    exact ⟨y - c₁, by linarith [hy.1], by linarith [hy.2], by rw [add_sub_cancel]; exact hyv⟩
  choose s hs0 hs1 hsv using hex
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    refine squeeze_zero hs0 hs1 ?_
    have := tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at this
    exact this.congr fun k => by ring
  have hv_lim : Tendsto (fun k => c₁ + s k) atTop (𝓝 c₁) := by
    simpa using (tendsto_const_nhds (x := c₁)).add hs_lim
  refine OrbitEquivalence.not_exists_skew_of_seq hLog hLin _ (fun k => c₁ + s k) hv_lim
    (Eventually.of_forall hsv) ?_
  simp only [OrbitEquivalence.shiftCubeIso_apply, add_sub_cancel_left]
  -- `k |v̇_Lin(c₂ + s_k³)| ≤ 5 k s_k³ ≤ 5 / k`
  refine squeeze_zero_norm' (a := fun k : ℕ => 5 * (1 / (k : ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hlip := (lipschitzWith_vLin (-2) 3).dist_le_mul (c₂ + s k ^ 3) c₂
    have hK : ((|(3:ℝ) - -2|.toNNReal : NNReal) : ℝ) = 5 := by
      rw [Real.coe_toNNReal _ (abs_nonneg _)]; norm_num
    rw [hc₂, dist_zero_right, Real.dist_eq, add_sub_cancel_left, hK,
      abs_of_nonneg (pow_nonneg (hs0 k) 3)] at hlip
    have hks : (k : ℝ) * s k ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left (hs1 k) hk0.le
      rwa [show (k : ℝ) * (1 / (2 * k)) = 1 / 2 by field_simp] at this
    have hks0 : 0 ≤ (k : ℝ) * s k := mul_nonneg hk0.le (hs0 k)
    have hs_le : s k ≤ 1 := by nlinarith [hs0 k]
    have hcube : (k : ℝ) * s k ^ 3 ≤ 1 / k := by
      rw [le_div_iff₀ hk0]
      have hp : ((k : ℝ) * s k) ^ 2 ≤ 1 := by nlinarith
      calc (k : ℝ) * s k ^ 3 * k = ((k : ℝ) * s k) ^ 2 * s k := by ring
        _ ≤ 1 * 1 := mul_le_mul hp hs_le (hs0 k) zero_le_one
        _ = 1 := one_mul 1
    rw [norm_mul, Real.norm_of_nonneg hk0.le]
    calc (k : ℝ) * ‖vLin (-2) 3 (c₂ + s k ^ 3)‖ ≤ k * (5 * s k ^ 3) :=
          mul_le_mul_of_nonneg_left hlip hk0.le
      _ = 5 * (k * s k ^ 3) := by ring
      _ ≤ 5 * (1 / k) := by linarith
  · have := tendsto_one_div_atTop_nhds_zero_nat.const_mul (5 : ℝ)
    rwa [mul_zero] at this

/-- **Step 0, the case `Δ₀ = -Δ₁`** ("unless the opponent has `Δ₀ = -Δ₁`"). For
`OrbitEquivalence.step0Game` (agent A fully indifferent, agent B the pure coordination game
`(1, 0, 0, 1)`, so
`Δ₀ᴮ = -1 = -Δ₁ᴮ`; it lies in `ℰ`), the log-linear and linear rest lines coincide (both are
`{v = 0}`), and there is an equivalence of Definition 3.1 with `h = id`: the frozen coordinate is
fixed pointwise. -/
theorem step0Game_identity {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow OrbitEquivalence.step0Game.fieldLog φLog)
    (hLin : IsPhaseFlow OrbitEquivalence.step0Game.fieldLin φLin) :
    (∀ z, OrbitEquivalence.step0Game.fieldLog z = 0 ↔ z.1 = 0) ∧
      (∀ z, OrbitEquivalence.step0Game.fieldLin z = 0 ↔ z.1 = 0) ∧
      ∃ E : VertexPreservingEquiv cemb corners φLog φLin, ∀ z, E.h z = z := by
  rw [OrbitEquivalence.step0Game_fieldLog] at hLog ⊢
  rw [OrbitEquivalence.step0Game_fieldLin] at hLin ⊢
  refine ⟨fun z => ?_, fun z => ?_, ?_⟩
  · simp [decoupled, Prod.ext_iff]
  · have h := (OrbitEquivalence.step0Game_rest_lines z.1).2
    rw [OrbitEquivalence.vLin_neg_one_one] at h
    simp [decoupled, Prod.ext_iff, h]
  · exact ⟨OrbitEquivalence.indiffAEquiv hLog hLin (OrderIso.refl ℝ) OrbitEquivalence.step0Ratio
      OrbitEquivalence.continuous_step0Ratio OrbitEquivalence.step0Ratio_pos
      (fun v => OrbitEquivalence.step0Ratio_mul v), fun _ => rfl⟩

/-! ## Sanity of the encoding of Definition 3.1 -/

/-- Two phase flows of two fields are equal only if the fields are. -/
lemma field_eq_of_flow_eq {X Y : ℝ × ℝ → ℝ × ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hX : IsPhaseFlow X φ) (hY : IsPhaseFlow Y φ) : X = Y := by
  funext z
  have h1 := (hX z).2 0
  have h2 := (hY z).2 0
  rw [(hX z).1] at h1 h2
  exact h1.unique h2

/-- In the Stag Hunt `(5, 0, 3, 3)` the two fields differ at the origin: there `v̇_Log > 0` (the
log-linear threshold `y† ≈ 0.430` lies below `1/2`) and `v̇_Lin < 0` (the linear threshold `0.6`
lies above `1/2`). -/
lemma stagHunt_fields_ne : StagHunt.game.fieldLog ≠ StagHunt.game.fieldLin := by
  intro h
  have e := congrArg (fun F : ℝ × ℝ → ℝ × ℝ => (F (0, 0)).1) h
  simp only [StagHunt.fieldLog_eq, StagHunt.fieldLin_eq] at e
  have hy := StagHunt.yDagger_lt_half_lt_three_fifths
  have h1 : 0 < vLog (-2) 3 0 := by
    rw [StagHunt.vLog_pos_iff, Real.sigmoid_zero]
    linarith [hy.1]
  have h2 : ¬ 0 < vLin (-2) 3 0 := by
    rw [StagHunt.vLin_pos_iff, Real.sigmoid_zero]
    norm_num
  rw [e] at h1
  exact h2 h1

/-- **Non-triviality of `thm_3_1_equiv`.** There is a game of `ℰ` (the Stag Hunt
`(5, 0, 3, 3)`) whose two phase flows exist and differ, so the equivalence of Definition 3.1
between them is not the trivial one. -/
theorem exists_game_E_flows_ne : ∃ G : Game, ¬ G.InD ∧ G.fieldLog ≠ G.fieldLin ∧
    (∃ φLog φLin, IsPhaseFlow G.fieldLog φLog ∧ IsPhaseFlow G.fieldLin φLin) ∧
    ∀ φLog φLin, IsPhaseFlow G.fieldLog φLog → IsPhaseFlow G.fieldLin φLin → φLog ≠ φLin := by
  refine ⟨StagHunt.game, StagHunt.game_not_inD, stagHunt_fields_ne, ?_, ?_⟩
  · obtain ⟨φ, hφ, -⟩ := StagHunt.game.existsUnique_phaseFlow_log
    obtain ⟨ψ, hψ, -⟩ := StagHunt.game.existsUnique_phaseFlow_lin
    exact ⟨φ, ψ, hφ, hψ⟩
  · rintro φLog φLin hLog hLin rfl
    exact stagHunt_fields_ne (field_eq_of_flow_eq hLog hLin)

/-- If some rest point of `𝒳_Log` is not a rest point of `𝒳_Lin`, no equivalence of
Definition 3.1 (any compactification, any vertex set) has `h = id`. -/
theorem not_identity_of_rest (G : Game) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin)
    {z₀ : ℝ × ℝ} (h0 : G.fieldLog z₀ = 0) (h1 : G.fieldLin z₀ ≠ 0)
    {Xbar : Type*} [TopologicalSpace Xbar] {emb : ℝ × ℝ → Xbar} {V : Set Xbar} :
    ¬ ∃ E : VertexPreservingEquiv emb V φLog φLin, ∀ z, E.h z = z := by
  rintro ⟨E, hE⟩
  have hmem := mem_image_of_mem E.h (show z₀ ∈ {z | G.fieldLog z = 0} from h0)
  rw [image_restSet G hLog hLin E, hE] at hmem
  exact h1 hmem

/-- **The rest points must correspond, so `h = id` is excluded for the Stag Hunt.** For the Stag
Hunt `(5, 0, 3, 3)` (in `ℰ`) the log-linear rest point `(w†, w†)`, with `σ(w†) = y† ≈ 0.430`,
is not a rest point of the linear field (whose rest point has `y₁ = 0.6`), so no equivalence of
Definition 3.1 has `h = id`, although an equivalence exists (`thm_3_1_equiv`). -/
theorem stagHunt_not_identity {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow StagHunt.game.fieldLog φLog)
    (hLin : IsPhaseFlow StagHunt.game.fieldLin φLin) :
    TopologicallyEquivalent cemb corners φLog φLin ∧
      ¬ ∃ E : VertexPreservingEquiv cemb corners φLog φLin, ∀ z, E.h z = z := by
  refine ⟨thm_3_1_equiv _ StagHunt.game_not_inD φLog φLin hLog hLin,
    not_identity_of_rest StagHunt.game hLog hLin (z₀ := (StagHunt.wDagger, StagHunt.wDagger))
      ?_ ?_⟩
  · rw [StagHunt.fieldLog_eq]
    simp [StagHunt.vLog_wDagger]
  · intro h
    rw [StagHunt.fieldLin_eq] at h
    have h1 : vLin (-2) 3 StagHunt.wDagger = 0 := congrArg Prod.fst h
    rw [StagHunt.vLin_eq_zero_iff_three_fifths] at h1
    have hy := StagHunt.yDagger_lt_half_lt_three_fifths
    have e : StagHunt.yDagger = Real.sigmoid StagHunt.wDagger := rfl
    linarith [hy.1, hy.2]

/-- **Corollary 3.1, "The interior saddle is preserved"** (said of coordination games and of
anti-coordination games). For every game whose two agents have `Δ₀Δ₁ < 0` (this includes the
coordination and anti-coordination games, and the cyclic games): each field has exactly one
rest point, `z*_Log` and `z*_Lin`; the flows are equivalent; EVERY equivalence of Definition 3.1
maps `z*_Log` to `z*_Lin`; the Jacobian determinants at the two rest points have the same sign
(Appendix A, Part II, Step 3); and when the agents' types match (`Δ₁ᴬΔ₁ᴮ > 0`: both coordination
or both anti-coordination) both determinants are negative, so both rest points are saddles of
the linearisation. The global saddle structure (separatrices, Step 4) is not proved here. -/
theorem corollary_3_1_restPoint (G : Game) (hA : G.A.Δ₀ * G.A.Δ₁ < 0)
    (hB : G.B.Δ₀ * G.B.Δ₁ < 0) {φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ∃ zLog zLin : ℝ × ℝ, (∀ z, G.fieldLog z = 0 ↔ z = zLog) ∧
      (∀ z, G.fieldLin z = 0 ↔ z = zLin) ∧ TopologicallyEquivalent cemb corners φLog φLin ∧
      (∀ E : VertexPreservingEquiv cemb corners φLog φLin, E.h zLog = zLin) ∧
      0 < (Energy.jacLog G zLog).det * (Energy.jacLin G zLin).det ∧
      (0 < G.A.Δ₁ * G.B.Δ₁ →
        (Energy.jacLog G zLog).det < 0 ∧ (Energy.jacLin G zLin).det < 0) := by
  obtain ⟨wL, hwL, uwL⟩ := Characterisation.existsUnique_vLog_eq_zero hA
  obtain ⟨vL, hvL, uvL⟩ := Characterisation.existsUnique_vLog_eq_zero hB
  obtain ⟨wN, hwN, uwN⟩ := Characterisation.existsUnique_vLin_eq_zero hA
  obtain ⟨vN, hvN, uvN⟩ := Characterisation.existsUnique_vLin_eq_zero hB
  have hG : ¬ G.InD := fun h =>
    h.elim (Characterisation.not_condP_of_mul_neg hA) (Characterisation.not_condP_of_mul_neg hB)
  have hLogz : ∀ z, G.fieldLog z = 0 ↔ z = (vL, wL) := by
    intro z
    rw [Characterisation.fieldLog_eq_zero_iff, Prod.ext_iff]
    exact ⟨fun h => ⟨uvL _ h.2, uwL _ h.1⟩,
      fun h => ⟨by rw [h.2]; exact hwL, by rw [h.1]; exact hvL⟩⟩
  have hLinz : ∀ z, G.fieldLin z = 0 ↔ z = (vN, wN) := by
    intro z
    rw [Characterisation.fieldLin_eq_zero_iff, Prod.ext_iff]
    exact ⟨fun h => ⟨uvN _ h.2, uwN _ h.1⟩,
      fun h => ⟨by rw [h.2]; exact hwN, by rw [h.1]; exact hvN⟩⟩
  refine ⟨(vL, wL), (vN, wN), hLogz, hLinz, thm_3_1_equiv G hG φLog φLin hLog hLin,
    fun E => ?_, Energy.det_jacLog_mul_det_jacLin_pos G hA hB _ _, fun hm => ?_⟩
  · have hmem := mem_image_of_mem E.h
      (show ((vL, wL) : ℝ × ℝ) ∈ {z | G.fieldLog z = 0} from (hLogz _).2 rfl)
    rw [image_restSet G hLog hLin E] at hmem
    exact (hLinz _).1 hmem
  · have hs := Energy.typeSign_eq_of_mul_pos hm
    have a1 := Energy.typeSign_mul_dLog_pos hA wL
    have b1 := Energy.typeSign_mul_dLog_pos hB vL
    have a2 := Energy.typeSign_mul_dLin_pos hA wN
    have b2 := Energy.typeSign_mul_dLin_pos hB vN
    rw [hs] at b1 b2
    simp only [Energy.jacLog, Energy.jacLin, Energy.det_jac]
    rcases Energy.typeSign_cases G.A.Δ₁ with h | h <;> rw [h] at a1 b1 a2 b2 <;>
      constructor <;> nlinarith

end Sufficiency

end DominanceInversion

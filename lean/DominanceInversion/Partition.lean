import DominanceInversion.Sufficiency
import DominanceInversion.NecessityStrict
import DominanceInversion.NecessityHalf

/-!
# Theorem 3.1: the partition of `2 × 2` games

Theorem 3.1 (Partition of bimatrix games into topologically equivalent and topologically
non-equivalent classes): "The log-linear flow of a 2 × 2 bimatrix game is not topologically
equivalent to its linear flow, in the vertex-preserving sense of Definition 3.1, if and only if
at least one agent satisfies the one-dimensional non-equivalence condition
`𝒫_i : (Δ₀ⁱ · Δ₁ⁱ > 0) ∨ (Δ₀ⁱ · Δ₁ⁱ = 0 ∧ Δ₀ⁱ ≠ Δ₁ⁱ)` (8). The entire parameter space `ℝ^{4×2}` is
thereby partitioned into the set `𝒟` of topologically non-equivalent games [...] and its
complement, `ℰ = ℝ^{4×2} \ 𝒟`, containing topologically equivalent flows."

This file assembles the theorem from its two directions.

* `thm_3_1`: the theorem as printed, for flows on `𝓜 = 𝓢°₂ × 𝓢°₂` with closure `𝓜̄` and the
  pure-strategy vertices (`JointInterior`, `jointIncl`, `pureProfiles`, `IsSimplexFlow` of
  `Defs.lean`). It holds for all phase flows of the two models; these exist and are unique for
  every game (`Game.existsUnique_simplexFlow_log`, `Game.existsUnique_simplexFlow_lin` in
  `Sufficiency.lean`), so the statement is about the flows of the paper.
* `thm_3_1_logOdds`: the same in log-odds coordinates, `ℝ² ⊆ [-∞, ∞]²` with the four corners
  (Proposition 3.1); the flows are those of `Game.existsUnique_phaseFlow_log`,
  `Game.existsUnique_phaseFlow_lin` in `Flow.lean`.
* `thm_3_1_nonequiv`, `thm_3_1_nonequiv_logOdds`: the direction `𝒟 ⇒` non-equivalent (Appendix
  A, Part I). It follows the paper: Lemma A.1 and the two contradiction mechanisms
  (`LimitTransport.lean`), the reduction to two normal forms by relabelling (`Symmetry.lean`),
  the main branch (`NecessityStrict.lean`) and the half-degenerate branch (`Corridors.lean`,
  `NecessityHalf.lean`).
* The direction `ℰ ⇒` equivalent (Appendix A, Part II) is `thm_3_1_equiv_simplex` and
  `thm_3_1_equiv` in `Sufficiency.lean`.
* `thm_3_1_rev`, `thm_3_1_rev_logOdds`: the same partition for the relation read in the other
  direction (from the linear flow to the log-linear flow). Definition 3.1 defines "`(𝓜, 𝒳_Log)`
  is topologically equivalent to `(𝓜, 𝒳_Lin)`"; as the paper says, it is directional and not
  symmetric in general (`Symmetry.definition_3_1_not_symmetric`). The theorem holds in both
  directions.
* `thm_3_1_characterisations`: the two descriptions of `𝒟` in the statement (Appendix A, Part
  III): "games in which some agent has a weakly dominant pure strategy, excluding full payoff
  indifference", and "the set of games with no interior rest point under either model".
-/

open Set Filter Topology

namespace DominanceInversion

/-! ## The direction `𝒟 ⇒` non-equivalent -/

/-- Theorem 3.1, necessity (Appendix A, Part I), in log-odds coordinates: "if some agent
satisfies `𝒫_i`, no vertex-preserving topological equivalence exists". -/
theorem thm_3_1_nonequiv_logOdds (G : Game) (hG : G.InD) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLog φLin :=
  not_equiv_of_normalForms no_equiv_strict no_equiv_half G hG φLog φLin hLog hLin

/-- The same for the relation read from the linear flow to the log-linear flow. -/
theorem thm_3_1_nonequiv_rev_logOdds (G : Game) (hG : G.InD) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLin φLog :=
  not_equiv_rev_of_normalForms no_equiv_strict_rev no_equiv_half_rev G hG φLog φLin hLog hLin

/-! ## Theorem 3.1 in log-odds coordinates -/

/-- Theorem 3.1 in log-odds coordinates: for every `2 × 2` game and all phase flows of the
log-linear and the linear field, the log-linear flow is not topologically equivalent to the
linear flow in the vertex-preserving sense of Definition 3.1 if and only if at least one agent
satisfies condition `𝒫_i` (8). -/
theorem thm_3_1_logOdds (G : Game) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLog φLin ↔ G.InD :=
  thm_3_1_of_necessity thm_3_1_nonequiv_logOdds G φLog φLin hLog hLin

/-- Theorem 3.1 in log-odds coordinates, for the relation read from the linear flow to the
log-linear flow. -/
theorem thm_3_1_rev_logOdds (G : Game) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLin φLog ↔ G.InD :=
  thm_3_1_rev_of_necessity thm_3_1_nonequiv_rev_logOdds G φLog φLin hLog hLin

/-! ## Theorem 3.1 as printed, on `𝓜` -/

/-- **Theorem 3.1** (Partition of bimatrix games into topologically equivalent and
topologically non-equivalent classes). "The log-linear flow of a 2 × 2 bimatrix game is not
topologically equivalent to its linear flow, in the vertex-preserving sense of Definition 3.1,
if and only if at least one agent satisfies the one-dimensional non-equivalence condition
`𝒫_i : (Δ₀ⁱ · Δ₁ⁱ > 0) ∨ (Δ₀ⁱ · Δ₁ⁱ = 0 ∧ Δ₀ⁱ ≠ Δ₁ⁱ)`."

Here `φLog`, `φLin` are any phase flows on `𝓜 = 𝓢°₂ × 𝓢°₂` of the coupled replicator dynamics
eq. (3) with the log-linear fitness eq. (5) and the linear fitness eq. (4); the closure is
`𝓜̄ = 𝓢₂ × 𝓢₂` and the vertices are the four pure-strategy profiles. The relation is the one
defined in Definition 3.1: `(𝓜, 𝒳_Log)` is topologically equivalent to `(𝓜, 𝒳_Lin)`. -/
theorem thm_3_1 (G : Game)
    (φLog φLin : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2))
    (hLog : IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x)
      φLog)
    (hLin : IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x)
      φLin) :
    ¬ TopologicallyEquivalent jointIncl pureProfiles φLog φLin ↔ G.InD :=
  thm_3_1_simplex_of_necessity thm_3_1_nonequiv_logOdds G φLog φLin hLog hLin

/-- Theorem 3.1, necessity (Appendix A, Part I), on `𝓜`: on `𝒟` the log-linear flow is not
topologically equivalent to the linear flow. -/
theorem thm_3_1_nonequiv (G : Game) (hG : G.InD)
    (φLog φLin : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2))
    (hLog : IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x)
      φLog)
    (hLin : IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x)
      φLin) :
    ¬ TopologicallyEquivalent jointIncl pureProfiles φLog φLin :=
  (thm_3_1 G φLog φLin hLog hLin).2 hG

/-- Theorem 3.1 on `𝓜` for the relation read from the linear flow to the log-linear flow: the
linear flow is not topologically equivalent to the log-linear flow if and only if the game is in
`𝒟`. Together with `thm_3_1` this shows that the partition does not depend on the direction in
which Definition 3.1 is read. -/
theorem thm_3_1_rev (G : Game)
    (φLog φLin : JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2))
    (hLog : IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x)
      φLog)
    (hLin : IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x)
      φLin) :
    ¬ TopologicallyEquivalent jointIncl pureProfiles φLin φLog ↔ G.InD :=
  thm_3_1_simplex_rev_of_necessity thm_3_1_nonequiv_rev_logOdds G φLog φLin hLog hLin

/-- Theorem 3.1 for "the" flows: every game has exactly one phase flow of each model on `𝓜`,
and the log-linear flow is not topologically equivalent to the linear flow in the sense of
Definition 3.1 if and only if the game is in `𝒟`. -/
theorem thm_3_1_existsUnique (G : Game) :
    ∃! p : (JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)) ×
        (JointInterior (Fin 2) (Fin 2) → ℝ → JointInterior (Fin 2) (Fin 2)),
      (IsSimplexFlow (fun _ y => logFit G.A.toMatrix y) (fun x _ => logFit G.B.toMatrix x) p.1 ∧
        IsSimplexFlow (fun _ y => linFit G.A.toMatrix y) (fun x _ => linFit G.B.toMatrix x)
          p.2) ∧
      (¬ TopologicallyEquivalent jointIncl pureProfiles p.1 p.2 ↔ G.InD) := by
  obtain ⟨φ, hφ, hφu⟩ := G.existsUnique_simplexFlow_log
  obtain ⟨ψ, hψ, hψu⟩ := G.existsUnique_simplexFlow_lin
  refine ⟨(φ, ψ), ⟨⟨hφ, hψ⟩, thm_3_1 G φ ψ hφ hψ⟩, ?_⟩
  rintro ⟨φ', ψ'⟩ ⟨⟨h1, h2⟩, -⟩
  exact Prod.ext (hφu φ' h1) (hψu ψ' h2)

/-! ## The descriptions of `𝒟` in the statement -/

/-- Theorem 3.1, the characterisations of `𝒟` (Appendix A, Part III): "`𝒟` = {games in which
some agent has a weakly dominant pure strategy, excluding full payoff indifference}.
Equivalently, `𝒟` is the set of games with no interior rest point under either model."

Weak dominance is entrywise `≥` with at least one strict inequality (`RowDominates`, the
definition of Section 2.4), which already excludes full payoff indifference. The rest points are
those of the replicator dynamics eq. (3) on the open joint strategy space. -/
theorem thm_3_1_characterisations (G : Game) :
    (G.InD ↔ (∃ i, ∀ j, j ≠ i → RowDominates G.A.toMatrix i j) ∨
      ∃ i, ∀ j, j ≠ i → RowDominates G.B.toMatrix i j) ∧
    (G.InD ↔ ¬ ∃ x y, Characterisation.IsInteriorRestPoint (fun _ y => linFit G.A.toMatrix y)
      (fun x _ => linFit G.B.toMatrix x) x y) ∧
    (G.InD ↔ ¬ ∃ x y, Characterisation.IsInteriorRestPoint (fun _ y => logFit G.A.toMatrix y)
      (fun x _ => logFit G.B.toMatrix x) x y) :=
  ⟨Characterisation.inD_iff_exists_weaklyDominant G,
    Characterisation.inD_iff_not_exists_interiorRestPoint_lin G,
    Characterisation.inD_iff_not_exists_interiorRestPoint_log G⟩

end DominanceInversion

# Fidelity review: Section 3 (pp. 14-32) and Appendix A (pp. 35-43)

Paper: "Bayesian Replicator Dynamics and the Inversion of Strict Dominance in Bimatrix Games",
in an earlier version (48 pp.). Lean: library `DominanceInversion` (Lean v4.35.0,
Mathlib). The files in scope are:

- shared: `Defs.lean`, `Equivalence.lean`, `Transfer.lean`, `Partition.lean`;
- Section 3: `LogOdds.lean`, `Reduction.lean`, `Flow.lean`, `Characterisation.lean`,
  `Representability.lean` (Proposition 3.2), `Displacement.lean`, `StagHunt.lean`,
  `Hamiltonian.lean`, `Hessian.lean`, `ZeroSum.lean`;
- Appendix A: `LimitTransport.lean`, `Symmetry.lean`, `NecessityStrict.lean`, `Corridors.lean`,
  `NecessityHalf.lean`, `Energy.lean`, `EnergyMap.lean`, `OrbitEquivalence.lean`,
  `Sufficiency.lean`.

**Method.** For each printed claim I read the statement and enough of its proof to know what is
meant (PDF pages, not the text extraction). I then read the Lean statement and every definition
it unfolds to, elaborating with `#check`, `#print` and `#print axioms`. The scratch files are in
`lean/scratch/review_s3/`: `Axioms1`, `Deps`, `Def31`, `Misc`, `Cor32`, and the files prefixed
`A_`, `B_`, `C_`, `D_`. Proofs were not reviewed; the kernel checks them.

Every main theorem checked (about 300 declarations) depends only on `propext`,
`Classical.choice` and `Quot.sound`. That includes `thm_3_1` and every theorem named below.

Verdicts:
- **as stated**
- **stronger**: weaker hypotheses or more conclusions.
- **weaker**: says exactly what is lost.
- **mismatch**: the Lean says something else. In every case here, the Lean refutes a reading of
  the printed sentence and proves a corrected statement; each one is tagged *correction*.
- **not found**

## Summary

175 printed items or groups of items in Section 3 and Appendix A, in paper order:

| Verdict | Count |
|---|---|
| as stated | 105 |
| stronger | 26 |
| weaker | 20 |
| mismatch (each one a *correction* of the printed text) | 8 |
| not found | 16 |

Of the 8 corrections, 5 are fully fair (items 3, 11, 94, 99, 140). The other 3 are fair only
under one reading: item 35 (Corollary 3.1's list of `ℰ`) and items 107 and 109 (the four sign
displays).

No statement in scope is true only because of a Mathlib convention. No hypothesis is hidden in a
`variable` line. Every universal statement about flows or trajectories comes with an existence
theorem.

**Definition 3.1 is encoded faithfully, clause by clause.** This holds in both models. The bridge
between the models (`topEquiv_simplex_iff`, `isSimplexFlow_log_iff`, `isSimplexFlow_lin_iff`) is
an exact `↔`, and the direction (Log to Lin) is the printed one.

**`thm_3_1` is the printed Theorem 3.1 for the flows of the paper.** It is an `↔` on
`𝓜 = 𝓢°₂ × 𝓢°₂` with closure `𝓜̄ = 𝓢₂ × 𝓢₂` and the four pure profiles as vertices. Its only
hypotheses are "`φLog`, `φLin` are phase flows of eq. (3) with fitness (5), resp. (4)", and those
flows exist and are unique (`thm_3_1_existsUnique`). It is also proved for the relation read in
the other direction (`thm_3_1_rev`). No hidden assumption appears anywhere on the dependency
chain.

Problems that need action, most important first:

1. **The four sign displays of Appendix A, Part I (pp. 35-36) are called "false as printed",
   without qualification** (`NecessityStrict.lean`, header line 32, the DEVIATION note at lines
   440-446, and the docstrings of `appA_display_*_false` at lines 528-560).
   - They are false only if "lim sign(·)" is read as the limit of the sign.
   - Read as the sign of the limit, all four are true, and the text supports that reading: "yields
     direct algebraic limits", and "diverges with the sign of `Δ₁ⁱ` (and vanishes with it when
     `Δ₁ⁱ = 0`)".
   - The Lean should state both readings and add (or cite) the true sign-of-limit statement.
   - For the paper: write `sign(lim ·)`, or note the half-degenerate exception.
2. **`Characterisation.exists_not_inD_outside_classes` claims more in its docstring than it
   proves.**
   - The docstring says "so does a game with a fully indifferent agent", but the theorem's only
     witness is the cyclic game with the agents exchanged (A anti-coordinates, B coordinates).
   - That witness is a pedantic reading, because the paper relabels agents freely.
   - The genuine gap in Corollary 3.1's list of `ℰ` is games with a fully indifferent agent, and
     that is not proved.
3. **Inaccurate or incomplete "not formalised" bookkeeping for Appendix A, Part II.**
   - The `Energy.lean` header (lines 44-47) says "the time change `τ` and the extension to the
     closed square (Step 5). The proof of Theorem 3.1 in this project does not use them." Both are
     formalised in `OrbitEquivalence.lean` (`timeChange`, `hbarHomeo`, `matchEquiv`) and both are
     used.
   - The "NOT proved" list in the `Sufficiency.lean` docstring above `IsStep5Equiv` omits several
     printed claims: the global centre, the simple closed convex level curves, the four branches
     and their corners, the linear-model structure, and the quadrant homeomorphisms.
   - `Energy.centre_case` and `Energy.saddle_case` cover the log-linear field only, while Step 4
     says "identically in both models".
4. **Naming rule (rule 2 of the project brief) is broken by `cor_3_2`.** It carries the printed
   number but adds the hypothesis `μ_A ≠ 0`. The addition is justified (`cor_3_2_degenerate`), and
   the docstring says "with `μ_A ≠ 0` as a hypothesis". This is the same issue the Sections 1-2
   review raised for `prop_2_3` and `cor_2_2`: rename, or record the exception in the README.
5. **The Step 0 insufficiency example (`OrbitEquivalence.step0_cube_not_skew`) uses a game whose
   two rest lines coincide** (`step0Game`, Agent B with `Δ₀ᴮ = -1 = -Δ₁ᴮ`). That is exactly the
   case the paper's Step 0 parenthetical wrongly excludes. The finding stands, but an example with
   distinct rest lines would leave a referee nothing to object to. The docstring also overclaims
   slightly ("bounded and away from `0`"; only unboundedness is refuted for skew products).
6. **Many global, geometric claims are not formalised.** None of them is used by Theorem 3.1, but
   the README must list them (section "Not formalised" below). They are:
   - area preservation;
   - Remark 3.1;
   - the index paragraph (p. 17);
   - the global centre and saddle structure and the separatrices (Step 4, the Hessian bullets);
   - "orbits are level sets";
   - the N > 2 paragraph.
7. **Minor items** (details in the last section):
   - duplicated statements under different names;
   - two lemmas named `vLog_le_of_nonpos` with different meanings;
   - an unused `DenseRange` hypothesis in Lemma A.1 and the two mechanisms;
   - the "43%" rounding in `StagHunt.vLog_pos_iff`;
   - `Hessian.quadForm_*` is bare algebra not tied to `H`;
   - `Energy.trace_jac` is true by definition;
   - "footnote to Section 3.2" should read "footnote 7".

Errors in the paper confirmed by the formalisation; the fairness of each is discussed in its own
section below:
- Proposition 3.1's "unique bijective" (wording).
- Corollary 3.2's "so that `μ_B = -μ_A ≠ 0`".
- Corollary 3.1's list of `ℰ`, which misses games with a fully indifferent agent.
- The Step 0 parenthetical, which fails for `Δ₀ = -Δ₁`.
- The Step 0 description of `α`, a gap in the sketch.
- Remark 3.3's "unbounded", which fails in the degenerate case.
- "the strongest relation" (p. 17), which fails in the degenerate case.
- The four sign displays, false under the literal reading only.
- Part III's first sentence, which conflicts with Section 2.4's definition only.

None of them affects Theorem 3.1.

---

## 1. Definition 3.1 (pp. 16-17)

Lean: `VertexPreservingEquiv emb V φ ψ` and `TopologicallyEquivalent emb V φ ψ :=
Nonempty (VertexPreservingEquiv emb V φ ψ)` in `Defs.lean`, generic in a state space `X`, a map
`emb : X → Xbar` (the paper's `𝓜 ⊆ 𝓜̄`) and a vertex set `V ⊆ Xbar`.

### 1.1 Clause by clause

| Printed clause | Lean field | Verdict |
|---|---|---|
| "a homeomorphism `h : 𝓜 → 𝓜`" | `h : X ≃ₜ X` | as stated |
| "maps the unparameterised trajectories of the log-linear flow bijectively onto the trajectories of the linear flow"; formally `h(𝒪(z, φ_Log)) = 𝒪(h(z), φ_Lin)` for all `z`, with `𝒪(z, φ) = {φ(z, t) \| t ∈ ℝ}` | `orbit_eq : ∀ z, h '' range (φ z) = range (ψ (h z))` | as stated. Bijectivity on orbits follows from this and the bijectivity of `h`. Footnote 8 (orbits as point sets) matches `range`. |
| "a continuous function `τ : 𝓜 × ℝ → ℝ`" | `τ_continuous : Continuous (uncurry τ)` (joint continuity) | as stated |
| "for each fixed `z`, `t ↦ τ(z, t)` is strictly increasing with `τ(z, 0) = 0`" | `τ_strictMono`, `τ_zero` | as stated |
| "`h(φ_Log(z, t)) = φ_Lin(h(z), τ(z, t))` for all `z ∈ 𝓜`, `t ∈ ℝ`" | `conj : ∀ z t, h (φ z t) = ψ (h z) (τ z t)` | as stated |
| "h must admit a continuous extension `h̄ : 𝓜̄ → 𝓜̄` satisfying `h̄(z) = z` for every pure-strategy vertex `z` of `𝓜̄`" | `hbar : Xbar → Xbar`, `hbar_continuous`, `hbar_emb : hbar (emb z) = emb (h z)`, `hbar_vertex : ∀ p ∈ V, hbar p = p` | as stated. `h̄` is not required to be injective or a homeomorphism; the paper does not require it either. |

**Nothing in the paper is missing from the Lean, so "equivalent" is not made easier to prove.
Nothing extra is required in the Lean, so "non-equivalent" is not made easier.**

The orbit clause is redundant for flows (`Symmetry.orbit_eq_of_flow`: it follows from the
time-change clauses when `φ`, `ψ` are continuous flows). It is independent of them for arbitrary
maps (`Symmetry.conj_without_orbit_eq`). It forces `τ(z, ·)` onto `ℝ` off rest points
(`Symmetry.surjective_of_orbit_eq`), but not at rest points (`Symmetry.arctanEquiv`,
`arctanEquiv_not_surjective`). Keeping the clause, as printed, is harmless.

### 1.2 Instantiation (a): the model as printed

`X = JointInterior (Fin 2) (Fin 2)`, `Xbar = JointClosure (Fin 2) (Fin 2)`, `emb = jointIncl`,
`V = pureProfiles`, flows `IsSimplexFlow` of `logFit`/`linFit` of `G.A.toMatrix`, `G.B.toMatrix`.

- **𝓜 and 𝓜̄.** `JointInterior` is `{(x, y) | x ∈ 𝓢°₂, y ∈ 𝓢°₂}` and `JointClosure` is
  `{(x, y) | x ∈ 𝓢₂, y ∈ 𝓢₂}`. Both are subtypes of `(Fin 2 → ℝ) × (Fin 2 → ℝ)` with the subspace
  topology of the Euclidean (product) topology, which is the right topology. `JointClosure` is the
  closure of `𝓜`: `jointIncl` is an embedding with dense range (`Transfer.isEmbedding_jointIncl`,
  `Transfer.denseRange_jointIncl`), and `𝓢₂ × 𝓢₂` is closed.
- **Vertices.** `pureProfiles = {p | ∃ i k, p.1.1 = Pi.single i 1 ∧ p.1.2 = Pi.single k 1}` is
  exactly the four pure profiles (`Transfer.val_image_pureProfiles`).
- **Flows.** `IsSimplexFlow fA fB φ` says: `φ z 0 = z`, and `t ↦ φ z t` is an interior solution of
  eq. (3) on all of `ℝ` (two-sided derivatives), with `ẋ = replicatorField (fA x y) x` and
  `ẏ = replicatorField (fB x y) y`.
  - `fA = A ln y` (eq. (5)) or `A y` (eq. (4)) with `A = !![R_A, S_A; T_A, P_A]`.
  - `fB = B ln x` or `B x` with `B = !![R_B, S_B; T_B, P_B]` written from B's perspective (rows are
    B's strategies), as in Section 2.1 ("written from B's perspective ... `y⊤Bx`") and p. 17.
  - The time domain is `ℝ`.
  - `IsSimplexFlow` does not require the group law or continuity, but the flow is unique
    (`Game.existsUnique_simplexFlow_log/_lin`) and jointly continuous
    (`Game.continuous_simplexFlow_log/_lin`). So "for all `φ` with `IsSimplexFlow`" means "for the
    continuous phase flow of eq. (3)" of the paper.

### 1.3 Instantiation (b): log-odds coordinates

`X = ℝ × ℝ`, `Xbar = EReal × EReal` (order topology, `≅ [-∞, ∞]²`), `emb = cemb` (the coercion),
`V = corners` (the four points `(±∞, ±∞)`).

- The flows are `IsPhaseFlow G.fieldLog` and `IsPhaseFlow G.fieldLin`, where
  `fieldLog = decoupled (vLog Δᴬ) (vLog Δᴮ)`, i.e. `(v̇, ẇ) = (v̇_Log^A(w), ẇ_Log^B(v))`.
- `cemb` is an embedding with dense range (`isEmbedding_cemb`, `denseRange_cemb`).
- Flows exist and are unique (`Game.existsUnique_phaseFlow_log/_lin`, `Flow.lean`).

### 1.4 The bridge

- `logOddsHomeo : 𝓜 ≃ₜ ℝ²` is `(x, y) ↦ (ln(x₁/x₂), ln(y₁/y₂))`.
- `logOddsHomeoBar : 𝓜̄ ≃ₜ [-∞, ∞]²` is `ℓ̄ × ℓ̄`, built from Proposition 3.1's `ellBar`.
- `logOddsHomeoBar_jointIncl`: the second extends the first.
- `logOddsHomeoBar_image_pureProfiles`: it maps `pureProfiles` onto `corners`.
- `isSimplexFlow_log_iff`, `isSimplexFlow_lin_iff`: `φ` is a flow of eq. (3) on `𝓜` iff
  `toPlane φ` is a phase flow of `fieldLog`, resp. `fieldLin`. Both are exact `↔`, using the B
  convention via `logFit_sub_eq_vLog`/`linFit_sub_eq_vLin`.
- `topEquiv_simplex_iff`: Definition 3.1 on `(𝓜, 𝓜̄, pureProfiles)` holds iff it holds for the
  conjugates on `(ℝ², [-∞, ∞]², corners)`. This is an instance of the general invariance
  `topologicallyEquivalent_transfer_iff` (`Equivalence.lean`), which needs a homeomorphism of the
  compactifications extending the state-space homeomorphism and mapping `V` onto `V'`.

So `thm_3_1 ↔ thm_3_1_logOdds` is a theorem, and the statement of `thm_3_1` mentions only the
model as printed. **Verdict: as stated.**

### 1.5 Direction

`TopologicallyEquivalent jointIncl pureProfiles φLog φLin` unfolds to
`h(φLog(z, t)) = φLin(h(z), τ(z, t))`, from the log-linear flow to the linear one. This is the
printed direction ("`(𝓜, 𝒳_Log)` is defined as topologically equivalent to `(𝓜, 𝒳_Lin)`").

### 1.6 Satisfiability and non-triviality

- `VertexPreservingEquiv.refl`: every flow is equivalent to itself (`h = id`, `τ = t`, `h̄ = id`).
  The structure can be inhabited.
- `thm_3_1_equiv` / `thm_3_1_equiv_simplex`: it is inhabited for every game of `ℰ`.
- `Sufficiency.exists_game_E_flows_ne`: a game of `ℰ` whose fields differ, whose flows exist, and
  where every pair of flows differs. So sufficiency is not `refl`.
- `Sufficiency.stagHunt_not_identity`: for the Stag Hunt `(5, 0, 3, 3)` an equivalence exists but
  none has `h = id`.
- On the other side, `𝒟` is non-empty (e.g. `sec_3_2_pd_*`, `fig_2_*`) and its flows exist, so
  the necessity direction is not vacuous.

### 1.7 Symmetry

`Symmetry.definition_3_1_not_symmetric`: there are continuous planar fields with phase flows
`φ, ψ` (`flowT`, translation in `v`; `flowS = h_A ∘ flowT ∘ h_A⁻¹`) such that `φ` is equivalent
to `ψ` but `ψ` is not equivalent to `φ`, in the log-odds model with the four corners. I checked
the construction:
- `h_A(v, w) = (v, α_v(w))` has slope `σ(-v)` on `w ∈ [0, 1]`.
- Its continuous extension collapses `{+∞} × [0, 1]` to `(+∞, 0)` and fixes the corners.
- In the reverse direction, the orbits with `w₀ ∈ [0, 1]` share the limit point `(+∞, 0)`, but
  their images would need distinct limit points.

The claim is correct: the relation is directional because `h̄` need only be continuous.

Relevance:
- The example fields are not game fields.
- Theorem 3.1 is worded symmetrically ("The linear and log-linear flows ... are topologically
  non-equivalent"). The Lean proves the partition for both readings (`thm_3_1`, `thm_3_1_rev`), so
  the wording is justified a posteriori. For games, the asymmetry never shows.
- The equivalence built on `ℰ` has `h̄` a homeomorphism and `τ(z, ·)` onto `ℝ`
  (`IsStep5Equiv.hbar_homeomorph`, `τ_surjective`), so it inverts
  (`Symmetry.topologicallyEquivalent_symm_of_injective`).

Suggestion for the paper: either say "`h̄` a homeomorphism of `𝓜̄`" in Definition 3.1, or add one
sentence that the partition does not depend on the direction.

### 1.8 The paragraph after Definition 3.1 (p. 17)

- **"The stricter notion of conjugacy ... does not hold here. Even in games where topological
  equivalence holds, such as the matching-pennies family of Corollary 3.2, ..."**
  - Lean: `zeroSum_no_conjugacy`, `zeroSum_no_conjugacy_rev`, `zeroSum_no_conjugacy_equiv`.
  - Verdict: **stronger**. For unbiased zero-sum games with `μ_A ≠ 0`, no surjective map at all
    conjugates `φ_Log` to `φ_Lin`, no injective map conjugates them the other way, and no
    Definition 3.1 equivalence has `τ = t`.
- **"Equivalence in the sense of Definition 3.1 is therefore the strongest relation that can hold
  between the two models."**
  - Lean: `indifferent_conjugacy`.
  - Verdict: **mismatch (*correction*)**. When both agents are fully indifferent, both flows are
    the identity and the identity is a conjugacy.
  - Fair under the universal reading of "here". The docstring frames it honestly ("not so for every
    game of `ℰ`"). This is a degenerate-case caveat, not an error of substance.

---

## 2. Theorem 3.1 (pp. 18-19)

### 2.1 What is proved

**`thm_3_1`** (`Partition.lean`). For every `G : Game` (a point of `ℝ^{4×2}`) and all
`φLog φLin : 𝓜 → ℝ → 𝓜` with `IsSimplexFlow` for fitness (5) and (4) respectively:

`¬ TopologicallyEquivalent jointIncl pureProfiles φLog φLin ↔ G.InD`.

- `G.InD := G.A.CondP ∨ G.B.CondP`.
- `CondP := 0 < Δ₀Δ₁ ∨ (Δ₀Δ₁ = 0 ∧ Δ₀ ≠ Δ₁)`, with `Δ₀ = T - R`, `Δ₁ = P - S`. This is exactly
  eq. (8) and eq. (7), and `InD` is exactly the printed `𝒟`.
- There is no other hypothesis. **Verdict: as stated.**

The other forms:
- `thm_3_1_existsUnique` packages the existence and uniqueness of the two flows: "the" flows.
- `thm_3_1_rev`: the same partition with the relation read Lin to Log.
- `thm_3_1_logOdds`, `thm_3_1_rev_logOdds`: the same statements in log-odds coordinates.
- `thm_3_1_nonequiv`: the `𝒟` direction alone.
- `thm_3_1_equiv`, `thm_3_1_equiv_simplex`, `thm_3_1_equiv_rev`, `thm_3_1_equiv_simplex_rev`: the
  `ℰ` direction, for all phase flows.
- `thm_3_1_equiv_spec`: the constructed equivalence, with all the properties of `IsStep5Equiv`.

### 2.2 Dependency trace (statements only)

```
thm_3_1  =  thm_3_1_simplex_of_necessity  thm_3_1_nonequiv_logOdds
  ├─ topEquiv_simplex_iff, isSimplexFlow_log_iff, isSimplexFlow_lin_iff      (Transfer; exact ↔)
  ├─ ℰ ⇒ equivalent: thm_3_1_equiv (G, ¬InD, all IsPhaseFlow φLog φLin)
  │    ├─ Sufficiency.exists_energyMatch_of_not_condP (a : Payoffs) (¬CondP) :
  │    │     ∃ α : ℝ ≃o ℝ, r continuous, r ≥ c > 0, α' = r, vLog = r · (vLin ∘ α)
  │    │     └─ Energy.exists_isEnergyMatch (Δ₀Δ₁ < 0)  /  identity for Δ₀ = Δ₁ = 0
  │    ├─ topEquiv_of_match: decoupled fields a₁,b₁ / a₂,b₂; Lipschitz a₂,b₂ field; φ₁ continuous;
  │    │     α, β order isos with α' = rB, β' = rA continuous, bounded below by c > 0;
  │    │     a₁ = rA · a₂∘β, b₁ = rB · b₂∘α  ⇒  TopologicallyEquivalent cemb corners φ₁ φ₂
  │    └─ Game.lipschitzWith_fieldLin, IsPhaseFlow.continuous + Game.lipschitzWith_fieldLog
  └─ 𝒟 ⇒ not equivalent: thm_3_1_nonequiv_logOdds
       = not_equiv_of_normalForms no_equiv_strict no_equiv_half
       ├─ not_equiv_of_normalForms: (∀ G, 0<Δ₀ᴬ → 0<Δ₁ᴬ → ∀ flows, ¬Eq) → (∀ G, Δ₀ᴬ=0 → 0<Δ₁ᴬ →
       │     ∀ flows, ¬Eq) → ∀ G ∈ 𝒟, ∀ flows, ¬Eq     (relabelling: relabelA/relabelB/exchangeAgents)
       ├─ no_equiv_strict : ∀ G, 0 < Δ₀ᴬ → 0 < Δ₁ᴬ → ∀ φLog φLin phase flows, ¬ Eq φLog φLin
       └─ no_equiv_half   : ∀ G, Δ₀ᴬ = 0 → 0 < Δ₁ᴬ → ∀ φLog φLin phase flows, ¬ Eq φLog φLin
            (both use Lemma A.1 and the two mechanisms of LimitTransport.lean, generic over an
             embedding with dense range into a Hausdorff Xbar; discharged by isEmbedding_cemb etc.)
```

- The glue lemmas `thm_3_1_of_necessity` and `thm_3_1_simplex_of_necessity` take the necessity
  direction as an explicit hypothesis `hnec`. It is discharged in `Partition.lean` by
  `thm_3_1_nonequiv_logOdds`, which has no hypothesis beyond `G.InD` and the flows.
- The normal forms are exactly the printed ones: "`Δ₀ᴬ, Δ₁ᴬ > 0`" and "`Δ₀ᴬ = 0 < Δ₁ᴬ`", Agent B
  arbitrary (p. 36).
- The `variable` lines with hypotheses at `NecessityStrict.lean` lines 717 and 915 add exactly
  these normal-form hypotheses to internal main-branch lemmas. They are visible in `#check` and are
  not hidden assumptions.

**`#print axioms`** of `thm_3_1`, `thm_3_1_rev`, `thm_3_1_logOdds`, `thm_3_1_rev_logOdds`,
`thm_3_1_existsUnique`, `thm_3_1_characterisations`, `thm_3_1_equiv_spec`,
`thm_3_1_equiv_simplex(_rev)`, `thm_3_1_nonequiv` gives `[propext, Classical.choice, Quot.sound]`.

### 2.3 Quantifiers

- Both directions are stated "for all phase flows" (`∀ φLog φLin, IsPhaseFlow … → …` or
  `IsSimplexFlow`).
- Since the flows exist and are unique, this is the same as the printed "the flows", and it is not
  vacuous.
- The necessity direction is "no equivalence exists" (`¬ Nonempty`), for every `h`, `τ`, `h̄`.

### 2.4 The rest of the statement and the text after it

- "The entire parameter space ... is thereby partitioned ... `ℰ` ... containing topologically
  equivalent flows": as stated (`thm_3_1_equiv_simplex`).
- The meaning of `𝒫_i` and the characterisations of `𝒟`: items 22-27 below
  (`thm_3_1_characterisations`, `Characterisation.lean`).
- The proof sketch (pp. 19-20): items 28-29.

---

## 3. Statement by statement, in the order of the paper

### Section 3 opening and Section 3.1 (pp. 14-15)

1. **Benchmark, pp. 14-15** ("every Nash equilibrium is a rest point ... every strict Nash
   equilibrium is asymptotically stable ... Folk Theorem ... a strictly dominated strategy is a
   fixed point, though an unstable one"). Lean: none. *not found*. Cited background [2].
2. **p. 15, "the open simplex `𝓢°₂` maps onto the whole real line".** `LogOdds.ellHomeo`
   (`LogOdds.lean`). *as stated* (in fact a homeomorphism).
3. **Proposition 3.1, p. 15, "extends to a unique bijective map `ℓ̄`".** `prop_3_1_not_unique`,
   `prop_3_1` (`LogOdds.lean`). *mismatch (correction)*. Exactly two bijective extensions
   exist (`ℓ̄`, and `ℓ̄` with `±∞` exchanged, `ellBarSwap`). The correction says `ℓ̄` is the unique
   *continuous* extension and it is bijective. Fair and minimal; see Section 4.
4. **Proposition 3.1: the three-case formula, bijectivity, and (proof) the homeomorphism.**
   `prop_3_1` parts 1-4, `ellBarHomeo_apply`. *stronger*. `ℓ̄` is a homeomorphism
   `𝓢₂ ≃ [-∞, ∞]`. `ellBar` takes `log` only on `0 < x₁ < 1`, so the `log 0` convention is never
   used.
5. **Proof of Proposition 3.1, last sentence** ("Any trajectory that diverges to infinity ... maps
   to a boundary equilibrium"). `LogOdds.tendsto_ell_atTop_iff/_atBot_iff`,
   `tendsto_incl_iff_atTop/_atBot`. *weaker*. Only per agent (`v → ±∞` iff `x₁ → 1`, resp. `0`).
   "Equilibrium" (rest point) and the joint state are not addressed. The printed sentence is
   itself loose.

### Section 3.2 (pp. 16-25)

6. **p. 16, "Consider the continuous phase flows `φ_Lin, φ_Log : 𝓜 × ℝ → 𝓜`".**
   `Game.existsUnique_simplexFlow_log/_lin`, `Game.continuous_simplexFlow_log/_lin`
   (`Sufficiency.lean`). *as stated* for `2 × 2`; the general `n × m` case is not formalised.
7. **Footnote 7, p. 16** (the phase flow; "Both flows are complete ... each velocity component
   grows at most linearly in the opponent's coordinate"). `exists_phaseFlow`,
   `existsUnique_phaseFlow`, `Game.existsUnique_phaseFlow_log/_lin`,
   `IsPhaseFlow.eq_of_solution(_Ioo/_Ici/_Iic)`, `IsPhaseFlow.continuous`, `map_add` (`Flow.lean`);
   `abs_vLog_le` (`Softplus.lean`). *as stated*. Every solution on an interval agrees with the
   global flow, and `|v̇_Log(w)| ≤ (|Δ₀| + |Δ₁|)(|w| + ln 2)`.
8. **Definition 3.1, pp. 16-17.** `VertexPreservingEquiv`, `TopologicallyEquivalent`. *as stated*
   (Section 1).
9. **Footnote 8, p. 16** (orbits as point sets). `orbit_eq` uses `Set.range`. *as stated*.
10. **p. 17, conjugacy "does not hold here" (matching-pennies family).** `zeroSum_no_conjugacy*`.
    *stronger* (Section 1.8).
11. **p. 17, "the strongest relation that can hold".** `indifferent_conjugacy`.
    *mismatch (correction)*, degenerate case (Section 1.8).
12. **p. 17, the game as a point `(R_i, S_i, T_i, P_i) ∈ ℝ^{4×2}` with `A`, `B` as displayed.**
    `Payoffs`, `Game`, `Payoffs.toMatrix` (`Defs.lean`). *as stated*.
13. **p. 17, "orthogonally decoupled: ... `v̇` depends only on `w`, and `ẇ` only on `v`".**
    `Reduction.linFit_sub_eq_vLin`, `logFit_sub_eq_vLog`, `linFit_sub_sig_B`, `logFit_sub_sig_B`,
    `isCoupledSolution_iff`, `isLin/LogSolution_iff`, `_univ_iff(_field)`. *as stated*, with the B
    convention.
14. **p. 17, "`ẋ₁ = x₁(1 - x₁)v̇` ... its sign is set by `y₁` alone".**
    `Reduction.replicatorField_zero_eq`, `mul_one_sub_pos`, `sign_xdot_lin`, `sign_xdot_log`.
    *as stated*.
15. **p. 17, the nullcline / quadrant / index paragraph** ("slicing the state space into
    rectangular quadrants ... index −1 ... +1"). None. *not found*.
16. **p. 18, "`ẋ₂ ∝ (Ay)₂ - (Ay)₁`", evaluated at `y₂ → 0`, `y₂ → 1`.**
    `Reduction.replicatorField_one`, `tendsto_vLin_atTop` (`→ -Δ₀`), `tendsto_vLin_atBot`
    (`→ -Δ₁`). *as stated*.
17. **Definition 3.2, eq. (7), p. 18** (and "incentive to play Strategy 2 when the opponent plays
    pure Strategy 1 ... pure Strategy 2"). `Payoffs.Δ₀`, `Payoffs.Δ₁`;
    `Reduction.boundary_incentive_zero/_one`. *as stated*.
18. **p. 18, gauge sentence** ("Subtracting `T_i` from the first column ... leaves
    `diag(-Δ₀ⁱ, Δ₁ⁱ)`"). `Reduction.gauge_toMatrix`, `gauge_toMatrix_offDiag`, `linFit_gauge_sub`,
    `logFit_gauge_sub`. *as stated*.
19. **p. 18, the two displayed velocities `v̇_Lin`, `v̇_Log`.** `Reduction.linFit_sub`,
    `logFit_sub`; `vLin`, `vLog`, `Game.fieldLin/fieldLog`. *as stated*.
    - `logFit_sub` holds for all `y ∈ ℝ²`, but it is an identity with the same `Real.log` terms on
      both sides, so it is not convention-dependent.
    - `vLog` takes `log` of `σ(w)` and `1 - σ(w)` only, both in `(0, 1)`.
20. **Theorem 3.1, p. 18.** `thm_3_1` (+ `thm_3_1_existsUnique`, `thm_3_1_rev`). *as stated*
    (Section 2).
21. **Theorem 3.1, p. 19, "`ℰ` ... containing topologically equivalent flows".**
    `thm_3_1_equiv_simplex`. *as stated*.
22. **p. 19, "The branch `Δ₀ⁱΔ₁ⁱ > 0` says that agent `i` has a strictly dominant pure strategy
    (Strategy 2 when both differentials are positive, Strategy 1 when both are negative)".**
    `Characterisation.mul_pos_iff_exists_strictlyDominant`, `strictlyDominant_one_iff`,
    `strictlyDominant_two_iff`. *as stated*.
23. **p. 19, "the branch `Δ₀ⁱ·Δ₁ⁱ = 0 ∧ Δ₀ⁱ ≠ Δ₁ⁱ` says that agent `i` has a weakly but not
    strictly dominant pure strategy".** `Characterisation.branch_weak_iff` (Section 2.4's weak
    dominance `RowDominates`), `branch_weak_or_excluded_iff` (the `≥` reading). *as stated*.
24. **p. 19, "the excluded case `Δ₀ⁱ = Δ₁ⁱ = 0` is full payoff indifference".**
    `branch_excluded_iff`. *as stated*.
25. **p. 19, "`𝒟` = {games in which some agent has a weakly dominant pure strategy, excluding full
    payoff indifference}".** `thm_3_1_characterisations` (1st conjunct),
    `Characterisation.inD_iff_exists_weaklyDominant`. *as stated*. `RowDominates` has "at least one
    strict inequality", which excludes full indifference.
26. **p. 19, "Equivalently, `𝒟` is the set of games with no interior rest point under either
    model".** `thm_3_1_characterisations` (2nd and 3rd conjuncts),
    `inD_iff_not_exists_interiorRestPoint_lin/_log`. *stronger*. It holds for each model
    separately, for eq. (3) on `𝓜` directly. `IsInteriorRestPoint` is: `x, y` in the open
    simplices, both right-hand sides of eq. (3) zero, B's matrix from B's perspective.
27. **p. 19, "The log-linear substitution has no topological effect wherever an interior
    equilibrium exists to pin the flow".** Composition of `thm_3_1` and item 26. *as stated*, by
    composition; there is no single theorem.
28. **Proof sketch, necessity (p. 19).** Appendix A, Part I items (103-133 below). *as stated*.
29. **Proof sketch, sufficiency (pp. 19-20)** ("Both flows therefore share their global orbit
    structure, a centre when ... mixed and a saddle when they match. Transporting each nullcline
    quadrant ... extends to the closed square fixing every vertex. Fully indifferent agents are
    handled separately by a skew-product construction"). `thm_3_1_equiv_spec`. *weaker*.
    - The equivalence and its vertex-fixing extension are proved, by a global product map rather
      than quadrant by quadrant.
    - "share their global orbit structure, a centre ... a saddle" is not formalised (items 152-156).
    - The skew product is replaced by `β = id`.
30. **p. 20, "One agent satisfying `𝒫_i` is enough to place the game in `𝒟`. An equivalence must
    preserve both agents' flow orientations at once ...".** `Game.InD` is a disjunction; `thm_3_1`.
    *as stated*.
31. **Remark 3.1, p. 20** (cross-section, parallelisability, unrestricted homeomorphism to the
    constant flow, "Without the vertex-preserving requirement ... `𝒟` would lose its
    strict-dominance interior entirely"). None (grep "Remark 3.1": no hit). *not found*. Only the
    ingredient "velocities bounded away from zero" exists, as internal lemmas (`vLog_ge_of_nonneg`,
    `NecessityStrict.vLin_le_neg_min`). This remark is the paper's justification of the vertex
    clause of Definition 3.1, so it is a notable gap for the README.
32. **Corollary 3.1, Set `𝒟`, p. 20** (strict-dominance games, PD, Deadlock, Harmony;
    `Δ₀ⁱΔ₁ⁱ > 0`; every game in `𝒟` has a weakly dominant strategy).
    `Characterisation.mul_pos_of_strictlyDominant`, `inD_of_exists_strictlyDominant`,
    `inD_of_prisonersDilemma/_deadlock/_harmony`, `exists_weaklyDominant_of_inD`. *as stated*.
33. **Corollary 3.1, Set `ℰ`: classes (1)-(3) lie in `ℰ` and "Equivalence holds", pp. 20-21.**
    `not_inD_of_coordination`, `not_inD_of_antiCoordination`, `not_inD_of_cyclic` (A coordinates,
    B anti-coordinates, as printed), `mpGame_isCyclic`, with `thm_3_1_equiv`. *as stated*;
    "Equivalence holds" by composition.
34. **Corollary 3.1, "The interior saddle is preserved".** `Sufficiency.corollary_3_1_restPoint`.
    *weaker*. It proves that each field has a unique rest point, every equivalence maps `z*_Log` to
    `z*_Lin`, the Jacobian determinants have the same sign, and both are negative for matching
    types. "Saddle" therefore means saddle of the linearisation; the separatrices are not proved.
    The docstring says so.
35. **Corollary 3.1, "Set `ℰ` ... consists of (1) ..., (2) ..., (3) ...".**
    `Characterisation.not_inD_iff` (exact description), `exists_not_inD_outside_classes`.
    *mismatch (correction)*, only partly fair. See Section 4 and Section 6.
36. **Proposition 3.2, p. 21.** `prop_3_2` (`Representability.lean`). *as stated*.
    `ConvRepresentable` uses strictly positive probability vectors (forced: the logs must be real).
37. **Proposition 3.2, "Consequently `𝒟` is exactly the set of games in which some agent's linear
    fitness [has] no conventional Bayesian representation, and on `ℰ` every agent's does".**
    `prop_3_2_consequence`. *as stated*. "[has]" replaces "admits" because of the project's banned
    substring, and the docstring flags this.
38. **Proof of Proposition 3.2, p. 21, every step** (`Δ₀ = Δ₁ = 0`; `Δ₀ = Δ₁ ≠ 0` inconsistent;
    `det M = e^{R+P} - e^{S+T}` with the sign of `Δ₁ - Δ₀`; Cramer's numerators `e^P - e^S`,
    `e^R - e^T`; the three sign cases). `Representability.det_expMat_toMatrix`,
    `sign_det_expMat_toMatrix`, `det_ne_zero_of_ne`, `cramer_toMatrix`, `sign_cramer_numerators`,
    `case_both_zero`, `case_equal_nonzero`, `case_opposite`, `case_same_sign`, `case_one_zero`,
    `prop_3_2_direct`. *as stated*.
39. **p. 21, "Together with Proposition 2.1, ... exactly the games on which the two flows are
    topologically non-equivalent".** `prop_3_2_consequence` + `thm_3_1`. *as stated*, by
    composition.
40. **p. 22, "Proposition 3.2 is the case `m = 2` of Corollary 2.1, since ... `(R - T, S - P) =
    (-Δ₀, -Δ₁)`".** `Representability.toMatrix_row_sub`, `rowDiff_iff`; `prop_3_2` is proved from
    `cor_2_1`. *as stated*.
41. **p. 22, the `3 × 3` game of Remark 2.1** (the uniform opponent equalises payoffs: an interior
    rest-point condition with no representation). `remark_2_1_equalises`,
    `remark_2_1_rest_point_lin`, `remark_2_1_not_convRepresentable`. *as stated*, at agent level as
    printed.
42. **Remark 3.2, p. 22**: the two nullcline formulas; `r_i > 0`; `y₁^Lin = r/(1 + r)`;
    `r = (1 + r)^{1-r}`; `g' > 0`, unique zero at `r = 1`; coincidence iff `Δ₀ = -Δ₁`; barycentre;
    the zero locus of `η`. `Displacement.vLin_eq_zero_iff`, `uLog_eq_zero_iff_rpow`,
    `vLog_eq_zero_iff_rpow(_eq)`, `ratio_pos`, `linNullcline_eq`, `uLog_linNullcline_eq_zero_iff`,
    `hasDerivAt_g`, `deriv_g_pos`, `g_strictMonoOn`, `g_eq_zero_iff`, `nullclines_coincide_iff`,
    `zeroSets_eq_iff`, `barycentre`, `eta_eq_zero_iff`, `nullclines_coincide_iff_eta`. *as stated*.
43. **Remark 3.2, "generically (for almost all payoffs) differ"; "a measure-zero hyperplane";
    "the dynamics (9) linearise".** The exact condition `Δ₀ = -Δ₁` only. *weaker*. The measure-zero
    statement is not proved. Linearisation when `η = 0` is immediate from `Reduction.vLog_eq_eq9`
    but not stated.
44. **Remark 3.2, Stag Hunt `(5, 0, 3, 3)`**: `Δ₀ = -2`, `Δ₁ = 3`, `η = -1/4`,
    `y₁^Nash = 0.600`, `y₁² = (1 - y₁)³`, `y₁† ≈ 0.430`. `StagHunt.Δ₀_eq`, `Δ₁_eq`, `η_eq`,
    `vLin_eq_zero_iff_three_fifths`, `linRestPoint_nash`, `uLog_eq_zero_iff`,
    `vLog_eq_zero_iff_sq_eq_cube`, `existsUnique_root`, `yDagger_bounds`
    (`0.4301 < y† < 0.4302`), `yDagger_approx`. *stronger* (unique root, four decimals).
45. **Remark 3.2, "43% confidence that the opponent hunts stag suffices to commit to stag, rather
    than 60%".** `StagHunt.vLog_pos_iff`, `vLin_pos_iff`. *as stated* up to rounding. Exactly 43%
    is below `y† > 0.4301`, so it does not literally suffice (nit, in both the paper and the
    docstring).
46. **p. 23, "Hare remains risk-dominant, since `|Δ₁| = 3 > |Δ₀| = 2`".** `hare_riskDominant`,
    `hare_riskDominant_product`. *as stated* (numeric; there is no general risk-dominance
    predicate).
47. **p. 23, `φ(u) = 2 ln u - 3 ln(1 - u)`; `d/dt(x₁ + y₁) = -x₁y₁ ln(x₁y₁) > 0`;
    `φ_Lin(u) = 5u - 3`, giving `-x₁y₁ < 0`.** `StagHunt.vLog_eq_φ`, `vLin_eq_φLin`,
    `replicator_log/_lin`, `antidiagonal_log/_lin`, `deriv_antidiagonal_log/_lin`. *as stated*.
48. **p. 23, log-linear basin argument** ("every trajectory crosses the anti-diagonal upward ...
    the stable manifold of the saddle never meets its open segment. The separatrix therefore lies
    below the anti-diagonal, touching it only at the off-diagonal vertices, and the basin of mutual
    Stag contains the open triangle above the anti-diagonal together with a band below it, i.e.
    more than half of the square"). `log_above_antidiagonal(_sigmoid)`,
    `phaseFlow_log_above_antidiagonal`, `logSaddle_below`, `log_not_tendsto_saddle`,
    `log_stableSet_below`, `log_band`, `triangle_subset_stagBasin`, `band_subset_stagBasin`,
    `basin_volume_gt_half`. *weaker*.
    - The basin claims are proved, and are stronger (an explicit band; measure `> 1/2` for every
      phase flow), in log-odds coordinates (documented DEVIATION).
    - Not stated: the separatrix as a curve, and "touching it only at the off-diagonal vertices".
49. **p. 23, the linear reversal** ("the containment reverses, and the risk-dominant equilibrium
    attracts the majority"). `lin_below_antidiagonal`, `lin_band`, `linSaddle_above`,
    `lin_not_tendsto_saddle`, `lowerTriangle_subset_hareBasin`, `band_subset_hareBasin`,
    `hareBasin_volume_gt_half`. *as stated*.
50. **p. 23, "the Folk Theorem ... fails for the log-linear model: its interior rest points are
    generically not Nash equilibria".** `Displacement.logRestPoint_isNash_iff`,
    `nash_isLogRestPoint_iff`, `StagHunt.logRestPoint_not_nash`, `nash_not_logRestPoint`.
    *weaker*. Proved on the stratum where both `Δ₀ⁱΔ₁ⁱ < 0`: Nash iff `η_A = η_B = 0`. There is no
    measure statement (documented DEVIATION).
51. **p. 23, "on `ℰ` the substitution preserves the topology but moves the mixed equilibrium, the
    basin boundary, and the induced risk-dominance threshold".** The Stag Hunt instance, plus
    item 42. *weaker* (instance only).
52. **pp. 23-24, the caveat paragraph** ("Restoring the omitted combinatorial coefficient ... no
    finite row constant alters"). None. *not found*.
53. **Figure 1 caption, p. 24.** `StagHunt.game_not_inD`, `log/lin_diagonal_invariant`, and items
    44-49. *weaker*. Not proved: "the invariant diagonal is the unstable manifold", and the
    separatrix between the off-diagonal vertices.
54. **p. 25, "In a Prisoner's Dilemma (`Δ₀ > 0, Δ₁ > 0`) ... `f_C - f_D` is strictly positive
    everywhere in the interior".** `sec_3_2_pd_velocity_pos` (`NecessityStrict.lean`).
    *as stated*.
55. **p. 25, Harmony: "both logarithmic terms are negative, so `v̇_Log < 0` everywhere".** Only the
    internal lemma `NecessityStrict.vLog_le_of_nonpos`. *as stated* (as a lemma; no `sec_3_2_*`
    statement).
56. **p. 25, "carries every interior orbit of the Prisoner's Dilemma to mutual cooperation and
    every interior orbit of the Harmony game to mutual defection".** `sec_3_2_pd_log`,
    `sec_3_2_harmony_log`, `sec_3_2_pd_log_simplex`, `sec_3_2_harmony_log_simplex`. *stronger*.
    - The flow versions hold for every phase flow and give the single-corner limit set.
    - The simplex versions hold for every interior solution on `[t₀, ∞)`.
    - Only the signs of the `Δ`s are needed.
    - Existence: `NecessityStrict.exists_isLogSolution/_isLinSolution`.
57. **p. 25, "The dominant strategy is inverted in every strict-dominance game—this is the
    two-action instance of the general Proposition 2.3".** `sec_3_2_pd_velocity_pos`,
    `Symmetry.normalForm_velocities`, `Symmetry.vLog_neg_coeffs`. *weaker*. The `Δ₀, Δ₁ < 0` case is
    not stated on its own, and the qualitative sentences (Cromwell's rule, bounded precision) are
    not formalised.
58. **Figure 2 caption, p. 26: "Under linear fitness every interior trajectory converges to mutual
    defection at (0,0) ... log-linear ... to mutual cooperation at (1,1)".** `fig_2_lin`,
    `fig_2_log` (`pdFig2 = (3, 0, 5, 1)`). *as stated*, with existence.
59. **Figure 2 caption: "orbits are level sets of the conserved quantity of each model (Appendix
    A, Step 4)"; attractor and repeller markers.** None. *not found*.

### Section 3.3 (pp. 25-27)

60. **p. 25, `ln y₁ = (s + w)/2`, `ln y₂ = (s - w)/2`, and
    `v̇ = ½(Δ₁ - Δ₀)w - ½(Δ₀ + Δ₁)s`.** `log_sigmoid_eq_half`, `log_one_sub_sigmoid_eq_half`,
    `vLog_eq_half_sum` (`Hamiltonian.lean`); duplicate `Reduction.vLog_eq_half`. *as stated*.
61. **p. 27, `s̃(w) = ln(y₁y₂) = w - 2 ln(1 + e^w)`.** `sTilde` (`Defs.lean`),
    `sTilde_eq_log_mul`, `sTilde_eq_log_add_log`; duplicate `Reduction.sTilde_eq_log_add`.
    *as stated*.
62. **eq. (9).** `vLog_eq_eq9`, `Game.fieldLog_eq_eq9`; duplicates `Reduction.vLog_eq_eq9`,
    `Reduction.fieldLog_eq_eq9`. *as stated*, with the B convention.
63. **eq. (10)** (`μ = (Δ₁ - Δ₀)/4`, `η = -(Δ₁ + Δ₀)/4`). `Payoffs.μ`, `Payoffs.η`.
    *as stated* (definitions).
64. **p. 27, `μ` "the interaction curvature: it measures how the agent's incentive changes with
    the opponent's mixture".** None (closest: `vLin_eq_rem33`). *not found* (interpretive).
65. **p. 27, `η` "a constant pull towards the first strategy (`η < 0`) or the second (`η > 0`)".**
    `bias_term_pos_of_η_neg`, `bias_term_neg_of_η_pos`, `Hamiltonian.sTilde_neg`. *as stated*:
    constant sign, not constant size, as the docstring says.
66. **p. 27, "The bias pulls towards cooperation in the Prisoner's Dilemma, where `T > R > P > S`".**
    `Payoffs.η_neg_of_PD`, `bias_term_pos_of_PD`. *stronger* (needs only `T > R`, `P > S`).
67. **p. 27, "When both agents' biases vanish ..., the system (9) is linear and has explicit
    solutions".** `Game.fieldLog_of_unbiased`, `Game.fieldLog_isLinear_iff`. *weaker*. Linearity is
    proved; explicit solutions only for the unbiased zero-sum subfamily (`ZeroSum.rotFlow`).
68. **p. 27, "If either bias is non-zero, its term `s̃` makes the system non-linear".**
    `Game.fieldLog_isLinear_iff`, `Game.fieldLog_isAffine_iff`, `sTilde_not_affine`. *stronger*
    (an iff, and not even affine).

### Section 3.4 (pp. 27-32)

69. **p. 27, zero trace: "`∇·𝒳_Log = ∂v̇/∂v + ∂ẇ/∂w = 0 + 0 = 0`".** `Game.jacobian_fieldLog`,
    `Game.partial_fieldLog_diag`, and the `_fieldLin` versions. *stronger* (also for `𝒳_Lin`,
    with the Jacobian explicit).
70. **p. 28, "The flow therefore preserves area in the `(v, w)` plane".** None (DEVIATION: no
    Liouville theorem in Mathlib). *not found*.
71. **p. 28, "and no interior rest point can be asymptotically stable".**
    `Game.not_isAsymptoticallyStable_log/_lin`, `Game.not_attractsNhd_log/_lin`,
    `Game.no_attractor_log/_lin`; `Hamiltonian.IsAsymptoticallyStable`, `Hamiltonian.AttractsNhd`.
    *stronger*.
    - The definition is the standard one: Lyapunov stability for `t ≥ 0` (`∀ε ∃δ`), plus the
      existence of a neighbourhood whose points tend to `z`.
    - The Lean refutes the attraction part alone, at every point of `ℝ²`, for every phase flow,
      in both models.
    - The proof goes via conservation of `H` and uniqueness, not via area (documented DEVIATION).
    - It is stated in log-odds coordinates only. Asymptotic stability is a topological property,
      so this is harmless.
72. **p. 28, "A divergence-free field on the plane admits a global stream function (a function
    whose level curves are the orbits), so a Hamiltonian exists".** None as a general fact;
    superseded by the explicit `H`. *not found*. Only "orbit ⊆ level set" is proved; "level curves
    are the orbits" is not, and is false literally at a saddle level.
73. **Proposition 3.3, p. 28.** `prop_3_3`; also `Game.hamLog_conserved_flow/_curve`,
    `hasDerivAt_dilog_neg_exp`, `hasDerivAt_STilde`, `STilde_unique`,
    `Game.hasDerivAt_hamLog_w/_v`. *as stated*.
    - It proves `d/dz Li₂(-e^z) = -ln(1 + e^z)`, `S̃' = s̃`, that every antiderivative of `s̃` is
      `S̃ + c`, both canonical equations, and conservation along every all-time solution of (9).
    - **On `dilog`:** `dilog x = -∫₀ˣ ln(1 - t)/t dt` is the classical real dilogarithm for
      `x ≤ 1`, and `dilog_zero`, `hasDerivAt_dilog` (`x < 1`, `x ≠ 0`) and `hasDerivAt_dilog_zero`
      pin it down as `Li₂` on `(-∞, 1)`.
    - It is used only at `-e^z ∈ (-∞, 0)`. The value `0/0 = 0` at `t = 0` is one point, handled
      almost everywhere (`Hamiltonian.dilog_eq_integral_ker`).
    - At `x = 1` the integrand is integrable. For `x > 1`, `Real.log` gives `log|1 - t|`, which
      is still integrable, so the formula yields `Re Li₂(x)` rather than junk. This is never used
      and is excluded by the docstring's domain `(-∞, 1]`. The docstring could say so.
    - There is no convention trap.
74. **Proof of Proposition 3.3** (`∂H/∂w = 2μ_A w + 2η_A s̃(w) = v̇`, `-∂H/∂v = ẇ`). `prop_3_3`,
    conjunct 4. *as stated*.
75. **p. 28, `H = g_A(w) - g_B(v)` with `g_A = μ_A w² + 2η_A S̃(w)`.** `Game.hamLog_eq_gPot`,
    `Hamiltonian.hasDerivAt_gPot`. *as stated*. The identity with Step 4's `g` is implicit
    (both are antiderivatives of `v̇_Log`).
76. **p. 28, `s̃'(w) = y₂ - y₁`; `g_A'' = 2μ_A + 2η_A s̃' = Δ₁y₁ - Δ₀y₂ = 2μ̂_A`.**
    `Hamiltonian.hasDerivAt_sTilde`, `hasDerivAt_vLog_eq_mu_eta`, `hasDerivAt_vLog_muHat`.
    *as stated*.
77. **p. 28, "The Hessian of `H` at an interior fixed point is `diag(-2μ̂_B, 2μ̂_A)`".**
    `Game.hessian_hamLog`, `Game.hessian_hamLog_partials`, `Game.hasFDerivAt_hamLog`. *stronger*
    (at every point).
78. **p. 29, `μ̂_A = ½(Δ₁y₁* - Δ₀y₂*)`.** `muHat_eq_half`. *as stated*.
79. **p. 29, "On the complement set `ℰ` (where `Δ₀Δ₁ < 0`), for a coordination-type agent ...
    both terms in `μ̂_A` are positive ... anti-coordination ... negative".**
    `muHat_terms_pos_of_coord`, `muHat_terms_neg_of_anti`. *as stated*. `Hessian.of_not_condP`
    correctly notes that `ℰ` also contains fully indifferent agents, so "(where `Δ₀Δ₁ < 0`)" is
    inexact.
80. **p. 29, "`μ̂_A` shares the sign of `Δ₁ - Δ₀` on `ℰ`. The bias `η` ... cannot invert its
    sign".** `sign_muHat_of_E`, `sign_muHat_of_not_condP`. *stronger* (all of `ℰ`, all points).
81. **p. 29, "matching coordination types strictly yield a saddle (`μ̂_Aμ̂_B > 0`) and mixed types
    strictly yield a centre (`μ̂_Aμ̂_B < 0`)".** `muHat_mul_pos_of_matching`,
    `muHat_mul_neg_of_mixed`, `muHat_mul_ne_zero_of_E`, `Game.rest_point_saddle_or_centre`.
    *weaker*. The sign of the product is proved, but saddle and centre only for the linearisation
    (eigenvalues).
82. **Bullet 1, p. 29** ("The Hessian is indefinite. Level sets near `(v*, w*)` are hyperbolas;
    trajectories are open, and the fixed point is a saddle"). `Hessian.quadForm_indefinite`,
    `Hessian.eigen_saddle`. *weaker*.
    - Indefiniteness is proved, but as bare algebra on `(mA, mB)`, not tied to `H`.
    - Hyperbolas, open trajectories and the nonlinear saddle are not proved.
83. **Bullet 2, p. 29** ("The Hessian is definite. Level sets are ellipses ... closed periodic
    orbits. The fixed point is a conservative centre"). `Hessian.quadForm_definite`,
    `Hessian.eigen_centre`. *weaker*. Definiteness and purely imaginary eigenvalues only; ellipses
    and closed orbits only for the unbiased zero-sum family.
84. **Bullet 3, p. 29** (a singular Hessian only in the fully degenerate case; a continuous
    manifold of equilibria). `Game.singular_hessian_at_rest`, `fully_indifferent_of_singular`,
    `entropy_condition_of_singular`, `negEntropy_neg`, `Game.rest_line_of_indifferent`. *as stated*.
    `entropy_condition_not_required` shows that the intermediate step "it requires
    `y₁* ln y₁* + y₂* ln y₂* = 0`" needs `(Δ₀, Δ₁) ≠ (0, 0)`. That is a literal reading, honestly
    labelled.
85. **p. 29, "Games with non-zero equal incentives (`Δ₀ = Δ₁ ≠ 0`) satisfy condition `𝒫_i` (8) and
    have no interior fixed point".** `Payoffs.condP_of_equal`, `vLog_ne_zero_of_equal`,
    `Game.no_rest_of_equal`. *as stated*.
86. **p. 29, "the identity `μ_B = -μ_A` reduces the Hamiltonian to ...
    `H ∝ ‖v - v*‖² + ‖w - w*‖²`".** `zeroSum_hamLog_eq`, `cor_3_2_mu_B`. *as stated*.
87. **p. 29, "The orbits are circles centred on the equilibrium".**
    `zeroSum_log_orbit_eq_circle`. *stronger* (each orbit is the whole circle, for every phase
    flow).
88. **p. 29, "They correspond to closed periodic orbits on the simplex because the log-odds map is
    a homeomorphism, preserving the interior centre on Set `ℰ`".** `cor_3_2_not_InD`; periodicity
    in `ℝ²` (`cor_3_2`). *weaker* (not restated on `𝓜`, though `Transfer.lean` would give it).
89. **p. 29, linear zero-sum dynamics conserve "the sum of Kullback-Leibler divergences to the
    equilibrium".** `zeroSum_hamLin_eq_klSum`. *weaker* (only the unbiased zero-sum family,
    equilibrium at the barycentre).
90. **p. 29, the KL sum "is not conserved by the log-linear flow".**
    `zeroSum_klSum_not_conserved_log`. *as stated* (every non-constant solution, `μ_A ≠ 0`).
91. **p. 29, "In log-odds coordinates the sum equals `ln cosh(v/2) + ln cosh(w/2)`".**
    `zeroSum_klDiv_eq`, `ZeroSum.klSum_eq`. *as stated*.
92. **p. 29, "which is not constant along the circular orbits".**
    `zeroSum_klSum_not_const_on_circle`. *as stated*.
93. **p. 30, structural instability** ("an arbitrarily small perturbation ... can tip every closed
    orbit into a spiral. Payoff perturbations cannot do this ... Perturbations that add
    self-dependence ..."). `Hessian.eigen_centre` only; "payoff perturbations cannot" follows from
    `Game.no_attractor_log`. *not found* (in the main part).
94. **Corollary 3.2, p. 30** (Isochronous zero-sum cycling). `cor_3_2`, `cor_3_2_degenerate`,
    `cor_3_2_min_period`, `cor_3_2_mu_B`, `cor_3_2_unbiased_iff`, `cor_3_2_family`, `cor_3_2_mu_A`,
    `cor_3_2_not_InD`. *mismatch (correction)*.
    - The hypothesis `μ_A ≠ 0` (equivalently `R_A ≠ S_A`) is added, because "so that
      `μ_B = -μ_A ≠ 0`" is not a consequence.
    - With it, the result is stronger than printed: the field; `v̈ = -4μ_A² v`; the explicit
      rotation is the flow and every all-time solution is a rotation; the return times along a
      non-constant solution are exactly the multiples of `π/|μ_A|`; the unique rest point.
    - `deriv` is applied only to differentiable functions. Fair and minimal (Section 4).
    - The naming issue is in Section 6.
95. **Corollary 3.2, linear part: "its period varies with amplitude and diverges as orbits approach
    the boundary".** `zeroSum_linear_return_time_ge`, `zeroSum_linear_periodic`. *weaker*.
    - Only for orbits through `(r, 0)`, `r > 0`: such an orbit is periodic with every period at
      least `2r/|μ_A|`.
    - That every non-constant orbit crosses the positive `v`-axis is not proved, and there is no
      period formula.
96. **Corollary 3.2, "a log-evidence integrator ... cycles at the fixed rate ..., whereas an
    expected-utility integrator slows down near the boundary".** None. *not found* (interpretive).
97. **Figure 3 caption, p. 31.** `fig_3_matchingPennies`, `zeroSum_rotation_sense`,
    `zeroSum_log_orbit_eq_circle`, `Game.hamLin_conserved_flow`, `zeroSum_linear_periodic`,
    `cor_3_2`. *weaker*. "Orbits are level sets of the Hamiltonian of each model" holds only as
    conservation for the linear model, and the circulation of linear orbits is proved only through
    `(r, 0)`.
98. **Remark 3.3, pp. 30-32**: `v̇_Lin = -Δ₁ + 4μ_A y₁`, `H_Lin`, the canonical equations, "bounded
    and saturating", the limits `-Δ₀` and `-Δ₁`. `rem_3_3`, `vLin_eq_rem33`,
    `Game.hasDerivAt_hamLin_w/_v`, `Game.hamLin_conserved(_flow)`, `abs_vLin_le`. *as stated*.
99. **Remark 3.3, "`v̇ = 2μ_A w + 2η_A s̃(w)` which is unbounded".** `vLog_unbounded_iff`.
    *mismatch (correction)*: unbounded iff `(Δ₀, Δ₁) ≠ (0, 0)`. Fair, pedantic, minimal.
100. **Remark 3.3, "This difference is the mechanism ... forces an inversion of the vector field at
     both boundaries".** `Symmetry.normalForm_velocities`, `appA_sign_*`,
     `tendsto_vLog_at*_of_*`. *as stated* (in the Appendix A files).
101. **p. 32, "More players change the picture, though not the trace ..."** (N > 2: zero trace,
     volume preservation, no asymptotically stable interior rest point, no Hamiltonian in
     general). None. *not found*.
102. **p. 28, "The proposition below ... identifies the zero-sum invariant, and shows that no choice
     of payoffs produces an interior attractor".** `zeroSum_hamLog_eq`, `Game.no_attractor_log`.
     *as stated*.

### Appendix A, Part I: Necessity (pp. 35-39)

103. **p. 35, `T^±(z, φ) ⊆ 𝓜̄`, "the non-empty closed set of limit points of `φ(z, t)` as
     `t → ±∞`".** `limitSet` (`Defs.lean`: cluster points in `Xbar`),
     `LimitTransport.isClosed_limitSet`, `limitSet_nonempty`. *as stated*. Cluster points equal
     sequential limit points in these metrisable compact closures.
104. **Lemma A.1(i), p. 35, "`h̄` maps boundary points of `𝓜̄` to boundary points".**
     `lemma_A_1_i` (`LimitTransport.lean`). *as stated*.
     - Generic: `emb` an embedding with dense range into a Hausdorff `Xbar`, and "boundary point"
       is `p ∉ range emb` (i.e. `𝓜̄ \ 𝓜`, resp. `[-∞, ∞]² \ ℝ²`).
     - The hypotheses are proved for both models.
     - The quoted docstring replaces "admitting" by "[with]" (banned substring); flagged.
105. **Lemma A.1(ii), `T⁺`.** `lemma_A_1_ii`. *as stated*. The extra hypothesis "every `ψ`-orbit is
     continuous" holds for phase flows (`IsPhaseFlow.continuous_orbit`). `hd : DenseRange emb` is
     unused.
106. **Lemma A.1(ii), "likewise for `T⁻`".** `lemma_A_1_ii_bwd`. *as stated*.
107. **p. 35, the linear displays `lim_{y₂→0} sign(v̇_Lin) = sign(-Δ₀ⁱ)`,
     `lim_{y₂→1} sign(v̇_Lin) = sign(-Δ₁ⁱ)`.** `appA_sign_vLin_atTop/_atBot`,
     `appA_display_vLin_*_iff`, `appA_display_vLin_*_false` (`NecessityStrict.lean`).
     *mismatch (correction)*. As limits of the sign, the displays fail exactly when the leading
     differential vanishes and the other does not. As signs of the limit, they are true.
     See Sections 4 and 6.
108. **p. 36, "dominated by the term `-Δ₁ⁱ ln y₂`, which diverges with the sign of `Δ₁ⁱ` (and
     vanishes with it when `Δ₁ⁱ = 0`)".** `tendsto_vLog_sub_atTop`,
     `tendsto_vLog_atTop_of_pos/_neg/_zero` and the `atBot` versions. *as stated*.
109. **p. 36, the log-linear displays `lim sign(v̇_Log) = sign(Δ₁ⁱ)`, `= sign(Δ₀ⁱ)`.**
     `appA_sign_vLog_*`, `appA_display_vLog_*_iff`, `appA_display_vLog_*_false`.
     *mismatch (correction)*, same as item 107.
110. **p. 36, "the boundary orientations of the two flows can only agree when `Δ₀ⁱ` and `Δ₁ⁱ` have
     opposite signs; their agreement in sign, or the vanishing of one but not the other, is
     Condition `𝒫_i`".** `appA_boundary_orientations_agree_iff`,
     `appA_printed_orientations_agree_iff`. *stronger* (an iff, and true with the printed values
     too).
111. **p. 36, "Boundary orientations alone, however, do not rule out a homeomorphism".** None.
     *not found* (this is the content of Remark 3.1).
112. **p. 36, global sign opposition, bullets 1-2** (`Δ₀ⁱ, Δ₁ⁱ > 0` resp. `< 0`).
     `appA_sign_opposition_pos/_neg`. *as stated*.
113. **p. 36, global sign opposition, bullet 3** (`Δ₀ⁱ = 0 ≠ Δ₁ⁱ`, and symmetrically).
     `appA_sign_opposition_half_zero/_half_one`. *stronger* (assumes only `Δ₀ = 0`, resp.
     `Δ₁ = 0`; DEVIATION noted).
114. **p. 36, "Games with equal non-zero incentives fall under the first two branches".**
     `appA_equal_incentives`. *as stated*.
115. **p. 36, "On every branch of `𝒫_i`, the two scalar velocities have constant, opposite signs on
     the entire interior".** `condP_iff_sign_opposition`, `condP_iff_mul_neg`. *stronger* (iff).
116. **p. 36, the relabelling paragraph** (Agent A with `v̇_Log > 0 > v̇_Lin`; "relabelling Agent
     B's strategies ... exchanges `Δ₀ᴬ` with `Δ₁ᴬ` and negates Agent B's own differentials"; WLOG
     `Δ₀ᴬ = 0 < Δ₁ᴬ`). `not_equiv_of_normalForms`, `Symmetry.normalForm_velocities`,
     `Game.relabelA/relabelB/exchangeAgents`, `Game.inD_*_iff`, `isPhaseFlow_relabel*`,
     `topologicallyEquivalent_negV/_negW/_swapVW_iff` (`Symmetry.lean`). *as stated*.
     `relabelB = ⟨A.exchangeCols, B.exchangeRows⟩` does exactly what the parenthesis says.
117. **p. 37, corridors: "`v` increases; either `v → +∞` or the orbit stalls with `y₁ → 0`".**
     `Corridors.log_fst_strictMono`, `corridor_log_dichotomy`, `corridor_log_stall`. *as stated*
     for `0 ≤ Δ₀ᴬ`, `0 < Δ₁ᴬ` (both normal forms). It is proved by a different argument from the
     paper's excursion counting.
118. **p. 37, `T⁺(z, φ_Log) ⊆ F₁ ∪ G₀`, every limit point a boundary point.** `corridor_log`,
     `corridor_log_boundary`, `corridor_log_stall_limitSet`; the faces `faceF1/F0/G1/G0` are the
     images of the printed faces under `logOddsHomeoBar`. *as stated*.
119. **p. 37, `T⁺(h(z), φ_Lin) ⊆ F₀ ∪ G₁`, a closed set excluding the vertex `(1, 0)`.**
     `corridor_lin_stall`, `corridor_lin_dichotomy`, `corridor_lin`, `isClosed_corridor_lin`,
     `top_bot_not_mem_corridor_lin`. *as stated*.
120. **p. 37, the bounds by `x₁(h(z))`: no forward linear limit point on `F₁`, no backward one on
     `F₀`.** `corridor_lin_fwd`, `corridor_lin_bwd` and the two `_not_mem_` lemmas. *as stated*.
121. **p. 37, the vertex-limit mechanism.** `not_equiv_of_vertex_limit(_bwd)`,
     `not_topEquiv_of_vertex_limit*`. *stronger*. "Converges to `V`" is weakened to "`V` is a
     limit point", and the target set is replaced by "no `ψ`-orbit has `V` as limit point".
122. **p. 37, the sweep mechanism.** `not_equiv_of_sweep(_bwd)`, `sweep_core`. *as stated*.
123. **p. 38, main branch, opening** (`v̇_Log ≥ c > 0`; `v → +∞`; the linear limit set on `F₀`).
     `vLog_ge_of_nonneg`, `fst_log_lower`, `tendsto_fst_log`, `one_sub_sigmoid_fst_log_le`,
     `min_le_abs_vLin`, `tendsto_fst_lin`, `limitSet_lin_subset_faceF0`. *as stated*
     (`appA_limitSet_*_strict` are stronger: single points).
124. **p. 38, main branch, `Δ₁ᴮ ≠ 0`.** `tendsto_snd_log_of_pos/_neg`, `limitSet_log_of_pos`
     (`= {(⊤, ⊤)}`), `limitSet_log_of_neg` (`= {(⊤, ⊥)}`). *as stated*.
125. **p. 38, main branch, `Δ₁ᴮ = 0`** (bounded displacement of `w`; letting the initial logit
     diverge). `snd_log_converges`, `limitSet_log_of_zero`, `snd_log_displacement_unbounded`,
     `not_uniform_snd_log_displacement`. *as stated*. The bound is uniform in the opponent's
     initial logit, which is what is used, and not uniform in `v₀`; the Lean records this as a
     clarification.
126. **p. 38, main-branch conclusion.** `no_equiv_strict`. *as stated*, for all phase flows.
127. **p. 38, half-degenerate stall condition `c(v̄) ≤ 0`.** `stall_drift_nonpos`. *stronger*
     (`0 ≤ Δ₀ᴬ` instead of `= 0`).
128. **p. 38, case `Δ₁ᴮ > 0`.** `log_tendsto_top_top_of_B1_pos`, `no_equiv_half_B1_pos`
     (`NecessityHalf.lean`). *as stated*.
129. **p. 38, case `Δ₁ᴮ < 0`.** `log_converges_of_B1_neg`, `stalls_of_B1_neg`,
     `top_bot_mem_closure_of_B1_neg`, `no_equiv_half_B1_neg`. *as stated*. The asymptotic
     equivalences "`y₁ ∼ e^w`", "`v̇_Log ∼ Δ₁ᴬ y₁`" are replaced by explicit bounds.
130. **p. 39, case `Δ₁ᴮ = 0 = Δ₀ᴮ`** (the sweep of `F₁`). `log_snd_const_of_B_zero`,
     `log_limitSet_of_B_zero`, `iUnion_log_limitSet_of_B_zero`,
     `lin_limitSet_subset_faceF0_of_B_zero`, `no_equiv_half_B_zero`. *as stated*. "the entire face
     `F₁`" is made precise as `F₁` minus its vertices, which are accumulation points.
131. **p. 39, case `Δ₁ᴮ = 0 < Δ₀ᴮ`.** `log_of_B0_pos`, `lin_limitSet_subset_faceF0_of_B0_pos`,
     `top_top_mem_closure_of_B0_pos`, `no_equiv_half_B1_zero_B0_pos`. *as stated*.
132. **p. 39, case `Δ₁ᴮ = 0 > Δ₀ᴮ`** (backward vertex limit at `(0, 1)`). `log_bwd_of_B0_neg`,
     `no_equiv_half_B1_zero_B0_neg`. *as stated*.
133. **p. 39, "In every case the assumed equivalence is contradicted ... it suffices for Condition
     `𝒫_i` to hold for a single agent".** `no_equiv_half` (five exhaustive cases),
     `no_equiv_strict`, `not_equiv_of_normalForms`. *as stated*. The `_rev` versions of all of
     these are additions, correctly labelled as not printed.

### Appendix A, Part II: Sufficiency (pp. 39-43)

134. **p. 39, "An agent in `ℰ` either satisfies `Δ₀ⁱΔ₁ⁱ < 0` or is fully degenerate".**
     `Characterisation.trichotomy`, `not_condP_iff`. *as stated*.
135. **Step 0, p. 39, "its velocity vanishes identically under both models".**
     `Sufficiency.step0_velocity_vanishes`. *stronger* (iff).
136. **Step 0, "reduce to a family of one-dimensional flows ... with the degenerate agent's
     coordinate constant".** `Sufficiency.step0_flow_indiffA/_B`,
     `OrbitEquivalence.isPhaseFlow_indiffA_iff/_B_iff`. *stronger* (explicit
     `φ((v, w), t) = (v, w + ẇ(v)t)`).
137. **Step 0, "If the opponent is also degenerate, ... the flows are trivially equivalent".**
     `Sufficiency.step0_both_indifferent`, `topEquiv_of_zero`. *as stated*.
138. **Step 0, "Otherwise the opponent satisfies `Δ₀Δ₁ < 0` ... same unique sign change under both
     models".** `trichotomy`, `Energy.existsUnique_vLog_zero/_vLin_zero`,
     `IsEnergyMatch.pos_iff/_neg_iff`. *as stated*.
139. **Step 0, "a skew-product homeomorphism `h(v, w) = (α(v), β(v, w))` ... realises the
     equivalence, where `α` is an increasing homeomorphism carrying the opponent's log-linear rest
     line to its linear rest line".** `thm_3_1_equiv_spec` (`h = (α_B(v), w)`: a skew product with
     `β(v, w) = w` and `α_B` mapping `cLog` to `cLin`), `topEquiv_of_match_indiffA/B`;
     `OrbitEquivalence.step0_cube_not_skew`, `not_exists_skew_of_ratio`,
     `exists_prod_equiv_indiffA_iff`. *as stated* under the existential reading ("some such `α`
     works").
     - Under the universal reading ("any such `α`") it is refuted: `α(v) = v³` admits no
       equivalence of skew form.
     - So this is a gap in the sketch: the speed ratio must extend continuously and positively
       across the rest line. The theorem is unaffected. See Section 4 for the caveat about the
       example.
140. **Step 0, the parenthetical "the two rest lines sit at different values of the frozen
     coordinate, so that coordinate cannot be fixed pointwise".** `Sufficiency.step0_restLines_A/B`
     (they coincide iff `Δ₀ᵒᵖᵖ = -Δ₁ᵒᵖᵖ`), `step0_not_fixed_A/B`, `step0Example_not_fixed`,
     `step0Game_identity`. *mismatch (correction)*. Fair, minimal, and no effect on Theorem 3.1.
     (The paper's "we may assume both agents satisfy `Δ₀Δ₁ < 0`" is not needed:
     `exists_agentMatch` treats both kinds of agent uniformly.)
141. **Step 1, pp. 39-40, "a strict, non-zero sign everywhere if `Δ₀Δ₁ > 0`".**
     `Energy.vLog_ne_zero`, `Characterisation.vLog_ne_zero_of_condP`. *stronger*.
142. **Step 1, `∂v̇_Log/∂y₁ = -Δ₀/y₁ + Δ₁/y₂` has constant sign; strict monotonicity; limits;
     exactly one interior zero.** `Energy.hasDerivAt_vLogY`, `vLogY_deriv_sign`,
     `vLog_strictMono/_strictAnti`, `tendsto_vLog_atTop/_atBot/_of_anti`,
     `existsUnique_vLog_zero`. *as stated*. The printed "`∓∞`" fits the coordination type only; the
     Lean states both types.
143. **Step 1, the linear zero at `y₁ = Δ₁/(Δ₁ - Δ₀)`, in `(0, 1)` iff `Δ₀Δ₁ < 0`.**
     `Energy.vLin_eq_zero_iff`, `linZero_mem_Ioo_iff` (duplicates in `Characterisation.lean`).
     *as stated*, with the hypothesis `Δ₀ ≠ Δ₁` where the fraction is defined. That avoids
     `x/0 = 0`, and the DEVIATION is fair.
144. **Step 1, "exactly one interior nullcline for agent `i` iff `Δ₀Δ₁ < 0`", both models.**
     `Energy.existsUnique_vLog_zero_iff`, `existsUnique_vLin_zero_iff`. *as stated*.
145. **Step 2, p. 40, zero diagonal of the Jacobian, zero trace.** `Energy.jacLog_isJacobian`,
     `jacLin_isJacobian`, `hasDerivAt_decoupled_v/w`, `trace_jac`. *as stated*. `trace_jac` holds by
     definition, and `*_isJacobian` gives partial derivatives along coordinate lines; see also
     item 69.
146. **Step 3, p. 40, `det J = -(∂v̇/∂w)(∂ẇ/∂v)`; chain rule; "share the same sign"; "the sign of
     `det(J)` matches".** `det_jac`, `hasDerivAt_y₁`, `dLog_eq_chain`, `dLin_eq_chain`,
     `deriv_y_same_sign`, `dLog_mul_dLin_pos`, `det_jacLog_mul_det_jacLin_pos`. *stronger* (at
     every pair of points). "linear saddle ⇒ log-linear saddle, centre ⇒ centre" is present only as
     the determinant sign.
147. **Step 4, pp. 40-41, `H = g_A(w) - g_B(v)` conserved; `H_Lin` "by the same computation".**
     `Energy.conserved_decoupled`, `conserved_fieldLog`, `conserved_fieldLin`. *as stated*, for
     all antiderivatives and all phase flows (non-vacuous: `gLog`, `hLin` exist).
148. **Step 4, `g_A'' = Δ₁y₁ - Δ₀y₂`.** `hasDerivAt_deriv_gLog`, `dLog_eq_chain`. *as stated*.
149. **Step 4, strictly convex (coordination) or strictly concave (anti-coordination).**
     `strictConvexOn_gLog`, `strictConcaveOn_gLog`. *as stated*.
150. **Step 4, coercivity: `v̇_Log ∼ Δ₁w`, `∼ -Δ₀w`; `g_A ∼ ½Δ₁w²`, `∼ -½Δ₀w²`.**
     `abs_vLog_sub_le/_add_le` (error at most `|Δ₀ + Δ₁| ln 2`), `tendsto_vLog_div_*`,
     `isEquivalent_vLog_*`, `tendsto_gLog_div_sq_*`, `isEquivalent_gLog_*`,
     `tendsto_gLog_of_coord/_of_anti`, `tendsto_typeSign_mul_gLog_*`. *stronger*.
151. **Step 4, linear model: `h_A'' = (Δ₁ - Δ₀)y₁y₂`, with the same sign as `g_A''`;
     `h_A' → -Δ₀, -Δ₁`; strictly convex or concave and coercive.** `hasDerivAt_deriv_hLin`,
     `dLog_mul_dLin_pos`, `tendsto_vLin_atTop/_atBot`, `strictConvexOn_hLin/_strictConcaveOn_hLin`,
     `tendsto_hLin_of_coord/_of_anti`. *as stated*.
152. **Step 4, "Two global orbit structures follow, identically in both models".** *weaker*.
     `Energy.centre_case`, `Energy.saddle_case` exist for the log-linear field only.
153. **Step 4, centre: "`H` is, up to overall sign, ... strictly convex and coercive with the
     interior equilibrium ... as its unique critical point".** `Energy.centre_case`,
     `hasDerivAt_ham`. *as stated* (log-linear only; also compact convex sublevel sets).
154. **Step 4, "every level set above the minimum is a simple closed convex curve encircling it.
     Orbits coincide with these level curves, so the flow is a global centre with no limit
     cycles".** None. *not found* (disclosed in the DEVIATION and the `Energy.lean` header).
155. **Step 4, saddle: "exactly four separatrix branches: for each `v ≠ v*` ... attains the
     positive value ... at exactly two points, so the set is a pair of curves crossing only at the
     equilibrium".** `Energy.saddle_case`. *weaker*. Only "exactly two points, one on each side of
     `w*`" is proved (log-linear only); not the curves, the four branches, or that they are orbits.
156. **Step 4, the corners of the four branches, and "the same computation for `h_A`, `h_B` assigns
     the linear separatrices to the same four corners".** None. *not found*.
157. **Step 5, pp. 41-42, the energy coordinates `p`, `q`: "continuous, vanishes only at the
     corresponding equilibrium coordinate, is strictly monotone on each side of it, and diverges at
     `±∞`".** `Energy.absEnergy_props_log/_lin`. *as stated*.
158. **Step 5, "`(v, w) ↦ (p, q)` restricts to a homeomorphism from each closed quadrant ... onto
     `[0, ∞)²`, in both models".** None (only the one-variable ingredients). *not found* (not
     needed).
159. **Step 5, "Define `h` on each closed quadrant as `(p_Lin, q_Lin)⁻¹ ∘ (p_Log, q_Log)`, matching
     quadrants by their sign pattern".** `IsStep5Equiv.h_apply`, `Energy.IsEnergyMatch.level`,
     `.unique`, `.abs_level`; `EnergyMap.matchMap`. *as stated*: the same map, built globally as
     the product `(α_B(v), α_A(w))`.
     - `unique` (with the side condition `cLin ≤ u ↔ cLog ≤ w`) faithfully says "the unique point
       on the matching side with the same energy offset".
     - The signed offset equals the absolute one because `g` and `h` have the same convexity type
       on `ℰ`.
     - `level` quantifies over all antiderivatives; this is harmless and non-vacuous.
160. **Step 5, "The four quadrant maps agree along the shared nullcline half-lines ..., so `h` is a
     homeomorphism of the plane sending equilibrium to equilibrium".**
     `Energy.exists_energyHomeomorph`, `IsStep5Equiv.image_rest`, `Sufficiency.image_restSet`
     (for every equivalence). *as stated*.
161. **Step 5, "It maps orbits onto orbits: ... `H - H* = q + p` / `q - p` ... each log-linear level
     curve is carried onto the linear level curve of the same energy offset, component by
     component; in particular, separatrices map to separatrices".** *weaker*.
     - Level-curve transport: proved (`IsEnergyMatch.level`, `exists_energyHomeomorph`).
     - Orbits onto orbits: proved by another argument (`Symmetry.image_range_eq_of_conj`:
       conjugacy plus ontoness of `τ`).
     - "Separatrices map to separatrices" is not proved, and `H - H* = q ± p` is not stated
       literally.
     - The printed inference "level curves ⇒ orbits" is loose: the critical level of a saddle
       contains five orbits.
162. **Step 5, "Time orientation is preserved because ... the signs of `(v̇, ẇ)` agree between the
     two models".** `IsEnergyMatch.pos_iff/_neg_iff`, `IsStep5Equiv.velocity_A/_B`,
     `τ_strictMono`. *as stated*.
163. **Step 5, "Since `h` is the identity in `(p, q)`, both flows traverse the same `(p, q)`-path
     ... `|ṗ| = |q̇| = |g_A' g_B'|`".** Replaced by `OrbitEquivalence.hasDerivAt_prodHomeo_comp`
     (`h_* 𝒳_Log = R · 𝒳_Lin ∘ h`) and uniqueness of solutions. *not found* as printed; the proof
     step is replaced.
164. **Step 5, `R = R_B(v) R_A(w)`, `R_A(w) = |g_A'(w)| / |h_A'(w̃(w))|`.**
     `IsStep5Equiv.ratio_A/_B`, `IsEnergyMatch.ratio_ne`, `τ_eq`. *as stated*. The denominator is
     non-zero off the nullcline, so `x/0` is never used.
165. **Step 5, "Each factor extends to a continuous strictly positive function on all of `ℝ`".**
     `continuous_rA/_rB`, `lower_rA/_rB`. *stronger* (a uniform positive lower bound; `α' = r`
     everywhere).
166. **Step 5, "numerator and denominator both vanish like the square root of the common energy
     `q`, with ratio tending to `√(|g_A''(w*_Log)| / |h_A''(w*_Lin)|)`".**
     `Energy.tendsto_abs_vLog_div_sqrt`, `tendsto_abs_vLin_div_sqrt`, `IsEnergyMatch.tendsto`
     (on `𝓝[≠] cLog`), `ratio_zero`. *as stated*. `Real.sqrt` is applied to non-negative
     arguments only.
167. **Step 5, "`τ(z, t) = ∫₀ᵗ R(φ_Log(z, s)) ds` ... jointly continuous, strictly increasing in
     `t` with `τ(z, 0) = 0`, and `h(φ_Log(z, t)) = φ_Lin(h(z), τ(z, t))`".**
     `OrbitEquivalence.timeChange`, `continuous_timeChange`, `timeChange_strictMono`,
     `timeChange_zero`, `conj_of_match`, `matchEquiv_spec`, `IsStep5Equiv.τ_eq/_hasDerivAt_τ`.
     *stronger* (`τ(z, ·)` is also onto `ℝ`). The integrand is continuous, so there is no
     non-integrable integral.
168. **Step 5, "coercivity extends each coordinate map to a homeomorphism of ... `[0, ∞]²`, so `h`
     extends continuously to `h̄ : 𝓜̄ → 𝓜̄`, carrying each boundary face onto itself and fixing
     every vertex".** `OrbitEquivalence.extendEReal`, `hbarHomeo`, `hbarHomeo_image_face_*`,
     `hbarHomeo_corner`, `IsStep5Equiv.hbar_apply`, `hbar_homeomorph`, `face_*`. *stronger*
     (`h̄` is a homeomorphism).
     - The extension comes from `α` being an order isomorphism, not from coercivity.
     - It is stated in `[-∞, ∞]²` and transported to `𝓜̄` by `topEquiv_simplex_iff`.
     - `extendEReal` uses no `EReal` arithmetic.
169. **Step 5, "This gives the vertex-preserving topological equivalence required by Definition
     3.1. Together with Step 0, this completes the proof".** `thm_3_1_equiv`,
     `thm_3_1_equiv_spec`, `thm_3_1_equiv_simplex`. *as stated*.

### Appendix A, Part III (p. 43)

170. **"Strategy 2 weakly dominates Strategy 1 for agent `i` iff `Tᵢ ≥ Rᵢ` and `Pᵢ ≥ Sᵢ`, i.e.
     `Δ₀ⁱ ≥ 0` and `Δ₁ⁱ ≥ 0`".** `weaklyDominantLe_two_iff` (the `≥` reading),
     `rowDominates_two_one_iff` (Section 2.4's definition), `partIII_first_sentence_counterexample`
     (`Characterisation.lean`). *as stated* under the `≥` reading, which Part III evidently uses
     (its next sentence adds "and is not fully indifferent"). The counterexample (`R = S = T = P`)
     applies only against Section 2.4's definition; see Section 4.
171. **"with strict dominance when both inequalities are strict".**
     `strictlyDominant_two_iff/_one_iff`. *as stated*.
172. **"symmetrically, Strategy 1 weakly dominates when both differentials are non-positive".**
     `weaklyDominantLe_one_iff`, `rowDominates_one_two_iff`. *as stated* (as item 170).
173. **"Hence `𝒫_i` holds iff agent `i` possesses a weakly dominant pure strategy and is not fully
     indifferent".** `condP_iff_weaklyDominantLe_not_indifferent`, `condP_iff_exists_weaklyDominant`.
     *as stated* (both readings).
174. **"agent `i`'s velocity either vanishes identically (full indifference) or possesses an
     interior zero iff `Δ₀ⁱΔ₁ⁱ < 0` (Step 1, in both models)".**
     `exists_vLog_eq_zero_iff_of_not_indifferent`, `exists_vLin_eq_zero_iff_of_not_indifferent`,
     `zeroSet_*_eq_univ_iff`. *as stated*.
175. **"a joint interior rest point therefore exists iff every agent fails `𝒫_i`, i.e. iff the game
     lies in `ℰ`".** `inD_iff_not_exists_fieldLog_eq_zero/_fieldLin_`,
     `inD_iff_not_exists_interiorRestPoint_lin/_log`. *stronger* (each model separately, and on `𝓜`
     for eq. (3) directly).

---

## 4. Counterexamples to printed statements: are they fair?

| Printed statement (page) | Lean | Fair? | Correction minimal? |
|---|---|---|---|
| Proposition 3.1, "extends to a unique bijective map `ℓ̄`" (p. 15) | `prop_3_1_not_unique` (`ℓ̄` and `ellBarSwap` are two bijective extensions; `not_continuous_ellBarSwap`) | Yes, literally: "bijective" is the only qualifier of "unique". The intended meaning (the continuous one, given by the formula) is clear from the proof, so this is a wording fix. | Yes: `prop_3_1` ("the unique continuous extension; bijective; a homeomorphism"). |
| "the strongest relation that can hold between the two models" (p. 17) | `indifferent_conjugacy` | Only under a universal reading of "here". It is a degenerate case (both agents fully indifferent, both flows the identity). The docstring frames it accurately. | Yes ("not for every game of `ℰ`"); the zero-sum family gives the generic statement (`zeroSum_no_conjugacy*`). |
| Corollary 3.1, "Set `ℰ` ... consists of (1), (2), (3)" (pp. 20-21) | `exists_not_inD_outside_classes` | **Partly.** Its witness (A anti-coordinates, B coordinates) is the cyclic class with the agents exchanged, which the paper's free relabelling covers. The real gap, a game with a fully indifferent agent (e.g. `⟨0,0,0,0⟩` against a Stag Hunt agent), is claimed in the docstring but not proved. | `not_inD_iff` is the exact description (each agent coordination, anti-coordination or fully indifferent): minimal. |
| Corollary 3.2, "so that `μ_B = -μ_A ≠ 0`" (p. 30) | `cor_3_2_degenerate` (`A = [[1,1],[1,1]]`, `B = -Aᵀ`) | Yes. "so that" presents `≠ 0` as a consequence; for `R_A = S_A` both fields vanish and "period `π/|μ_A|`" is meaningless. | Yes: add `μ_A ≠ 0`, equivalently `R_A ≠ S_A` (`cor_3_2_mu_A`); the other clauses hold without it. |
| Remark 3.3, "`v̇ = 2μ_A w + 2η_A s̃(w)` which is unbounded" (p. 31) | `vLog_unbounded_iff` | Yes but pedantic: a fully indifferent agent has `v̇_Log ≡ 0`. | Yes (an exact iff). |
| Section 3.4, bullet 3, the intermediate step "requires `y₁* ln y₁* + y₂* ln y₂* = 0`" (p. 29) | `entropy_condition_not_required` | Only literally: the bullet's conclusion sets the fully degenerate case aside, and `Game.singular_hessian_at_rest` confirms the conclusion. It is an implicit non-degeneracy assumption, not an error; the docstring says "read literally". | Yes. |
| The four sign displays, Appendix A, Part I (pp. 35-36) | `appA_display_vLin_atTop_false`, `..._vLin_atBot_false`, `..._vLog_atTop_false`, `..._vLog_atBot_false` | **Only under the "limit of the sign" reading.** Read as `sign(lim ·)` (the limit taken in `[-∞, ∞]`), all four are true: `v̇_Lin → -Δ₀`, `-Δ₁` (`Reduction.tendsto_vLin_atTop/_atBot`); `v̇_Log → ±∞` with the sign of the relevant `Δ`, or `→ 0` when it vanishes (`tendsto_vLog_at*_of_*`). The text ("direct algebraic limits"; "vanishes with it when `Δ₁ⁱ = 0`") supports that reading. The next sentence's conclusion is unaffected under either reading (`appA_printed_orientations_agree_iff`). | The `appA_display_*_iff` characterisations are exact. **The Lean must not call the displays simply "false as printed"** (Section 6, item 1). |
| Step 0, the description of `α` ("an increasing homeomorphism carrying the opponent's log-linear rest line to its linear rest line") (p. 39) | `OrbitEquivalence.step0_cube_not_skew`, `not_exists_skew_of_ratio`, `exists_prod_equiv_indiffA_iff` | As a proof-gap finding, yes: not every such `α` works. As a false theorem, no: some `α` works (`thm_3_1_equiv`). **Caveat:** `step0Game` has `Δ₀ᴮ = -1 = -Δ₁ᴮ`, so its two rest lines coincide, the case the next parenthetical says cannot occur. A referee could object that the gap is shown only outside the paper's implicit setting. An example with `Δ₀ᴮ ≠ -Δ₁ᴮ` would close this. | `exists_prod_equiv_indiffA_iff` pins down the missing condition exactly for product-form `h` (continuity and positivity of the speed ratio across the rest line); for skew products only the necessary half is shown. |
| Step 0 parenthetical, "the two rest lines sit at different values of the frozen coordinate, so that coordinate cannot be fixed pointwise" (p. 39) | `step0_restLines_A/B`, `step0_not_fixed_A/B`, `step0Game_identity` | Yes. It is asserted for all Step 0 games, but the lines coincide iff `Δ₀ᵒᵖᵖ = -Δ₁ᵒᵖᵖ`, and then `h = id` works. | Yes (an exact iff). |
| Part III, first sentence (p. 43) | `partIII_first_sentence_counterexample` (`R = S = T = P = 0`) | Only against Section 2.4's definition of weak dominance (at least one strict inequality). Part III evidently uses the `≥` reading, under which the sentence is true (`weaklyDominantLe_two_iff`). This is a definitional inconsistency between Section 2.4 and Part III, not a wrong result. | Yes (`rowDominates_two_one_iff`); both readings of the conclusion are proved (item 173). The README should present it as a definitional inconsistency. |

Smaller clarifications are labelled as such, not as errors, and that labelling is fair:
- `not_uniform_snd_log_displacement` (item 125);
- "the entire face `F₁`" (item 130);
- `Hessian.of_not_condP` ("(where `Δ₀Δ₁ < 0`)" is inexact for `ℰ`, item 79).

---

## 5. Not formalised, or only in part (for the README)

Nothing in this list is used by the proof of Theorem 3.1.

**Section 3.1 and 3.2**
- Section 3 opening (pp. 14-15): the benchmark facts on the linear model (Folk Theorem, a strictly
  dominated strategy is an unstable fixed point). Cited background.
- Proof of Proposition 3.1, last sentence: only per-agent convergence to a vertex of `𝓢₂`; "maps to
  a boundary equilibrium" and the joint state are not addressed.
- Definition 3.1 and the flows: only for `n = m = 2`, the case Section 3 uses.
- p. 17: the nullcline, quadrant and index paragraph ("index −1 ... index +1").
- Remark 3.1 (p. 20), in full: crossing `{v = 0}` once, the global cross-section,
  parallelisability, the unrestricted homeomorphism to the constant flow, and "Without the
  vertex-preserving requirement of Definition 3.1, the non-equivalence set `𝒟` would lose its
  strict-dominance interior entirely". Also Appendix A's "Boundary orientations alone, however, do
  not rule out a homeomorphism" (p. 36).
- Proof sketch of Theorem 3.1, sufficiency (p. 19): "Both flows therefore share their global orbit
  structure, a centre when the agents' coordination types are mixed and a saddle when they match";
  the skew-product treatment of indifferent agents (replaced).
- Corollary 3.1, "The interior saddle is preserved" (pp. 20-21): linearisation only (determinant
  signs, rest point to rest point); no separatrices.
- Remark 3.2 (pp. 22-24):
  - "generically (for almost all payoffs)" and "measure-zero hyperplane";
  - "the dynamics (9) linearise" when `η = 0` (immediate, not stated);
  - the separatrix as a curve and "touching it only at the off-diagonal vertices" (p. 23);
  - "its interior rest points are generically not Nash equilibria": only on the stratum where both
    agents have `Δ₀Δ₁ < 0`, and with no measure statement;
  - "on `ℰ` the substitution ... moves the mixed equilibrium, the basin boundary, and the induced
    risk-dominance threshold": the Stag Hunt only;
  - the caveat paragraph on the omitted combinatorial coefficient (pp. 23-24), in full.
- Figure 1 caption: "the invariant diagonal is the unstable manifold"; the separatrix between the
  off-diagonal vertices.
- pp. 24-25: the qualitative paragraphs (Cromwell's rule, bounded precision); the inversion for
  `Δ₀, Δ₁ < 0` as its own statement; the Harmony sentence only as an internal lemma.
- Figure 2 caption: "orbits are level sets of the conserved quantity of each model"; the
  attractor and repeller markers.

**Sections 3.3 and 3.4**
- p. 27: "explicit solutions" for unbiased games (only the unbiased zero-sum subfamily); the
  interpretation of `μ`.
- p. 28: area preservation; the stream-function sentence ("level curves are the orbits").
- p. 29, the Hessian paragraph and bullets 1-2: hyperbolas, open trajectories and the nonlinear
  saddle; ellipses, closed periodic orbits and the conservative centre. Only (in)definiteness of
  the quadratic form and the linearisation's eigenvalues are proved, and `quadForm_*` is not tied
  to `H`.
- p. 29: closed periodic orbits on the simplex for the zero-sum family (only in `ℝ²`); Akin-Losert
  conservation of the KL sum (only the unbiased zero-sum family).
- p. 30: the structural-instability paragraph.
- Corollary 3.2, linear part: only orbits through `(r, 0)` (periodic, every period at least
  `2r/|μ_A|`); no period formula; "slows down near the boundary" is not stated.
- Figure 3 caption: "Orbits are level sets of the Hamiltonian of each model" for the linear flow
  (only conservation).
- p. 32: the "More players" paragraph (N > 2), in full.
- Section 3.4's no-attractor results are stated in log-odds coordinates only, not on `𝓜`.

**Appendix A, Part I**
- Lemma A.1 is proved generically and used in the log-odds model. There is no named instance on
  `𝓜 ⊆ 𝓜̄`, though its hypotheses are proved there (`Transfer.isEmbedding_jointIncl`,
  `denseRange_jointIncl`).
- p. 37, stalling case: proved by a different argument; the excursion counting is not formalised.
- p. 38, case `Δ₁ᴮ < 0`: "`y₁ ∼ e^w`", "`v̇_Log ∼ Δ₁ᴬ y₁`" are replaced by explicit bounds.
- p. 39, cases `Δ₀ᴮ ≷ 0`: "`y₂` decreases, `v̇_Log` bounded below", "no backward stall" appear only
  inside proofs.

**Appendix A, Part II**
- Step 0: the skew-product construction with a general `β(v, w)` (the Lean uses `β(v, w) = w`).
- Step 3: "linear saddle ⇒ log-linear saddle, centre ⇒ centre" (only the sign of the determinant).
- Step 4: "Two global orbit structures follow, identically in both models". `centre_case` and
  `saddle_case` exist for the log-linear model only.
- Step 4, centre: "every level set above the minimum is a simple closed convex curve encircling
  it. Orbits coincide with these level curves, so the flow is a global centre with no limit
  cycles". Proved instead: strict convexity, coercivity, unique minimum, compact convex sublevel
  sets.
- Step 4, saddle: the four separatrix branches as curves and orbits (only "exactly two points for
  each `v ≠ v*`"); the corners of the branches; the same assignment for the linear model.
- Step 5:
  - "`(v, w) ↦ (p, q)` restricts to a homeomorphism from each closed quadrant onto `[0, ∞)²`";
  - the quadrant-by-quadrant definition of `h` (replaced by the global product, which is the same
    map);
  - "`H - H* = q + p` / `q - p`" (not stated literally);
  - "separatrices map to separatrices";
  - "both flows traverse the same `(p, q)`-path ... `|ṗ| = |q̇| = |g_A' g_B'|`" (replaced by the
    pushforward identity and uniqueness);
  - "coercivity extends each coordinate map" (the extension comes from the order isomorphism).

---

## 6. Issues to fix in the Lean

**Wrong or misleading docstrings**

1. **`NecessityStrict.lean`: the sign displays.**
   - Places: header line 32 ("four counterexamples"), the DEVIATION note at lines 440-446 ("the
     four displays ... are false as printed when exactly one of `Δ₀ⁱ`, `Δ₁ⁱ` vanishes"), and the
     four docstrings "Counterexample to the display ..." (lines 528-560).
   - Say that the displays fail under the reading `lim sign(·)` and hold under `sign(lim ·)`, and
     cite (or add as one theorem) the true reading:
     - `Reduction.tendsto_vLin_atTop/_atBot`;
     - `tendsto_vLog_atTop_of_pos/_neg/_zero` and the `atBot` versions.
2. **`Characterisation.exists_not_inD_outside_classes` (lines 1076-1082).** The docstring sentence
   "so does a game with a fully indifferent agent" is not proved. Add a witness with a fully
   indifferent agent, ideally stated as "in `ℰ` and in none of the three classes under any
   relabelling of agents and strategies". Also present the agent-swapped cyclic witness as a
   relabelling artefact.
3. **`Energy.lean` header (lines 44-47).** Replace "the time change `τ` and the extension to the
   closed square (Step 5). The proof of Theorem 3.1 in this project does not use them" with "`τ`
   and `h̄` are in `OrbitEquivalence.lean` (`timeChange`, `hbarHomeo`, `matchEquiv`)", and keep "not
   used" for the Step 4 items only.
4. **`Sufficiency.lean`, the docstring above `IsStep5Equiv`.** Its "NOT proved" list should also
   name (or point to the `Energy.lean` header for):
   - the global centre and "no limit cycles";
   - the simple closed convex level curves;
   - the four branches and their corners;
   - the linear-model centre and saddle structure;
   - the quadrant homeomorphisms onto `[0, ∞)²`.
5. **`Energy.centre_case`, `Energy.saddle_case`.** Either add `_lin` versions (`absEnergy_props_lin`
   and the linear convexity lemmas already exist), or say "log-linear model only" in both
   docstrings and in the DEVIATION, since Step 4 says "identically in both models".
6. **`OrbitEquivalence.step0_cube_not_skew`.**
   - "the speed ratio ... must stay bounded and away from `0` at the rest line" overclaims: for skew
     products only "not unbounded" is refuted (`not_exists_skew_of_ratio`), and "away from 0" is
     shown only for product form (`exists_prod_equiv_indiffA_iff`).
   - Also add an example with distinct rest lines (`Δ₀ᴮ ≠ -Δ₁ᴮ`, e.g. the Stag Hunt opponent of
     `step0Example`), or note that the example has coincident rest lines.
   - The DEVIATION wording at `topEquiv_indiffA` ("the printed Step 0 asks only that `α` be ...")
     would read better as "the sketch does not say that the speed ratio must extend continuously
     and positively across the rest line".
7. **`StagHunt.vLog_pos_iff`.** The quote "43% confidence ... suffices" conflicts with the proved
   `y† > 0.4301`. Say "about 43%".
8. **`Defs.lean`, `IsPhaseFlow` docstring.** Change "(footnote to Section 3.2)" to "(footnote 7)".
   Nit.

**Misleading names**

9. **`cor_3_2` carries the printed number but adds `μ_A ≠ 0`.** Rule 2 of the project brief
   forbids this ("A statement that holds only under an extra hypothesis is never given the name of
   the paper's result"). Rename it (e.g. `cor_3_2_of_mu_ne_zero`), or record the exception in the
   README, as for `prop_2_3` and `cor_2_2` in the Sections 1-2 review.
10. **`Game.rest_point_saddle_or_centre`.** It concludes a trichotomy for the linearisation (the
    third case is degenerate). Rename it (e.g. `rest_point_linearisation_trichotomy`) or keep the
    present explicit docstring.
11. **Two lemmas named `vLog_le_of_nonpos`.** `Characterisation.vLog_le_of_nonpos` (hypotheses
    `Δ₀ < 0 < Δ₁`, `w ≤ 0`) and `NecessityStrict.vLog_le_of_nonpos` (hypotheses `Δ₀, Δ₁ ≤ 0`) mean
    different things. Rename one.

**Statements to strengthen or tie together**

12. **`Hessian.quadForm_indefinite` / `quadForm_definite`** are bare algebra on `(mA, mB)`. Add a
    corollary about `Game.hessian_hamLog` at a rest point, so the bullets are stated about `H`.
13. **Corollary 3.2, linear part.** Extend `zeroSum_linear_periodic` and
    `zeroSum_linear_return_time_ge` to every non-constant linear solution, and state that the
    minimal period is not constant in the amplitude. Add "linear orbits = level sets of `H_Lin`"
    for the zero-sum family, analogous to `zeroSum_log_orbit_eq_circle`.
14. **The Harmony sentence of p. 25.** Add a named `sec_3_2_harmony_velocity_neg`, a companion to
    `sec_3_2_pd_velocity_pos`.
15. **`Energy.trace_jac`** is true by the definition of `jac p q`. For Step 2 as printed, state
    `HasFDerivAt G.fieldLog L z ∧ trace L = 0`, or point to `Game.jacobian_fieldLog` (item 69),
    which already gives the Jacobian.
16. **Optional:**
    - transfer `Game.not_isAsymptoticallyStable_log` and the zero-sum periodic orbits to `𝓜` via
      `Transfer.lean`;
    - add a named instance of Lemma A.1 on `𝓜 ⊆ 𝓜̄`.

**Hypotheses that are never used, and duplicates**

17. **`hd : DenseRange emb` is unused** in `lemma_A_1_ii`, `lemma_A_1_ii_bwd`,
    `not_equiv_of_vertex_limit(_bwd)`, `not_equiv_of_sweep(_bwd)` and the `not_topEquiv_of_*`
    forms (their docstrings say so). Drop it. Nit.
18. **Duplicated statements of the same printed item.** These are harmless, but the README should
    cite one of each:
    - `Reduction.vLog_eq_eq9` / `vLog_eq_eq9`;
    - `Reduction.fieldLog_eq_eq9` / `Game.fieldLog_eq_eq9`;
    - `Reduction.sTilde_eq_log_add` / `sTilde_eq_log_add_log`;
    - `Reduction.vLog_eq_half` / `vLog_eq_half_sum`;
    - `Characterisation.mpGame` / `ZeroSum.matchingPennies`;
    - `Hamiltonian.lipschitzWith_fieldLog` / `Game.lipschitzWith_fieldLog`;
    - `Energy.existsUnique_vLog_zero_iff` / `Characterisation.existsUnique_vLog_eq_zero_iff`;
    - `Energy.vLin_eq_zero_iff` / `Characterisation.vLin_eq_zero_iff_sigmoid_eq` (with two
      identical DEVIATIONs);
    - two `vLog_strictMono`;
    - two `fieldLog_eq_zero_iff`.

**Nothing vacuous or convention-dependent was found.**
- Every logarithm is of a positive argument.
- Every division is by a non-zero denominator, or carries a hypothesis (`Δ₀ ≠ Δ₁`).
- `Real.sqrt` is applied only to non-negative arguments.
- Every integrand is continuous, and `dilog` is used only on `(-∞, 0)`.
- `deriv` is applied only to differentiable functions.
- The `EReal` extension is order-theoretic.
- Each universal statement over flows has an existence theorem: `Game.existsUnique_phaseFlow_*`,
  `Game.existsUnique_simplexFlow_*`, `NecessityStrict.exists_isLogSolution/_isLinSolution`,
  `ZeroSum.rotFlow`.
- The witnesses that keep hypotheses satisfiable exist: `gLog`, `hLin`, `step0Game_isPhaseFlow`,
  `exists_isEnergyMatch`, the Stag Hunt, `pdFig2`.

**Docstring quotations.** The quotations were compared with the PDF:
- Theorem 3.1 and the `𝒟`/`ℰ` sentences, Definition 3.1, footnote 7;
- Proposition 3.1, Proposition 3.2 and their proofs; Corollary 3.1; Remark 3.2;
- the p. 25 paragraph and Figure 2;
- Proposition 3.3, Remark 3.3, Corollary 3.2, the Hessian bullets, the zero-sum paragraph,
  Figure 3;
- Lemma A.1, the relabelling paragraph;
- the Part II opening ("on the complement `ℰ`, boundary sign agreement dictates identical global
  phase portraits"), Steps 0-5, Part III.

They are accurate. Pages are cited by printed number, and no LaTeX labels or line numbers occur.
The only alterations are flagged in the docstrings:
- "[has]" for "admits" (`prop_3_2_consequence`) and "[have]" for "admit" (`prop_3_3`);
- "[with]" for "admitting" (`lemma_A_1_i`);
- "[`ℝ²`]" for "the plane".

These are forced by the project's banned-substring rule.

Outside this scope: `NecessityHalf.lean` still uses the process code "Item D4" in six places. The
Sections 1-2 review already reported this.

---

## Addendum: changes made after this review

Added by the person assembling the project, not by the reviewer. Numbers refer to Section 6
above.

1. The sign displays: `appA_display_sign_of_limit` and `appA_display_sign_of_limit_ereal` state
   them as signs of the limits; the docstrings give both readings; `appA_display_*_false` →
   `appA_display_*_limit_of_sign_fails`.
2. Added `Characterisation.exists_not_inD_indifferent_outside_classes` (a game with a fully
   indifferent agent, outside the three classes under every relabelling); the docstring of
   `exists_not_inD_outside_classes` is corrected.
3. The header of `Energy.lean` is corrected.
4. The list of what is not proved above `Sufficiency.IsStep5Equiv` is completed.
5. Added `Energy.centre_case_lin`, `Energy.saddle_case_lin`.
6. The docstring of `OrbitEquivalence.step0_cube_not_skew` is reworded; an example with distinct
   rest lines is added: `Sufficiency.step0_distinct_restLines_not_skew` (via
   `OrbitEquivalence.not_exists_skew_of_seq`).
7. `StagHunt.lean`: "about 43%".
8. `IsPhaseFlow` cites footnote 7.
9. `cor_3_2` → `cor_3_2`.
10. `Game.rest_point_saddle_or_centre` → `Game.rest_point_linearisation_trichotomy`.
11. `Characterisation.vLog_le_of_nonpos` → `Characterisation.vLog_le_of_coord_of_nonpos`.
12. Added `Hessian.hessForm`, `Game.hessForm_hamLog_indefinite`, `Game.hessForm_hamLog_definite`,
    `Game.hessForm_hamLog_types`.
13. Added `cor_3_2_linear_period_unbounded`; not extended to every non-constant linear solution.
14. Added `sec_3_2_harmony_velocity_neg`. The Section 3.2 / Figure 2 block moved from
    `NecessityStrict.lean` to the new file `StrictDominance.lean`.
15. Added `Energy.fderiv_fieldLog_eq_jacLog`, `Energy.fderiv_fieldLin_eq_jacLin`.
16. Not done (transfer of the no-attractor results and of Lemma A.1 to `𝓜`).
17. Not done: the unused hypothesis `hd` is kept in `lemma_A_1_ii` and the mechanisms (their
    docstrings say that it is not used).
18. The duplicated statements are kept; `README.md` cites one of each.

import Mathlib

/-!
# Shared definitions

Definitions used by more than one module of the formalisation of
"Bayesian Replicator Dynamics and the Inversion of Strict Dominance in Bimatrix Games"
by Ruiz-Serra, Ay and Harré (arXiv:2610.36345). Results, equations, footnotes, figures and
appendix parts are cited by their numbers in the paper.

This file contains definitions only, so that a reader can check the *statements* of the
formalisation against the paper by reading this file and the theorem statements alone.

Contents, with the place in the paper (numbers as printed):

* `closedSimplex`, `openSimplex`, `replicatorField`, `IsCoupledSolution` : Section 1, eq. (1),
  eq. (3).
* `linFit`, `logFit`, `IsLinSolution`, `IsLogSolution` : eq. (4), eq. (5), eq. (6).
* `gauge`, `IsLogProbRow`, `ConvRepresentable`, `expMat`, `RowDominates`, `MixedDominates`,
  `NoMixedDominance`, `Equalises`, `StrictlyDominant` : Sections 2.3 to 2.5
  (Propositions 2.1, 2.2, 2.3; Corollaries 2.1, 2.2).
* `Payoffs`, `Game`, `Payoffs.Δ₀`, `Payoffs.Δ₁` (eq. (7)), `Payoffs.CondP` (eq. (8)),
  `Game.InD`, `Payoffs.μ`, `Payoffs.η` (eq. (10)) : Sections 3.2 and 3.3.
* `vLin`, `vLog`, `decoupled`, `Game.fieldLin`, `Game.fieldLog`, `IsPhaseFlow` : the scalar
  velocities of Section 3.2 and the phase flows in log-odds coordinates.
* `VertexPreservingEquiv`, `TopologicallyEquivalent`, `limitSet` : Definition 3.1 and the limit
  sets of Appendix A, for a state space `X` with a compactification `emb : X → Xbar`.
* `cemb`, `corners` : the log-odds model `X = ℝ × ℝ`, `Xbar = EReal × EReal`.
* `JointInterior`, `JointClosure`, `jointIncl`, `pureProfiles`, `IsSimplexFlow` : the model of
  Section 3.2 as printed, `X = 𝓜 = 𝓢°ₙ × 𝓢°ₘ`, `Xbar` its closure.
* `sTilde`, `dilog`, `STilde`, `Game.hamLog`, `Game.hamLin` : Sections 3.3, 3.4, Remark 3.3.

Conventions. Strategy 1 of the paper is index `0` of `Fin 2`, Strategy 2 is index `1`.
Agent B's payoff matrix is written from B's perspective (`B : Matrix κ ι ℝ`), as in Section 2.1.
`Real.log 0 = 0` in Mathlib; every definition below that takes a logarithm of a probability is
restricted to strictly positive probabilities.
-/

open Set Filter Topology

namespace DominanceInversion

/-! ## Simplices and the replicator equation (Section 1) -/

/-- The simplex `𝓢ₙ` of Section 1: all `x_i ≥ 0`, `Σ x_i = 1`. -/
def closedSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The open simplex `𝓢°ₙ` of Section 1: all `x_i > 0`, `Σ x_i = 1`. -/
def openSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

section Replicator

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The right-hand side of eq. (1): `x_i (f_i - f̄)` with `f̄ = Σ_j x_j f_j`. -/
def replicatorField (f x : ι → ℝ) : ι → ℝ := fun i => x i * (f i - ∑ j, x j * f j)

/-- The linear fitness of eq. (4): `f_i = (A y)_i`. -/
def linFit (A : Matrix ι κ ℝ) (y : κ → ℝ) : ι → ℝ := A.mulVec y

/-- The log-linear fitness of eq. (5): `f_i = (A ln y)_i = Σ_k A_ik ln y_k`. -/
noncomputable def logFit (A : Matrix ι κ ℝ) (y : κ → ℝ) : ι → ℝ :=
  fun i => ∑ k, A i k * Real.log (y k)

/-- `(x, y)` is an *interior trajectory* of the coupled replicator dynamics eq. (3) on the set
of times `s`, for fitnesses `f^A(x, y)` and `f^B(x, y)`. Both strategies stay in the open
simplices. The derivative is taken within `s`: two-sided for `s = univ`, and from the right at
`0` for `s = [0, ∞)`. (The definition is meant for intervals `s`: at an isolated point of `s`
the two derivative conditions say nothing.) -/
structure IsCoupledSolution (fA : (ι → ℝ) → (κ → ℝ) → ι → ℝ) (fB : (ι → ℝ) → (κ → ℝ) → κ → ℝ)
    (s : Set ℝ) (x : ℝ → ι → ℝ) (y : ℝ → κ → ℝ) : Prop where
  interior : ∀ t ∈ s, x t ∈ openSimplex ι ∧ y t ∈ openSimplex κ
  derivA : ∀ t ∈ s, HasDerivWithinAt x (replicatorField (fA (x t) (y t)) (x t)) s t
  derivB : ∀ t ∈ s, HasDerivWithinAt y (replicatorField (fB (x t) (y t)) (y t)) s t

/-- Interior trajectories of the bimatrix replicator equations of Section 2.1 (linear model). -/
def IsLinSolution (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (s : Set ℝ) (x : ℝ → ι → ℝ)
    (y : ℝ → κ → ℝ) : Prop :=
  IsCoupledSolution (fun _ y => linFit A y) (fun x _ => linFit B x) s x y

/-- Interior trajectories of the log-linear model, eq. (6) "and likewise for B". -/
def IsLogSolution (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (s : Set ℝ) (x : ℝ → ι → ℝ)
    (y : ℝ → κ → ℝ) : Prop :=
  IsCoupledSolution (fun _ y => logFit A y) (fun x _ => logFit B x) s x y

/-! ## Gauge, representability, dominance (Sections 2.3 to 2.5) -/

/-- The gauge transformation of Section 2.3: `A ↦ A + 𝟏 cᵀ`. -/
def gauge (A : Matrix ι κ ℝ) (c : κ → ℝ) : Matrix ι κ ℝ := fun i k => A i k + c k

/-- A row is "the entrywise logarithm of a probability vector" (Propositions 2.1, 2.2, 3.2). The
probability vector has strictly positive entries, since its logarithm must be a real row. -/
def IsLogProbRow (r : κ → ℝ) : Prop := ∃ p ∈ openSimplex κ, ∀ k, r k = Real.log (p k)

/-- The *conventional Bayesian representation* exists (Section 2.4): some gauge representative
`A + 𝟏 cᵀ` has every row equal to the entrywise logarithm of a probability vector. -/
def ConvRepresentable (A : Matrix ι κ ℝ) : Prop := ∃ c : κ → ℝ, ∀ i, IsLogProbRow (gauge A c i)

/-- The exponentiated payoffs `M = exp(A)`, entrywise (Proposition 2.2). -/
noncomputable def expMat (A : Matrix ι κ ℝ) : Matrix ι κ ℝ := fun i k => Real.exp (A i k)

/-- Row `i` dominates row `j` entrywise: `A_ik ≥ A_jk` for all `k`, with at least one strict
inequality (Propositions 2.1 and 2.3). -/
def RowDominates (A : Matrix ι κ ℝ) (i j : ι) : Prop :=
  (∀ k, A j k ≤ A i k) ∧ ∃ k, A j k < A i k

/-- `p` *weakly dominates* `q` in `M`: `pᵀ M ≥ qᵀ M` entrywise, with at least one strict
inequality (Section 2.4, before Proposition 2.2). -/
def MixedDominates (M : Matrix ι κ ℝ) (p q : ι → ℝ) : Prop :=
  (∀ k, (Matrix.vecMul q M) k ≤ (Matrix.vecMul p M) k) ∧
    ∃ k, (Matrix.vecMul q M) k < (Matrix.vecMul p M) k

/-- Condition (iii) of Proposition 2.2: no mixed strategy of the agent weakly dominates another
in `M`. -/
def NoMixedDominance (M : Matrix ι κ ℝ) : Prop :=
  ∀ p ∈ closedSimplex ι, ∀ q ∈ closedSimplex ι, ¬ MixedDominates M p q

/-- Condition (ii) of Proposition 2.2: `β` equalises the payoffs `M`, `(Mβ)_i = (Mβ)_j`. -/
def Equalises (M : Matrix ι κ ℝ) (β : κ → ℝ) : Prop := ∀ i j, M.mulVec β i = M.mulVec β j

/-- Strategy `i` strictly dominates every other strategy: `A_ik > A_jk` for all `j ≠ i` and all
`k` (Corollary 2.2). -/
def StrictlyDominant (A : Matrix ι κ ℝ) (i : ι) : Prop := ∀ j, j ≠ i → ∀ k, A j k < A i k

end Replicator

/-! ## Two-action games (Section 3.2) -/

/-- The payoffs `(R, S, T, P)` of one agent of a `2 × 2` game: the matrix `[[R, S], [T, P]]`. -/
structure Payoffs where
  R : ℝ
  S : ℝ
  T : ℝ
  P : ℝ

namespace Payoffs

variable (a : Payoffs)

/-- The payoff matrix `[[R, S], [T, P]]`. -/
def toMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![a.R, a.S; a.T, a.P]

/-- eq. (7): `Δ₀ = T - R`. -/
def Δ₀ : ℝ := a.T - a.R

/-- eq. (7): `Δ₁ = P - S`. -/
def Δ₁ : ℝ := a.P - a.S

/-- eq. (10): the interaction curvature `μ = (Δ₁ - Δ₀)/4`. -/
noncomputable def μ : ℝ := (a.Δ₁ - a.Δ₀) / 4

/-- eq. (10): the intrinsic bias `η = -(Δ₁ + Δ₀)/4`. -/
noncomputable def η : ℝ := -(a.Δ₁ + a.Δ₀) / 4

/-- eq. (8), the condition `𝒫_i`: `(Δ₀ Δ₁ > 0) ∨ (Δ₀ Δ₁ = 0 ∧ Δ₀ ≠ Δ₁)`. -/
def CondP : Prop := 0 < a.Δ₀ * a.Δ₁ ∨ (a.Δ₀ * a.Δ₁ = 0 ∧ a.Δ₀ ≠ a.Δ₁)

end Payoffs

/-- A `2 × 2` bimatrix game: a point `(R_i, S_i, T_i, P_i)`, `i ∈ {A, B}`, of `ℝ^{4 × 2}`. Each
agent's matrix is written from its own perspective. -/
structure Game where
  A : Payoffs
  B : Payoffs

/-- The set `𝒟` of Theorem 3.1: at least one agent satisfies `𝒫_i`. Its complement is `ℰ`. -/
def Game.InD (G : Game) : Prop := G.A.CondP ∨ G.B.CondP

/-! ## The scalar velocities and the phase flows in log-odds coordinates (Section 3.2) -/

/-- `v̇_Lin = -Δ₀ y₁ - Δ₁ y₂` as a function of the opponent's log-odds `w`, with `y₁ = σ(w)`. -/
noncomputable def vLin (Δ₀ Δ₁ w : ℝ) : ℝ :=
  -Δ₀ * Real.sigmoid w - Δ₁ * (1 - Real.sigmoid w)

/-- `v̇_Log = -Δ₀ ln y₁ - Δ₁ ln y₂` as a function of the opponent's log-odds `w`. -/
noncomputable def vLog (Δ₀ Δ₁ w : ℝ) : ℝ :=
  -Δ₀ * Real.log (Real.sigmoid w) - Δ₁ * Real.log (1 - Real.sigmoid w)

/-- A planar field that is "orthogonally decoupled": `v̇ = a(w)`, `ẇ = b(v)`. -/
def decoupled (a b : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (a z.2, b z.1)

/-- The linear vector field `𝒳_Lin` of a `2 × 2` game in the log-odds coordinates `(v, w)`. -/
noncomputable def Game.fieldLin (G : Game) : ℝ × ℝ → ℝ × ℝ :=
  decoupled (vLin G.A.Δ₀ G.A.Δ₁) (vLin G.B.Δ₀ G.B.Δ₁)

/-- The log-linear vector field `𝒳_Log` of a `2 × 2` game in the log-odds coordinates. -/
noncomputable def Game.fieldLog (G : Game) : ℝ × ℝ → ℝ × ℝ :=
  decoupled (vLog G.A.Δ₀ G.A.Δ₁) (vLog G.B.Δ₀ G.B.Δ₁)

/-- `φ` is the phase flow of the field `X` on `ℝ²` (footnote 7, Section 3.2): `φ z 0 = z`
and `t ↦ φ z t` solves `γ' = X(γ)` for all real times. -/
def IsPhaseFlow (X : ℝ × ℝ → ℝ × ℝ) (φ : ℝ × ℝ → ℝ → ℝ × ℝ) : Prop :=
  ∀ z, φ z 0 = z ∧ ∀ t, HasDerivAt (φ z) (X (φ z t)) t

/-! ## Topological equivalence (Definition 3.1) -/

/-- Definition 3.1. A *vertex-preserving topological equivalence* from the flow `φ` to the
flow `ψ` on a state space `X` (the paper's `𝓜`), whose closure is given as a map
`emb : X → Xbar` (the paper's `𝓜 ⊆ 𝓜̄`), with `V ⊆ Xbar` the pure-strategy vertices.

* `h` is a homeomorphism of `X`.
* `orbit_eq`: `h(𝒪(z, φ)) = 𝒪(h(z), ψ)` for every `z`.
* `τ` is continuous on `X × ℝ`, each `τ(z, ·)` is strictly increasing with `τ(z, 0) = 0`, and
  `h(φ(z, t)) = ψ(h(z), τ(z, t))`.
* `hbar` is a continuous extension of `h` to `Xbar` that fixes every vertex.

In the paper `φ = φ_Log` and `ψ = φ_Lin`. -/
structure VertexPreservingEquiv {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]
    (emb : X → Xbar) (V : Set Xbar) (φ ψ : X → ℝ → X) where
  h : X ≃ₜ X
  τ : X → ℝ → ℝ
  orbit_eq : ∀ z, h '' Set.range (φ z) = Set.range (ψ (h z))
  τ_continuous : Continuous (Function.uncurry τ)
  τ_strictMono : ∀ z, StrictMono (τ z)
  τ_zero : ∀ z, τ z 0 = 0
  conj : ∀ z t, h (φ z t) = ψ (h z) (τ z t)
  hbar : Xbar → Xbar
  hbar_continuous : Continuous hbar
  hbar_emb : ∀ z, hbar (emb z) = emb (h z)
  hbar_vertex : ∀ p ∈ V, hbar p = p

/-- Definition 3.1: `(X, φ)` is topologically equivalent to `(X, ψ)` in the vertex-preserving
sense. -/
def TopologicallyEquivalent {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]
    (emb : X → Xbar) (V : Set Xbar) (φ ψ : X → ℝ → X) : Prop :=
  Nonempty (VertexPreservingEquiv emb V φ ψ)

/-- Appendix A: the set `T^±(z, φ) ⊆ 𝓜̄` of limit points of `φ(z, t)` as `t → ±∞`
(`l = atTop` for `T⁺`, `l = atBot` for `T⁻`). -/
def limitSet {X Xbar : Type*} [TopologicalSpace Xbar] (emb : X → Xbar) (φ : X → ℝ → X)
    (l : Filter ℝ) (z : X) : Set Xbar :=
  {p | MapClusterPt p l (fun t => emb (φ z t))}

/-! ### The log-odds model: `X = ℝ × ℝ`, `Xbar = [-∞, ∞]²` (Proposition 3.1) -/

/-- The inclusion of `ℝ²` (the log-odds coordinates) in its compactification `[-∞, ∞]²`. -/
def cemb (z : ℝ × ℝ) : EReal × EReal := ((z.1 : EReal), (z.2 : EReal))

/-- The four pure-strategy vertices in log-odds coordinates: both coordinates are `±∞`. -/
def corners : Set (EReal × EReal) := {p | (p.1 = ⊤ ∨ p.1 = ⊥) ∧ (p.2 = ⊤ ∨ p.2 = ⊥)}

/-! ### The model as printed: `X = 𝓜 = 𝓢°ₙ × 𝓢°ₘ` with its closure (Section 3.2) -/

section Simplex

variable (ι κ : Type*) [Fintype ι] [Fintype κ]

/-- The open joint strategy manifold `𝓜 = 𝓢°ₙ × 𝓢°ₘ` of Section 3.2. -/
abbrev JointInterior : Type _ :=
  {p : (ι → ℝ) × (κ → ℝ) // p.1 ∈ openSimplex ι ∧ p.2 ∈ openSimplex κ}

/-- Its closure `𝓜̄ = 𝓢ₙ × 𝓢ₘ`. -/
abbrev JointClosure : Type _ :=
  {p : (ι → ℝ) × (κ → ℝ) // p.1 ∈ closedSimplex ι ∧ p.2 ∈ closedSimplex κ}

variable {ι κ}

/-- The inclusion `𝓜 ⊆ 𝓜̄`. -/
def jointIncl (z : JointInterior ι κ) : JointClosure ι κ :=
  ⟨z.1, ⟨fun i => (z.2.1.1 i).le, z.2.1.2⟩, ⟨fun k => (z.2.2.1 k).le, z.2.2.2⟩⟩

/-- The pure-strategy vertices of `𝓜̄`. -/
def pureProfiles [DecidableEq ι] [DecidableEq κ] : Set (JointClosure ι κ) :=
  {p | ∃ i k, p.1.1 = Pi.single i 1 ∧ p.1.2 = Pi.single k 1}

/-- `φ : 𝓜 × ℝ → 𝓜` is the phase flow of the coupled replicator dynamics eq. (3) with
fitnesses `f^A`, `f^B`. -/
def IsSimplexFlow (fA : (ι → ℝ) → (κ → ℝ) → ι → ℝ) (fB : (ι → ℝ) → (κ → ℝ) → κ → ℝ)
    (φ : JointInterior ι κ → ℝ → JointInterior ι κ) : Prop :=
  ∀ z, φ z 0 = z ∧
    IsCoupledSolution fA fB univ (fun t => (φ z t).1.1) (fun t => (φ z t).1.2)

end Simplex

/-! ## The Hamiltonian (Sections 3.3 and 3.4) -/

/-- Section 3.3: `s̃(w) = ln(y₁ y₂) = w - 2 ln(1 + e^w)`. -/
noncomputable def sTilde (w : ℝ) : ℝ := w - 2 * Real.log (1 + Real.exp w)

/-- The dilogarithm on `(-∞, 1]`, by its integral representation
`Li₂(x) = -∫₀ˣ ln(1 - t)/t dt`. (Mathlib has no dilogarithm.) -/
noncomputable def dilog (x : ℝ) : ℝ := -∫ t in (0:ℝ)..x, Real.log (1 - t) / t

/-- Proposition 3.3: `S̃(z) = z²/2 + 2 Li₂(-e^z)`. -/
noncomputable def STilde (z : ℝ) : ℝ := z ^ 2 / 2 + 2 * dilog (-Real.exp z)

/-- Proposition 3.3: `H(v, w) = μ_A w² - μ_B v² + 2 η_A S̃(w) - 2 η_B S̃(v)`. -/
noncomputable def Game.hamLog (G : Game) (v w : ℝ) : ℝ :=
  G.A.μ * w ^ 2 - G.B.μ * v ^ 2 + 2 * G.A.η * STilde w - 2 * G.B.η * STilde v

/-- Remark 3.3: `H_Lin(v, w) = 4 μ_A ln(1 + e^w) - Δ₁ᴬ w - 4 μ_B ln(1 + e^v) + Δ₁ᴮ v`. -/
noncomputable def Game.hamLin (G : Game) (v w : ℝ) : ℝ :=
  4 * G.A.μ * Real.log (1 + Real.exp w) - G.A.Δ₁ * w
    - 4 * G.B.μ * Real.log (1 + Real.exp v) + G.B.Δ₁ * v

end DominanceInversion

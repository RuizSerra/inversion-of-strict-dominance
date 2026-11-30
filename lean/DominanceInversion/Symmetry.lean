import DominanceInversion.Defs
import DominanceInversion.Equivalence
import DominanceInversion.Softplus
import DominanceInversion.LimitTransport

/-!
# Relabelling strategies and agents (Appendix A, Part I)

Appendix A, Part I, reduces the necessity proof of Theorem 3.1 to two normal forms:
"Relabelling strategies or agents as necessary, we may assume the agent satisfying `𝒫_i` is
Agent A, with `v̇_Log > 0 > v̇_Lin` on all of `𝓜`; relabelling Agent B's strategies if necessary
(which exchanges `Δ₀ᴬ` with `Δ₁ᴬ` and negates Agent B's own differentials, over which the case
analysis below is exhaustive), we may further assume `Δ₀ᴬ = 0 < Δ₁ᴬ` in any half-degenerate
case." This file makes the reduction a theorem.

Contents.

* The relabelled payoffs and games: `Payoffs.exchangeRows` (an agent's own two strategies are
  relabelled: the rows of its matrix are exchanged), `Payoffs.exchangeCols` (the opponent's
  strategies are relabelled: the columns are exchanged), `Game.exchangeAgents`, `Game.relabelA`,
  `Game.relabelB`; their effect on the differentials of eq. (7) (`Payoffs.Δ₀_exchangeRows`, ...)
  and on the matrices (`Payoffs.toMatrix_exchangeRows`, `Payoffs.toMatrix_exchangeCols`).
* The velocities are conjugate: `Symmetry.vLog_neg_coeffs`, `Symmetry.vLog_neg_arg`,
  `Symmetry.vLin_neg_coeffs`, `Symmetry.vLin_neg_arg`.
* The three maps of the log-odds plane, `Symmetry.swapVW : (v, w) ↦ (w, v)`,
  `Symmetry.negV : (v, w) ↦ (-v, w)`, `Symmetry.negW : (v, w) ↦ (v, -w)`, are involutions and
  extend to homeomorphisms of `[-∞, ∞]²` that permute `corners`.
* Phase flows are carried to phase flows of the relabelled game (`isPhaseFlow_exchangeAgents_log`
  and five siblings), and Definition 3.1 is invariant (`topologicallyEquivalent_swapVW_iff`,
  `topologicallyEquivalent_negV_iff`, `topologicallyEquivalent_negW_iff`).
* `Payoffs.CondP` (eq. (8)) and `Game.InD` are invariant (`Payoffs.condP_exchangeRows_iff`, ...,
  `Game.inD_relabelB_iff`).
* The normal forms: `Symmetry.normalForm_velocities` ("`v̇_Log > 0 > v̇_Lin` on all of `𝓜`") and
  the reduction `not_equiv_of_normalForms`.

The last section is about Definition 3.1 itself (it is directional; its orbit condition):

* `Symmetry.image_range_subset_of_conj`, `Symmetry.orbit_eq_of_conj_of_surjective`,
  `Symmetry.surjective_of_orbit_eq`, `Symmetry.arctanEquiv_not_surjective`,
  `Symmetry.conj_without_orbit_eq`, `Symmetry.orbit_eq_of_flow`: the orbit condition and the
  surjectivity of `τ(z, ·)`; for flows the orbit condition is implied by the time change.
* `Symmetry.topologicallyEquivalent_symm_of_injective`: the relation is symmetric when `h̄` is
  injective and every `τ(z, ·)` is onto `ℝ`.
* `Symmetry.definition_3_1_not_symmetric`: it is not symmetric in general, already in the
  log-odds model `ℝ² ⊆ [-∞, ∞]²` with the four corners, for phase flows of continuous fields.
-/

open Set Filter Topology

namespace DominanceInversion

/-! ## Relabelled games -/

namespace Payoffs

/-- The agent's own two strategies are relabelled: the rows of `[[R, S], [T, P]]` are exchanged,
giving `[[T, P], [R, S]]`. -/
def exchangeRows (a : Payoffs) : Payoffs := ⟨a.T, a.P, a.R, a.S⟩

/-- The opponent's two strategies are relabelled: the columns of `[[R, S], [T, P]]` are
exchanged, giving `[[S, R], [P, T]]`. -/
def exchangeCols (a : Payoffs) : Payoffs := ⟨a.S, a.R, a.P, a.T⟩

theorem toMatrix_exchangeRows (a : Payoffs) :
    a.exchangeRows.toMatrix = a.toMatrix.submatrix (Equiv.swap 0 1) id := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem toMatrix_exchangeCols (a : Payoffs) :
    a.exchangeCols.toMatrix = a.toMatrix.submatrix id (Equiv.swap 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem Δ₀_exchangeRows (a : Payoffs) : a.exchangeRows.Δ₀ = -a.Δ₀ := by
  simp only [Δ₀, exchangeRows]; ring

@[simp] theorem Δ₁_exchangeRows (a : Payoffs) : a.exchangeRows.Δ₁ = -a.Δ₁ := by
  simp only [Δ₁, exchangeRows]; ring

@[simp] theorem Δ₀_exchangeCols (a : Payoffs) : a.exchangeCols.Δ₀ = a.Δ₁ := rfl

@[simp] theorem Δ₁_exchangeCols (a : Payoffs) : a.exchangeCols.Δ₁ = a.Δ₀ := rfl

@[simp] theorem exchangeRows_exchangeRows (a : Payoffs) : a.exchangeRows.exchangeRows = a := rfl

@[simp] theorem exchangeCols_exchangeCols (a : Payoffs) : a.exchangeCols.exchangeCols = a := rfl

/-- eq. (8): `𝒫_i` is invariant when the agent's own strategies are relabelled. -/
theorem condP_exchangeRows_iff (a : Payoffs) : a.exchangeRows.CondP ↔ a.CondP := by
  simp only [CondP, Δ₀_exchangeRows, Δ₁_exchangeRows, neg_mul_neg, ne_eq, neg_inj]

/-- eq. (8): `𝒫_i` is invariant when the opponent's strategies are relabelled. -/
theorem condP_exchangeCols_iff (a : Payoffs) : a.exchangeCols.CondP ↔ a.CondP := by
  simp only [CondP, Δ₀_exchangeCols, Δ₁_exchangeCols, mul_comm a.Δ₁ a.Δ₀, ne_eq, eq_comm]

end Payoffs

namespace Game

/-- The two agents are exchanged. -/
def exchangeAgents (G : Game) : Game := ⟨G.B, G.A⟩

/-- Agent A's two strategies are relabelled: A's rows and B's columns are exchanged. -/
def relabelA (G : Game) : Game := ⟨G.A.exchangeRows, G.B.exchangeCols⟩

/-- Agent B's two strategies are relabelled: A's columns and B's rows are exchanged. -/
def relabelB (G : Game) : Game := ⟨G.A.exchangeCols, G.B.exchangeRows⟩

@[simp] theorem exchangeAgents_exchangeAgents (G : Game) :
    G.exchangeAgents.exchangeAgents = G := rfl

@[simp] theorem relabelA_relabelA (G : Game) : G.relabelA.relabelA = G := rfl

@[simp] theorem relabelB_relabelB (G : Game) : G.relabelB.relabelB = G := rfl

/-- `𝒟` is invariant under the exchange of the agents. -/
theorem inD_exchangeAgents_iff (G : Game) : G.exchangeAgents.InD ↔ G.InD := by
  simp only [InD, exchangeAgents]
  exact or_comm

/-- `𝒟` is invariant under the relabelling of Agent A's strategies. -/
theorem inD_relabelA_iff (G : Game) : G.relabelA.InD ↔ G.InD := by
  simp only [InD, relabelA, Payoffs.condP_exchangeRows_iff, Payoffs.condP_exchangeCols_iff]

/-- `𝒟` is invariant under the relabelling of Agent B's strategies. -/
theorem inD_relabelB_iff (G : Game) : G.relabelB.InD ↔ G.InD := by
  simp only [InD, relabelB, Payoffs.condP_exchangeRows_iff, Payoffs.condP_exchangeCols_iff]

end Game

/-! ## The velocities are conjugate -/

namespace Symmetry

/-- Negating both differentials negates the log-linear velocity:
`-(vLog Δ₀ Δ₁ w) = vLog (-Δ₀) (-Δ₁) w`. -/
theorem vLog_neg_coeffs (Δ₀ Δ₁ w : ℝ) : vLog (-Δ₀) (-Δ₁) w = -vLog Δ₀ Δ₁ w := by
  simp only [vLog]; ring

/-- Relabelling the opponent's strategies (`w ↦ -w`) exchanges the differentials:
`vLog Δ₀ Δ₁ (-v) = vLog Δ₁ Δ₀ v`. -/
theorem vLog_neg_arg (Δ₀ Δ₁ v : ℝ) : vLog Δ₀ Δ₁ (-v) = vLog Δ₁ Δ₀ v := by
  rw [vLog_eq_splus, vLog_eq_splus, neg_neg]; ring

/-- `-(vLin Δ₀ Δ₁ w) = vLin (-Δ₀) (-Δ₁) w`. -/
theorem vLin_neg_coeffs (Δ₀ Δ₁ w : ℝ) : vLin (-Δ₀) (-Δ₁) w = -vLin Δ₀ Δ₁ w := by
  simp only [vLin]; ring

/-- `vLin Δ₀ Δ₁ (-v) = vLin Δ₁ Δ₀ v`. -/
theorem vLin_neg_arg (Δ₀ Δ₁ v : ℝ) : vLin Δ₀ Δ₁ (-v) = vLin Δ₁ Δ₀ v := by
  simp only [vLin, Real.sigmoid_neg]; ring

/-! ## The three maps of the log-odds plane and of `[-∞, ∞]²` -/

/-- Exchanging the agents: `(v, w) ↦ (w, v)`. -/
def swapVW (z : ℝ × ℝ) : ℝ × ℝ := (z.2, z.1)

/-- Relabelling Agent A's strategies: `(v, w) ↦ (-v, w)`. -/
def negV (z : ℝ × ℝ) : ℝ × ℝ := (-z.1, z.2)

/-- Relabelling Agent B's strategies: `(v, w) ↦ (v, -w)`. -/
def negW (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

theorem swapVW_swapVW (z : ℝ × ℝ) : swapVW (swapVW z) = z := rfl

theorem negV_negV (z : ℝ × ℝ) : negV (negV z) = z := by simp [negV]

theorem negW_negW (z : ℝ × ℝ) : negW (negW z) = z := by simp [negW]

/-- `(v, w) ↦ (w, v)` as a homeomorphism of `ℝ²`. -/
def swapVWHomeo : ℝ × ℝ ≃ₜ ℝ × ℝ := Homeomorph.prodComm ℝ ℝ

/-- `(v, w) ↦ (-v, w)` as a homeomorphism of `ℝ²`. -/
def negVHomeo : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)

/-- `(v, w) ↦ (v, -w)` as a homeomorphism of `ℝ²`. -/
def negWHomeo : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)

/-- The extension of `swapVW` to `[-∞, ∞]²`. -/
noncomputable def swapVWBar : EReal × EReal ≃ₜ EReal × EReal := Homeomorph.prodComm EReal EReal

/-- The extension of `negV` to `[-∞, ∞]²`. -/
noncomputable def negVBar : EReal × EReal ≃ₜ EReal × EReal :=
  (Homeomorph.neg EReal).prodCongr (Homeomorph.refl EReal)

/-- The extension of `negW` to `[-∞, ∞]²`. -/
noncomputable def negWBar : EReal × EReal ≃ₜ EReal × EReal :=
  (Homeomorph.refl EReal).prodCongr (Homeomorph.neg EReal)

theorem coe_swapVWHomeo : ⇑swapVWHomeo = swapVW := rfl
theorem coe_negVHomeo : ⇑negVHomeo = negV := rfl
theorem coe_negWHomeo : ⇑negWHomeo = negW := rfl

theorem swapVWBar_apply (p : EReal × EReal) : swapVWBar p = (p.2, p.1) := rfl
theorem negVBar_apply (p : EReal × EReal) : negVBar p = (-p.1, p.2) := rfl
theorem negWBar_apply (p : EReal × EReal) : negWBar p = (p.1, -p.2) := rfl

theorem swapVWBar_cemb (z : ℝ × ℝ) : swapVWBar (cemb z) = cemb (swapVW z) := rfl

theorem negVBar_cemb (z : ℝ × ℝ) : negVBar (cemb z) = cemb (negV z) := by
  simp [negVBar_apply, cemb, negV]

theorem negWBar_cemb (z : ℝ × ℝ) : negWBar (cemb z) = cemb (negW z) := by
  simp [negWBar_apply, cemb, negW]

/-- An involution of `[-∞, ∞]²` that maps `corners` into `corners` maps it onto `corners`. -/
theorem image_corners_of_involutive (e : EReal × EReal ≃ₜ EReal × EReal)
    (hinv : ∀ p, e (e p) = p) (hmaps : ∀ p ∈ corners, e p ∈ corners) : e '' corners = corners := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hmaps q hq
  · intro hp
    exact ⟨e p, hmaps p hp, hinv p⟩

theorem swapVWBar_corners : swapVWBar '' corners = corners :=
  image_corners_of_involutive _ (fun _ => rfl) fun _ hp => ⟨hp.2, hp.1⟩

theorem negVBar_corners : negVBar '' corners = corners := by
  refine image_corners_of_involutive _ (fun p => by simp [negVBar_apply]) fun p hp => ?_
  rw [negVBar_apply]
  refine ⟨?_, hp.2⟩
  rcases hp.1 with h | h <;> simp [h]

theorem negWBar_corners : negWBar '' corners = corners := by
  refine image_corners_of_involutive _ (fun p => by simp [negWBar_apply]) fun p hp => ?_
  rw [negWBar_apply]
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with h | h <;> simp [h]

/-! ## Definition 3.1 is invariant under the three maps -/

/-- Conjugation of both flows by an involutive change of coordinates `e` of `ℝ²` that extends
to a homeomorphism `ebar` of `[-∞, ∞]²` mapping `corners` onto `corners`. -/
theorem topologicallyEquivalent_conj_iff (e : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (ebar : EReal × EReal ≃ₜ EReal × EReal) (hinv : ∀ z, e (e z) = z)
    (hemb : ∀ z, ebar (cemb z) = cemb (e z)) (hV : ebar '' corners = corners)
    (φ ψ : ℝ × ℝ → ℝ → ℝ × ℝ) :
    TopologicallyEquivalent cemb corners φ ψ ↔
      TopologicallyEquivalent cemb corners (fun z t => e (φ (e z) t))
        (fun z t => e (ψ (e z) t)) :=
  topologicallyEquivalent_transfer_iff e ebar hemb hV (fun z t => by simp only [hinv])
    (fun z t => by simp only [hinv])

end Symmetry

open Symmetry

/-- Definition 3.1 is invariant under the exchange of the agents, `(v, w) ↦ (w, v)`. -/
theorem topologicallyEquivalent_swapVW_iff (φ ψ : ℝ × ℝ → ℝ → ℝ × ℝ) :
    TopologicallyEquivalent cemb corners φ ψ ↔
      TopologicallyEquivalent cemb corners (fun z t => swapVW (φ (swapVW z) t))
        (fun z t => swapVW (ψ (swapVW z) t)) :=
  topologicallyEquivalent_conj_iff swapVWHomeo swapVWBar swapVW_swapVW swapVWBar_cemb
    swapVWBar_corners φ ψ

/-- Definition 3.1 is invariant under the relabelling of Agent A's strategies, `(v, w) ↦ (-v, w)`.
-/
theorem topologicallyEquivalent_negV_iff (φ ψ : ℝ × ℝ → ℝ → ℝ × ℝ) :
    TopologicallyEquivalent cemb corners φ ψ ↔
      TopologicallyEquivalent cemb corners (fun z t => negV (φ (negV z) t))
        (fun z t => negV (ψ (negV z) t)) :=
  topologicallyEquivalent_conj_iff negVHomeo negVBar negV_negV negVBar_cemb negVBar_corners φ ψ

/-- Definition 3.1 is invariant under the relabelling of Agent B's strategies, `(v, w) ↦ (v, -w)`.
-/
theorem topologicallyEquivalent_negW_iff (φ ψ : ℝ × ℝ → ℝ → ℝ × ℝ) :
    TopologicallyEquivalent cemb corners φ ψ ↔
      TopologicallyEquivalent cemb corners (fun z t => negW (φ (negW z) t))
        (fun z t => negW (ψ (negW z) t)) :=
  topologicallyEquivalent_conj_iff negWHomeo negWBar negW_negW negWBar_cemb negWBar_corners φ ψ

/-! ## Phase flows of the relabelled games -/

namespace Symmetry

theorem hasDerivAt_fst' {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun r => (γ r).1) γ'.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h

theorem hasDerivAt_snd' {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun r => (γ r).2) γ'.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t h

theorem hasDerivAt_swapVW {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun r => swapVW (γ r)) (swapVW γ') t :=
  (hasDerivAt_snd' h).prodMk (hasDerivAt_fst' h)

theorem hasDerivAt_negV {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun r => negV (γ r)) (negV γ') t :=
  (hasDerivAt_fst' h).neg.prodMk (hasDerivAt_snd' h)

theorem hasDerivAt_negW {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun r => negW (γ r)) (negW γ') t :=
  (hasDerivAt_fst' h).prodMk (hasDerivAt_snd' h).neg

/-- If an involution `s` of `ℝ²` commutes with differentiation of curves and carries the
field `F` to the field `F'` (`F' ∘ s = s ∘ F`), it carries phase flows of `F` to phase flows of
`F'`: `(z, t) ↦ s(φ(s z, t))`. -/
theorem isPhaseFlow_conj {F F' : ℝ × ℝ → ℝ × ℝ} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (s : ℝ × ℝ → ℝ × ℝ) (hinv : ∀ z, s (s z) = z)
    (hd : ∀ (γ : ℝ → ℝ × ℝ) (γ' : ℝ × ℝ) (t : ℝ), HasDerivAt γ γ' t →
      HasDerivAt (fun r => s (γ r)) (s γ') t)
    (hF : ∀ z, F' (s z) = s (F z)) (h : IsPhaseFlow F φ) :
    IsPhaseFlow F' (fun z t => s (φ (s z) t)) := by
  intro z
  refine ⟨by simp only [(h (s z)).1, hinv], fun t => ?_⟩
  rw [hF]
  exact hd _ _ _ ((h (s z)).2 t)

theorem fieldLog_exchangeAgents (G : Game) (z : ℝ × ℝ) :
    G.exchangeAgents.fieldLog (swapVW z) = swapVW (G.fieldLog z) := rfl

theorem fieldLin_exchangeAgents (G : Game) (z : ℝ × ℝ) :
    G.exchangeAgents.fieldLin (swapVW z) = swapVW (G.fieldLin z) := rfl

theorem fieldLog_relabelA (G : Game) (z : ℝ × ℝ) :
    G.relabelA.fieldLog (negV z) = negV (G.fieldLog z) := by
  simp only [Game.fieldLog, Game.relabelA, decoupled, negV, Payoffs.Δ₀_exchangeRows,
    Payoffs.Δ₁_exchangeRows, Payoffs.Δ₀_exchangeCols, Payoffs.Δ₁_exchangeCols, vLog_neg_coeffs,
    vLog_neg_arg]

theorem fieldLin_relabelA (G : Game) (z : ℝ × ℝ) :
    G.relabelA.fieldLin (negV z) = negV (G.fieldLin z) := by
  simp only [Game.fieldLin, Game.relabelA, decoupled, negV, Payoffs.Δ₀_exchangeRows,
    Payoffs.Δ₁_exchangeRows, Payoffs.Δ₀_exchangeCols, Payoffs.Δ₁_exchangeCols, vLin_neg_coeffs,
    vLin_neg_arg]

theorem fieldLog_relabelB (G : Game) (z : ℝ × ℝ) :
    G.relabelB.fieldLog (negW z) = negW (G.fieldLog z) := by
  simp only [Game.fieldLog, Game.relabelB, decoupled, negW, Payoffs.Δ₀_exchangeRows,
    Payoffs.Δ₁_exchangeRows, Payoffs.Δ₀_exchangeCols, Payoffs.Δ₁_exchangeCols, vLog_neg_coeffs,
    vLog_neg_arg]

theorem fieldLin_relabelB (G : Game) (z : ℝ × ℝ) :
    G.relabelB.fieldLin (negW z) = negW (G.fieldLin z) := by
  simp only [Game.fieldLin, Game.relabelB, decoupled, negW, Payoffs.Δ₀_exchangeRows,
    Payoffs.Δ₁_exchangeRows, Payoffs.Δ₀_exchangeCols, Payoffs.Δ₁_exchangeCols, vLin_neg_coeffs,
    vLin_neg_arg]

end Symmetry

/-- Exchanging the agents carries the log-linear phase flow of `G` to that of the exchanged
game. -/
theorem isPhaseFlow_exchangeAgents_log {G : Game} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow G.fieldLog φ) :
    IsPhaseFlow G.exchangeAgents.fieldLog (fun z t => swapVW (φ (swapVW z) t)) :=
  isPhaseFlow_conj swapVW swapVW_swapVW (fun _ _ _ => hasDerivAt_swapVW)
    (fieldLog_exchangeAgents G) h

/-- Exchanging the agents carries the linear phase flow of `G` to that of the exchanged game. -/
theorem isPhaseFlow_exchangeAgents_lin {G : Game} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow G.fieldLin φ) :
    IsPhaseFlow G.exchangeAgents.fieldLin (fun z t => swapVW (φ (swapVW z) t)) :=
  isPhaseFlow_conj swapVW swapVW_swapVW (fun _ _ _ => hasDerivAt_swapVW)
    (fieldLin_exchangeAgents G) h

/-- Relabelling Agent A's strategies carries the log-linear phase flow of `G` to that of the
relabelled game. -/
theorem isPhaseFlow_relabelA_log {G : Game} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow G.fieldLog φ) :
    IsPhaseFlow G.relabelA.fieldLog (fun z t => negV (φ (negV z) t)) :=
  isPhaseFlow_conj negV negV_negV (fun _ _ _ => hasDerivAt_negV) (fieldLog_relabelA G) h

/-- Relabelling Agent A's strategies carries the linear phase flow of `G` to that of the
relabelled game. -/
theorem isPhaseFlow_relabelA_lin {G : Game} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow G.fieldLin φ) :
    IsPhaseFlow G.relabelA.fieldLin (fun z t => negV (φ (negV z) t)) :=
  isPhaseFlow_conj negV negV_negV (fun _ _ _ => hasDerivAt_negV) (fieldLin_relabelA G) h

/-- Relabelling Agent B's strategies carries the log-linear phase flow of `G` to that of the
relabelled game. -/
theorem isPhaseFlow_relabelB_log {G : Game} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow G.fieldLog φ) :
    IsPhaseFlow G.relabelB.fieldLog (fun z t => negW (φ (negW z) t)) :=
  isPhaseFlow_conj negW negW_negW (fun _ _ _ => hasDerivAt_negW) (fieldLog_relabelB G) h

/-- Relabelling Agent B's strategies carries the linear phase flow of `G` to that of the
relabelled game. -/
theorem isPhaseFlow_relabelB_lin {G : Game} {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (h : IsPhaseFlow G.fieldLin φ) :
    IsPhaseFlow G.relabelB.fieldLin (fun z t => negW (φ (negW z) t)) :=
  isPhaseFlow_conj negW negW_negW (fun _ _ _ => hasDerivAt_negW) (fieldLin_relabelB G) h

/-! ## The normal forms -/

namespace Symmetry

/-- In the two normal forms, `Δ₀ᴬ, Δ₁ᴬ > 0` and `Δ₀ᴬ = 0 < Δ₁ᴬ`, "`v̇_Log > 0 > v̇_Lin` on all
of `𝓜`" (Appendix A, Part I). -/
theorem normalForm_velocities {Δ₀ Δ₁ : ℝ} (h : (0 < Δ₀ ∧ 0 < Δ₁) ∨ (Δ₀ = 0 ∧ 0 < Δ₁))
    (w : ℝ) : 0 < vLog Δ₀ Δ₁ w ∧ vLin Δ₀ Δ₁ w < 0 := by
  have hs0 := Real.sigmoid_pos w
  have hs1 := Real.sigmoid_lt_one w
  have hp0 := splus_pos (-w)
  have hp1 := splus_pos w
  rw [vLog_eq_splus]
  simp only [vLin]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · constructor
    · positivity
    · nlinarith [mul_pos h0 hs0, mul_pos h1 (sub_pos.2 hs1)]
  · subst h0
    constructor
    · nlinarith [mul_pos h1 hp1]
    · nlinarith [mul_pos h1 (sub_pos.2 hs1)]

/-- No pair of phase flows of the game is equivalent in the sense of Definition 3.1. -/
def NoEquiv (G : Game) : Prop :=
  ∀ φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ, IsPhaseFlow G.fieldLog φLog → IsPhaseFlow G.fieldLin φLin →
    ¬ TopologicallyEquivalent cemb corners φLog φLin

theorem noEquiv_of_exchangeAgents {G : Game} (h : NoEquiv G.exchangeAgents) : NoEquiv G :=
  fun _ _ hLog hLin hE => h _ _ (isPhaseFlow_exchangeAgents_log hLog)
    (isPhaseFlow_exchangeAgents_lin hLin) ((topologicallyEquivalent_swapVW_iff _ _).1 hE)

theorem noEquiv_of_relabelA {G : Game} (h : NoEquiv G.relabelA) : NoEquiv G :=
  fun _ _ hLog hLin hE => h _ _ (isPhaseFlow_relabelA_log hLog)
    (isPhaseFlow_relabelA_lin hLin) ((topologicallyEquivalent_negV_iff _ _).1 hE)

theorem noEquiv_of_relabelB {G : Game} (h : NoEquiv G.relabelB) : NoEquiv G :=
  fun _ _ hLog hLin hE => h _ _ (isPhaseFlow_relabelB_log hLog)
    (isPhaseFlow_relabelB_lin hLin) ((topologicallyEquivalent_negW_iff _ _).1 hE)

end Symmetry

/-- Appendix A, Part I: "Relabelling strategies or agents as necessary, we may assume the
agent satisfying `𝒫_i` is Agent A, with `v̇_Log > 0 > v̇_Lin` on all of `𝓜`; relabelling Agent B's
strategies if necessary (which exchanges `Δ₀ᴬ` with `Δ₁ᴬ` and negates Agent B's own
differentials, over which the case analysis below is exhaustive), we may further assume
`Δ₀ᴬ = 0 < Δ₁ᴬ` in any half-degenerate case."

The reduction of the necessity half of Theorem 3.1 to the two normal forms: if no equivalence
exists for every game with `Δ₀ᴬ, Δ₁ᴬ > 0` (`hstrict`) and for every game with `Δ₀ᴬ = 0 < Δ₁ᴬ`
(`hhalf`), whatever Agent B's payoffs, then no equivalence exists for any game in `𝒟`. -/
theorem not_equiv_of_normalForms
    (hstrict : ∀ G : Game, 0 < G.A.Δ₀ → 0 < G.A.Δ₁ → ∀ φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ,
      IsPhaseFlow G.fieldLog φLog → IsPhaseFlow G.fieldLin φLin →
      ¬ TopologicallyEquivalent cemb corners φLog φLin)
    (hhalf : ∀ G : Game, G.A.Δ₀ = 0 → 0 < G.A.Δ₁ → ∀ φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ,
      IsPhaseFlow G.fieldLog φLog → IsPhaseFlow G.fieldLin φLin →
      ¬ TopologicallyEquivalent cemb corners φLog φLin)
    (G : Game) (hG : G.InD) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLog φLin := by
  -- the half-degenerate case `Δ₀ᴬ = 0 ≠ Δ₁ᴬ`
  have half : ∀ G : Game, G.A.Δ₀ = 0 → G.A.Δ₁ ≠ 0 → NoEquiv G := by
    intro G h0 h1
    rcases h1.lt_or_gt with h1 | h1
    · apply noEquiv_of_relabelA
      exact hhalf G.relabelA (by simp [Game.relabelA, h0])
        (by simp only [Game.relabelA, Payoffs.Δ₁_exchangeRows]; linarith)
    · exact hhalf G h0 h1
  -- every game in which Agent A satisfies `𝒫_A`
  have key : ∀ G : Game, G.A.CondP → NoEquiv G := by
    intro G hA
    rcases hA with hpos | ⟨hzero, hne⟩
    · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact hstrict G h0 h1
      · apply noEquiv_of_relabelA
        exact hstrict G.relabelA
          (by simp only [Game.relabelA, Payoffs.Δ₀_exchangeRows]; linarith)
          (by simp only [Game.relabelA, Payoffs.Δ₁_exchangeRows]; linarith)
    · rcases mul_eq_zero.1 hzero with h0 | h1
      · exact half G h0 (by rw [h0] at hne; exact fun h => hne h.symm)
      · apply noEquiv_of_relabelB
        refine half G.relabelB (by simp [Game.relabelB, h1]) ?_
        simp only [Game.relabelB, Payoffs.Δ₁_exchangeCols]
        rw [h1] at hne
        exact hne
  rcases hG with hA | hB
  · exact key G hA φLog φLin hLog hLin
  · exact noEquiv_of_exchangeAgents (key G.exchangeAgents hB) φLog φLin hLog hLin

/-! ## Definition 3.1: the orbit condition, and the direction of the relation

Definition 3.1 defines "`(𝓜, 𝒳_Log)` is topologically equivalent to `(𝓜, 𝒳_Lin)`". It lists the
orbit condition `h(𝒪(z, φ_Log)) = 𝒪(h(z), φ_Lin)` and the time change `τ`, and asks only that `h`
have a continuous extension `h̄` fixing the vertices. This section records what follows.

* The orbit condition and `τ`: one inclusion always follows from the time change
  (`image_range_subset_of_conj`); equality follows when `τ(z, ·)` is onto `ℝ`
  (`orbit_eq_of_conj_of_surjective`); conversely the orbit condition forces `τ(z, ·)` onto when
  the orbit of `h(z)` is injective (`surjective_of_orbit_eq`), but not at a rest point
  (`arctanEquiv`, `arctanEquiv_not_surjective`); for maps that are not flows the orbit condition
  is independent (`conj_without_orbit_eq`); for flows it is implied by the other clauses, and
  `τ(z, ·)` is onto except at rest points (`orbit_eq_of_flow`).
* Symmetry: the relation is symmetric when `h̄` is injective and every `τ(z, ·)` is onto
  (`topologicallyEquivalent_symm_of_injective`), but not in general, even in the log-odds model
  with the four corners and for phase flows of continuous fields
  (`definition_3_1_not_symmetric`).
-/

namespace Symmetry

open Function

section OrbitCondition

variable {X : Type*}

/-- The time-change clause of Definition 3.1 alone gives `h(𝒪(z, φ)) = ψ(h(z), τ(z, ℝ))`. -/
theorem image_range_eq_of_conj {φ ψ : X → ℝ → X} {h : X → X} {τ : X → ℝ → ℝ}
    (conj : ∀ z t, h (φ z t) = ψ (h z) (τ z t)) (z : X) :
    h '' range (φ z) = ψ (h z) '' range (τ z) := by
  ext q
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨τ z t, ⟨t, rfl⟩, (conj z t).symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨φ z t, ⟨t, rfl⟩, conj z t⟩

/-- One inclusion of the orbit condition always follows from the time-change clause:
`h(𝒪(z, φ)) ⊆ 𝒪(h(z), ψ)`. -/
theorem image_range_subset_of_conj {φ ψ : X → ℝ → X} {h : X → X} {τ : X → ℝ → ℝ}
    (conj : ∀ z t, h (φ z t) = ψ (h z) (τ z t)) (z : X) :
    h '' range (φ z) ⊆ range (ψ (h z)) := by
  rw [image_range_eq_of_conj conj z]
  exact image_subset_range _ _

/-- If `τ(z, ·)` is onto `ℝ`, the orbit condition follows from the time-change clause. -/
theorem orbit_eq_of_conj_of_surjective {φ ψ : X → ℝ → X} {h : X → X} {τ : X → ℝ → ℝ}
    (conj : ∀ z t, h (φ z t) = ψ (h z) (τ z t)) {z : X} (hτ : Surjective (τ z)) :
    h '' range (φ z) = range (ψ (h z)) := by
  rw [image_range_eq_of_conj conj z, hτ.range_eq, image_univ]

/-- Conversely, if the orbit `t ↦ ψ(h(z), t)` is injective (neither periodic nor a rest point),
the orbit condition and the time-change clause force `τ(z, ·)` to be onto `ℝ`. -/
theorem surjective_of_orbit_eq {φ ψ : X → ℝ → X} {h : X → X} {τ : X → ℝ → ℝ}
    (conj : ∀ z t, h (φ z t) = ψ (h z) (τ z t)) {z : X}
    (horb : h '' range (φ z) = range (ψ (h z))) (hinj : Injective (ψ (h z))) :
    Surjective (τ z) := by
  intro s
  have hs : ψ (h z) s ∈ h '' range (φ z) := horb ▸ mem_range_self s
  rw [image_range_eq_of_conj conj z] at hs
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hs
  exact ⟨t, hinj ht⟩

/-- At a rest point the orbit condition does not force `τ(z, ·)` to be onto: an equivalence, in
the log-odds model, of the trivial flow (every point at rest) with itself whose time change is
`τ(z, t) = arctan t`. -/
noncomputable def arctanEquiv : VertexPreservingEquiv cemb corners (fun z _ => z)
    (fun z _ => z) where
  h := Homeomorph.refl (ℝ × ℝ)
  τ := fun _ t => Real.arctan t
  orbit_eq := fun _ => by simp
  τ_continuous := Real.continuous_arctan.comp continuous_snd
  τ_strictMono := fun _ => Real.arctan_strictMono
  τ_zero := fun _ => Real.arctan_zero
  conj := fun _ _ => rfl
  hbar := id
  hbar_continuous := continuous_id
  hbar_emb := fun _ => rfl
  hbar_vertex := fun _ _ => rfl

theorem arctanEquiv_not_surjective (z : ℝ × ℝ) : ¬ Surjective (arctanEquiv.τ z) := by
  intro h
  obtain ⟨t, ht⟩ := h 2
  have := Real.arctan_lt_pi_div_two t
  have : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
  simp only [arctanEquiv] at ht
  linarith

/-- For maps `φ`, `ψ` that are not flows, the other clauses of Definition 3.1 do not imply the
orbit condition: `φ(z, t) = z + arctan t`, `ψ(z, s) = z + s`, `h = id` and `τ(z, t) = arctan t`
satisfy `h(φ(z,t)) = ψ(h(z), τ(z,t))` with `τ` continuous, strictly increasing and
`τ(z, 0) = 0`, but `h(𝒪(0, φ)) ≠ 𝒪(0, ψ)`. Compare `orbit_eq_of_flow`. -/
theorem conj_without_orbit_eq :
    ∃ (φ ψ τ : ℝ → ℝ → ℝ), Continuous (uncurry τ) ∧ (∀ z, StrictMono (τ z)) ∧
      (∀ z, τ z 0 = 0) ∧ (∀ z t, φ z t = ψ z (τ z t)) ∧ range (φ 0) ≠ range (ψ 0) := by
  refine ⟨fun z t => z + Real.arctan t, fun z s => z + s, fun _ t => Real.arctan t,
    Real.continuous_arctan.comp continuous_snd, fun _ => Real.arctan_strictMono,
    fun _ => Real.arctan_zero, fun _ _ => rfl, fun h => ?_⟩
  have h2 : (2 : ℝ) ∈ range (fun s : ℝ => (0 : ℝ) + s) := ⟨2, by ring⟩
  rw [← h] at h2
  obtain ⟨t, ht⟩ := h2
  have := Real.arctan_lt_pi_div_two t
  have : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
  simp only [zero_add] at ht
  linarith

end OrbitCondition

section Flows

variable {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- For a flow (group law), a point fixed for all times in an open interval around `0` is a rest
point. -/
theorem forall_fixed_of_Ioo {ψ : X → ℝ → X} (hadd : ∀ x s t, ψ (ψ x s) t = ψ x (s + t))
    {p : X} {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hfix : ∀ r ∈ Ioo a b, ψ p r = p) (s : ℝ) :
    ψ p s = p := by
  have hn : ∀ n : ℕ, ∀ r ∈ Ioo a b, ψ p (n * r) = p := by
    intro n
    induction n with
    | zero => intro r _; simpa using hfix 0 ⟨ha, hb⟩
    | succ n ih =>
      intro r hr
      rw [Nat.cast_succ, add_mul, one_mul, ← hadd, ih r hr, hfix r hr]
  set m := min (-a) b with hm
  have hm0 : 0 < m := lt_min (neg_pos.2 ha) hb
  obtain ⟨n, hn'⟩ := exists_nat_gt (|s| / m)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg s) hm0.le) hn'
  have hr : s / n ∈ Ioo a b := by
    have h1 : |s / n| < m := by
      rw [abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
      rw [div_lt_iff₀ hm0] at hn'
      linarith
    rw [abs_lt] at h1
    constructor
    · have : m ≤ -a := min_le_left _ _
      linarith
    · have : m ≤ b := min_le_right _ _
      linarith
  have := hn n (s / n) hr
  rwa [mul_div_cancel₀ s hnpos.ne'] at this

/-- If the time change `τ(z, ·)` converges along `l = atTop` or `atBot`, then `z` is a rest
point of `φ` and `h(z)` a rest point of `ψ`. -/
theorem rest_of_tendsto_time [T2Space X] {φ ψ : X → ℝ → X} (h : X ≃ₜ X) (τ : X → ℝ → ℝ)
    (hτc : ∀ z, Continuous (τ z)) (hτm : ∀ z, StrictMono (τ z)) (hτ0 : ∀ z, τ z 0 = 0)
    (conj : ∀ z t, h (φ z t) = ψ (h z) (τ z t))
    (hφadd : ∀ z s t, φ (φ z s) t = φ z (s + t)) (hφc : ∀ t, Continuous fun z => φ z t)
    (hψ0 : ∀ y, ψ y 0 = y) (hψadd : ∀ y s t, ψ (ψ y s) t = ψ y (s + t))
    (hψc : ∀ y, Continuous (ψ y)) {z : X} {l : Filter ℝ} [NeBot l]
    (hl : ∀ s, Tendsto (fun t => t + s) l l) {L : ℝ} (hL : Tendsto (τ z) l (𝓝 L)) :
    (∀ s, ψ (h z) s = h z) ∧ ∀ t, φ z t = z := by
  set p := ψ (h z) L
  set q := h.symm p
  -- `φ(z, t) → q`
  have h1 : Tendsto (fun t => h (φ z t)) l (𝓝 p) := by
    simp only [conj]
    exact ((hψc (h z)).tendsto L).comp hL
  have h2 : Tendsto (fun t => φ z t) l (𝓝 q) := by
    have := (h.symm.continuous.tendsto p).comp h1
    simpa [Function.comp_def] using this
  -- `q` is a rest point of `φ`
  have hq : ∀ s, φ q s = q := by
    intro s
    have h3 : Tendsto (fun t => φ z (t + s)) l (𝓝 q) := h2.comp (hl s)
    have h4 : Tendsto (fun t => φ z (t + s)) l (𝓝 (φ q s)) := by
      have := ((hφc s).tendsto q).comp h2
      simpa [Function.comp_def, hφadd] using this
    exact tendsto_nhds_unique h4 h3
  -- `p = h q` is a rest point of `ψ`
  have hp : ∀ s, ψ p s = p := by
    have hpq : h q = p := h.apply_symm_apply p
    have hfix : ∀ t, ψ p (τ q t) = p := fun t => by
      rw [← hpq, ← conj, hq]
    have hlo : τ q (-1) < 0 := by rw [← hτ0 q]; exact hτm q (by norm_num)
    have hhi : 0 < τ q 1 := by rw [← hτ0 q]; exact hτm q (by norm_num)
    refine forall_fixed_of_Ioo hψadd hlo hhi fun r hr => ?_
    obtain ⟨t, -, ht⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
      (hτc q).continuousOn hr
    rw [← ht]
    exact hfix t
  -- hence `h(z) = p` and both points are rest points
  have hψz : ∀ s, ψ (h z) s = p := by
    intro s
    have := hψadd (h z) L (s - L)
    rw [add_sub_cancel] at this
    rw [← this]
    exact hp _
  have hzp : h z = p := by rw [← hψ0 (h z)]; exact hψz 0
  refine ⟨fun s => by rw [hψz, hzp], fun t => h.injective ?_⟩
  rw [conj, hψz, hzp]

/-- For flows, the orbit condition of Definition 3.1 follows from the other clauses: if `φ` and
`ψ` satisfy the group law, `φ(·, t)` and `ψ(y, ·)` are continuous, and
`h(φ(z,t)) = ψ(h(z), τ(z,t))` with `τ(z, ·)` continuous, strictly increasing and `τ(z, 0) = 0`,
then `h(𝒪(z, φ)) = 𝒪(h(z), ψ)` for every `z`. Moreover `τ(z, ·)` is onto `ℝ` unless `z` is a
rest point. -/
theorem orbit_eq_of_flow [T2Space X] {φ ψ : X → ℝ → X} (h : X ≃ₜ X) (τ : X → ℝ → ℝ)
    (hτc : ∀ z, Continuous (τ z)) (hτm : ∀ z, StrictMono (τ z)) (hτ0 : ∀ z, τ z 0 = 0)
    (conj : ∀ z t, h (φ z t) = ψ (h z) (τ z t))
    (hφadd : ∀ z s t, φ (φ z s) t = φ z (s + t)) (hφc : ∀ t, Continuous fun z => φ z t)
    (hψ0 : ∀ y, ψ y 0 = y) (hψadd : ∀ y s t, ψ (ψ y s) t = ψ y (s + t))
    (hψc : ∀ y, Continuous (ψ y)) (z : X) :
    (h '' range (φ z) = range (ψ (h z))) ∧ ((∃ t, φ z t ≠ z) → Surjective (τ z)) := by
  have hrest : (∀ s, ψ (h z) s = h z) ∧ (∀ t, φ z t = z) → h '' range (φ z) = range (ψ (h z)) := by
    rintro ⟨hψz, hφz⟩
    have e1 : range (φ z) = {z} := by
      ext x
      simp only [mem_range, mem_singleton_iff, hφz]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
    have e2 : range (ψ (h z)) = {h z} := by
      ext x
      simp only [mem_range, mem_singleton_iff, hψz]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
    rw [e1, e2, image_singleton]
  have hmono := (hτm z).monotone
  by_cases hab : BddAbove (range (τ z))
  · have hr := rest_of_tendsto_time h τ hτc hτm hτ0 conj hφadd hφc hψ0 hψadd hψc
      (l := atTop) (fun s => tendsto_atTop_add_const_right _ s tendsto_id)
      (tendsto_atTop_ciSup hmono hab)
    exact ⟨hrest hr, fun ⟨t, ht⟩ => (ht (hr.2 t)).elim⟩
  by_cases hbb : BddBelow (range (τ z))
  · have hr := rest_of_tendsto_time h τ hτc hτm hτ0 conj hφadd hφc hψ0 hψadd hψc
      (l := atBot) (fun s => tendsto_atBot_add_const_right _ s tendsto_id)
      (tendsto_atBot_ciInf hmono hbb)
    exact ⟨hrest hr, fun ⟨t, ht⟩ => (ht (hr.2 t)).elim⟩
  have hsurj : Surjective (τ z) := by
    refine (hτc z).surjective ?_ ?_
    · refine tendsto_atTop_atTop_of_monotone hmono fun b => ?_
      rw [not_bddAbove_iff] at hab
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hab b
      exact ⟨a, ha.le⟩
    · refine tendsto_atBot_atBot_of_monotone hmono fun b => ?_
      rw [not_bddBelow_iff] at hbb
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hbb b
      exact ⟨a, ha.le⟩
  exact ⟨by rw [image_range_eq_of_conj conj z, hsurj.range_eq, image_univ], fun _ => hsurj⟩

end Flows

section SymmetricCase

/-- The inverses of a jointly continuous family of strictly increasing maps of `ℝ` form a jointly
continuous family. -/
theorem continuous_uncurry_of_inverse {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ → ℝ}
    (hf : Continuous (uncurry f)) (hmono : ∀ z, StrictMono (f z))
    (hg : ∀ z s, f z (g z s) = s) : Continuous (uncurry g) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have hc : ∀ a : ℝ, Continuous fun p : Z × ℝ => f p.1 a := fun a =>
    hf.comp (continuous_fst.prodMk continuous_const)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h1 : f p₀.1 a < p₀.2 := by
      have := hmono p₀.1 ha
      rwa [show uncurry g p₀ = g p₀.1 p₀.2 from rfl, hg] at this
    have hev : ∀ᶠ p : Z × ℝ in 𝓝 p₀, f p.1 a < p.2 :=
      (hc a).continuousAt.eventually_lt continuous_snd.continuousAt h1
    filter_upwards [hev] with p hp
    rw [← hg p.1 p.2] at hp
    exact (hmono p.1).lt_iff_lt.1 hp
  · have h1 : p₀.2 < f p₀.1 b := by
      have := hmono p₀.1 hb
      rwa [show uncurry g p₀ = g p₀.1 p₀.2 from rfl, hg] at this
    have hev : ∀ᶠ p : Z × ℝ in 𝓝 p₀, p.2 < f p.1 b :=
      continuous_snd.continuousAt.eventually_lt (hc b).continuousAt h1
    filter_upwards [hev] with p hp
    rw [← hg p.1 p.2] at hp
    exact (hmono p.1).lt_iff_lt.1 hp

variable {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]

/-- If `Xbar` is compact Hausdorff and `X` is dense in it, then `h̄` is onto. -/
theorem hbar_surjective [CompactSpace Xbar] [T2Space Xbar] {emb : X → Xbar} {V : Set Xbar}
    {φ ψ : X → ℝ → X} (E : VertexPreservingEquiv emb V φ ψ) (hd : DenseRange emb) :
    Surjective E.hbar := by
  have hcl : IsClosed (range E.hbar) := (isCompact_range E.hbar_continuous).isClosed
  have hsub : range emb ⊆ range E.hbar := by
    rintro _ ⟨y, rfl⟩
    exact ⟨emb (E.h.symm y), by rw [E.hbar_emb, E.h.apply_symm_apply]⟩
  intro p
  exact hcl.closure_subset (closure_mono hsub (hd p))

/-- Definition 3.1 reversed, when `h̄` is injective and every `τ(z, ·)` is onto `ℝ`: `h⁻¹`,
`τ'(y, ·) = τ(h⁻¹ y, ·)⁻¹` and `h̄⁻¹` form a vertex-preserving equivalence from `ψ` to `φ`. -/
noncomputable def equivSymmOfInjective [CompactSpace Xbar] [T2Space Xbar]
    {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X} (E : VertexPreservingEquiv emb V φ ψ)
    (hd : DenseRange emb) (hinj : Injective E.hbar) (hτ : ∀ z, Surjective (E.τ z)) :
    VertexPreservingEquiv emb V ψ φ :=
  let H : Xbar ≃ₜ Xbar := (E.hbar_continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective E.hbar ⟨hinj, hbar_surjective E hd⟩))
  have hH : ∀ p, H p = E.hbar p := fun _ => rfl
  let g : X → ℝ → ℝ := fun y => surjInv (hτ (E.h.symm y))
  have hg : ∀ y s, E.τ (E.h.symm y) (g y s) = s := fun y s => surjInv_eq (hτ (E.h.symm y)) s
  { h := E.h.symm
    τ := g
    orbit_eq := fun y => by
      have := E.orbit_eq (E.h.symm y)
      rw [E.h.apply_symm_apply] at this
      rw [← this, image_image]
      simp only [Homeomorph.symm_apply_apply, image_id']
    τ_continuous := by
      have hf : Continuous (uncurry fun y => E.τ (E.h.symm y)) :=
        E.τ_continuous.comp ((E.h.symm.continuous.comp continuous_fst).prodMk continuous_snd)
      exact continuous_uncurry_of_inverse hf (fun y => E.τ_strictMono _) hg
    τ_strictMono := fun y a b hab => by
      have := hab
      rw [← hg y a, ← hg y b] at this
      exact (E.τ_strictMono _).lt_iff_lt.1 this
    τ_zero := fun y => by
      apply (E.τ_strictMono (E.h.symm y)).injective
      rw [hg, E.τ_zero]
    conj := fun y s => by
      have := E.conj (E.h.symm y) (g y s)
      rw [hg, E.h.apply_symm_apply] at this
      rw [← this, Homeomorph.symm_apply_apply]
    hbar := H.symm
    hbar_continuous := H.symm.continuous
    hbar_emb := fun y => by
      rw [H.symm_apply_eq, hH, E.hbar_emb, E.h.apply_symm_apply]
    hbar_vertex := fun p hp => by
      rw [H.symm_apply_eq, hH, E.hbar_vertex p hp] }

/-- Symmetry of Definition 3.1 under extra hypotheses: if `h̄` is injective (hence a
homeomorphism of `Xbar`) and every `τ(z, ·)` is onto `ℝ`. -/
theorem topologicallyEquivalent_symm_of_injective [CompactSpace Xbar] [T2Space Xbar]
    {emb : X → Xbar} {V : Set Xbar} {φ ψ : X → ℝ → X} (E : VertexPreservingEquiv emb V φ ψ)
    (hd : DenseRange emb) (hinj : Injective E.hbar) (hτ : ∀ z, Surjective (E.τ z)) :
    TopologicallyEquivalent emb V ψ φ :=
  ⟨equivSymmOfInjective E hd hinj hτ⟩

end SymmetricCase

section Asymmetry

/-- `ε(v) = σ(-v) = 1/(1 + e^v)`: positive, tends to `0` as `v → +∞`. -/
noncomputable def epsA (v : ℝ) : ℝ := Real.sigmoid (-v)

/-- The clamp of `w` to `[0, 1]`. -/
noncomputable def clampA (w : ℝ) : ℝ := max 0 (min w 1)

/-- `α_v(w) = w - (1 - ε(v)) clamp(w)`: for each `v` an increasing piecewise linear
bijection of `ℝ`, with slope `ε(v)` on `[0, 1]`; as `v → +∞` it collapses `[0, 1]` to `0`. -/
noncomputable def alphaA (v w : ℝ) : ℝ := w - (1 - epsA v) * clampA w

/-- The inverse of `α_v`. -/
noncomputable def alphaInvA (v u : ℝ) : ℝ := u + (1 - epsA v) * clampA (u / epsA v)

theorem epsA_pos (v : ℝ) : 0 < epsA v := Real.sigmoid_pos _

theorem epsA_lt_one (v : ℝ) : epsA v < 1 := Real.sigmoid_lt_one _

theorem continuous_sigmoid' : Continuous Real.sigmoid :=
  continuous_iff_continuousAt.2 fun x => (Real.hasDerivAt_sigmoid x).continuousAt

theorem continuous_epsA : Continuous epsA := continuous_sigmoid'.comp continuous_neg

theorem continuous_clampA : Continuous clampA :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clampA_of_nonpos {w : ℝ} (h : w ≤ 0) : clampA w = 0 := by
  unfold clampA
  rw [min_eq_left (h.trans zero_le_one), max_eq_left h]

theorem clampA_of_mem {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : clampA w = w := by
  unfold clampA
  rw [min_eq_left h1, max_eq_right h0]

theorem clampA_of_one_le {w : ℝ} (h : 1 ≤ w) : clampA w = 1 := by
  unfold clampA
  rw [min_eq_right h, max_eq_right zero_le_one]

theorem alphaInvA_alphaA (v w : ℝ) : alphaInvA v (alphaA v w) = w := by
  have he := epsA_pos v
  unfold alphaInvA alphaA
  rcases le_total w 0 with hw | hw
  · rw [clampA_of_nonpos hw, mul_zero, sub_zero,
      clampA_of_nonpos (div_nonpos_of_nonpos_of_nonneg hw he.le), mul_zero, add_zero]
  rcases le_total w 1 with hw1 | hw1
  · rw [clampA_of_mem hw hw1]
    have : (w - (1 - epsA v) * w) / epsA v = w := by field_simp; ring
    rw [this, clampA_of_mem hw hw1]
    ring
  · rw [clampA_of_one_le hw1]
    have : 1 ≤ (w - (1 - epsA v) * 1) / epsA v := by
      rw [le_div_iff₀ he]; linarith
    rw [clampA_of_one_le this]
    ring

theorem alphaA_alphaInvA (v u : ℝ) : alphaA v (alphaInvA v u) = u := by
  have he := epsA_pos v
  have he1 := epsA_lt_one v
  unfold alphaInvA alphaA
  rcases le_total u 0 with hu | hu
  · rw [clampA_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu he.le), mul_zero, add_zero,
      clampA_of_nonpos hu, mul_zero, sub_zero]
  rcases le_total u (epsA v) with hu1 | hu1
  · have h0 : 0 ≤ u / epsA v := div_nonneg hu he.le
    have h1 : u / epsA v ≤ 1 := (div_le_one he).2 hu1
    rw [clampA_of_mem h0 h1]
    have : u + (1 - epsA v) * (u / epsA v) = u / epsA v := by field_simp; ring
    rw [this, clampA_of_mem h0 h1]
    field_simp
    ring
  · have h1 : 1 ≤ u / epsA v := (one_le_div he).2 hu1
    rw [clampA_of_one_le h1, mul_one]
    have : 1 ≤ u + (1 - epsA v) := by linarith
    rw [clampA_of_one_le this]
    ring

theorem continuous_alphaA : Continuous fun z : ℝ × ℝ => alphaA z.1 z.2 :=
  continuous_snd.sub ((continuous_const.sub (continuous_epsA.comp continuous_fst)).mul
    (continuous_clampA.comp continuous_snd))

theorem continuous_alphaInvA : Continuous fun z : ℝ × ℝ => alphaInvA z.1 z.2 :=
  continuous_snd.add ((continuous_const.sub (continuous_epsA.comp continuous_fst)).mul
    (continuous_clampA.comp (continuous_snd.div (continuous_epsA.comp continuous_fst)
      fun z => (epsA_pos z.1).ne')))

/-- The homeomorphism `h(v, w) = (v, α_v(w))` of `ℝ²`. -/
noncomputable def hA : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun z := (z.1, alphaA z.1 z.2)
  invFun z := (z.1, alphaInvA z.1 z.2)
  left_inv z := by simp [alphaInvA_alphaA]
  right_inv z := by simp [alphaA_alphaInvA]
  continuous_toFun := continuous_fst.prodMk continuous_alphaA
  continuous_invFun := continuous_fst.prodMk continuous_alphaInvA

theorem hA_apply (z : ℝ × ℝ) : hA z = (z.1, alphaA z.1 z.2) := rfl

theorem hA_symm_apply (z : ℝ × ℝ) : hA.symm z = (z.1, alphaInvA z.1 z.2) := rfl

/-- `ε` on `[-∞, ∞]`: `ε̄(q) = 1/(1 + e^q)`, with `ε̄(+∞) = 0`. -/
noncomputable def epsBar (q : EReal) : ℝ := ((1 + EReal.exp q)⁻¹).toReal

/-- The clamp to `[0, 1]` on `[-∞, ∞]`. -/
noncomputable def clampBar (q : EReal) : ℝ := (max 0 (min q 1)).toReal

theorem epsBar_coe (v : ℝ) : epsBar v = epsA v := by
  unfold epsBar epsA
  rw [EReal.exp_coe, ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Real.exp_pos v).le, Real.sigmoid_def, neg_neg,
    ENNReal.toReal_one]

theorem epsBar_top : epsBar ⊤ = 0 := by
  simp [epsBar]

theorem continuous_epsBar : Continuous epsBar := by
  refine ENNReal.continuousOn_toReal.comp_continuous
    (continuous_inv.comp (continuous_const.add ENNReal.continuous_exp)) fun q => ?_
  simp

theorem clampBar_coe (w : ℝ) : clampBar w = clampA w := by
  unfold clampBar clampA
  have hm : Monotone ((↑) : ℝ → EReal) := EReal.coe_strictMono.monotone
  have : (max 0 (min (w : EReal) 1)) = ((max 0 (min w 1) : ℝ) : EReal) := by
    rw [hm.map_max, hm.map_min, EReal.coe_zero, EReal.coe_one]
  rw [this, EReal.toReal_coe]

theorem continuous_clampBar : Continuous clampBar := by
  refine EReal.continuousOn_toReal.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const)) fun q => ?_
  have h0 : (0 : EReal) ≤ max 0 (min q 1) := le_max_left _ _
  have h1 : max 0 (min q 1) ≤ (1 : EReal) := max_le zero_le_one (min_le_right _ _)
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · exact fun h => by rw [h] at h0; simp at h0
  · exact fun h => by
      rw [h] at h1
      exact (by simpa using EReal.coe_ne_top 1 : (1 : EReal) ≠ ⊤) (top_le_iff.1 h1)

/-- The continuous extension of `hA` to `[-∞, ∞]²`. -/
noncomputable def hAbar (p : EReal × EReal) : EReal × EReal :=
  (p.1, p.2 + ((-((1 - epsBar p.1) * clampBar p.2) : ℝ) : EReal))

theorem continuous_hAbar : Continuous hAbar := by
  have hr : Continuous fun p : EReal × EReal => (-((1 - epsBar p.1) * clampBar p.2) : ℝ) :=
    ((continuous_const.sub (continuous_epsBar.comp continuous_fst)).mul
      (continuous_clampBar.comp continuous_snd)).neg
  have hg : Continuous fun p : EReal × EReal =>
      (p.2, (((-((1 - epsBar p.1) * clampBar p.2) : ℝ)) : EReal)) :=
    continuous_snd.prodMk (continuous_coe_real_ereal.comp hr)
  have hadd : Continuous fun p : EReal × EReal =>
      p.2 + (((-((1 - epsBar p.1) * clampBar p.2) : ℝ)) : EReal) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    exact (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _))
      (Or.inr (EReal.coe_ne_top _))).comp hg.continuousAt
  exact continuous_fst.prodMk hadd

theorem hAbar_cemb (z : ℝ × ℝ) : hAbar (cemb z) = cemb (hA z) := by
  simp only [hAbar, cemb, hA_apply, epsBar_coe, clampBar_coe, alphaA, ← EReal.coe_add,
    sub_eq_add_neg]

theorem hAbar_corners (p : EReal × EReal) (hp : p ∈ corners) : hAbar p = p := by
  refine Prod.ext rfl ?_
  show p.2 + _ = p.2
  rcases hp.2 with h | h
  · rw [h, EReal.top_add_coe]
  · rw [h, EReal.bot_add]

/-- `h̄` is not injective: it identifies `(+∞, 0)` and `(+∞, 1)` (it collapses the segment
`{+∞} × [0, 1]` of the face `F₁` to a point). -/
theorem hAbar_top_zero_eq_top_one : hAbar (⊤, 0) = hAbar (⊤, 1) := by
  have h0 : clampBar 0 = 0 := by
    rw [← EReal.coe_zero, clampBar_coe, clampA_of_nonpos le_rfl]
  have h1 : clampBar 1 = 1 := by
    rw [← EReal.coe_one, clampBar_coe, clampA_of_one_le le_rfl]
  simp only [hAbar, epsBar_top, h0, h1, sub_zero, mul_zero, neg_zero, mul_one, EReal.coe_zero,
    add_zero]
  rw [← EReal.coe_one, ← EReal.coe_add]
  norm_num

/-- The translation flow `φ(z, t) = (v + t, w)`, the phase flow of the constant field `(1, 0)`. -/
def flowT (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (z.1 + t, z.2)

/-- The conjugate flow `ψ = h ∘ φ ∘ h⁻¹`. -/
noncomputable def flowS (y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := hA (flowT (hA.symm y) t)

theorem flowS_hA (z : ℝ × ℝ) (t : ℝ) : flowS (hA z) t = hA (flowT z t) := by
  simp only [flowS, Homeomorph.symm_apply_apply]

/-- `h` is a vertex-preserving equivalence from `φ` to `ψ` (with `τ(z, t) = t`). -/
noncomputable def asymEquiv : VertexPreservingEquiv cemb corners flowT flowS where
  h := hA
  τ := fun _ t => t
  orbit_eq := fun z => by
    have : flowS (hA z) = hA ∘ flowT z := funext fun t => flowS_hA z t
    rw [this, range_comp]
  τ_continuous := continuous_snd
  τ_strictMono := fun _ => strictMono_id
  τ_zero := fun _ => rfl
  conj := fun z t => (flowS_hA z t).symm
  hbar := hAbar
  hbar_continuous := continuous_hAbar
  hbar_emb := hAbar_cemb
  hbar_vertex := hAbar_corners

theorem limitSet_flowT (z : ℝ × ℝ) :
    limitSet cemb flowT atTop z = {((⊤ : EReal), (z.2 : EReal))} :=
  LimitTransport.limitSet_eq_singleton_cemb
    (EReal.tendsto_coe_nhds_top_iff.2 (tendsto_atTop_add_const_left _ _ tendsto_id))
    tendsto_const_nhds

theorem tendsto_epsA : Tendsto epsA atTop (𝓝 0) :=
  Real.tendsto_sigmoid_atBot.comp tendsto_neg_atTop_atBot

/-- The `ψ`-orbits through `h(0, w)`, `0 ≤ w ≤ 1`, all converge to `(+∞, 0)`. -/
theorem top_zero_mem_limitSet_flowS {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ((⊤ : EReal), ((0 : ℝ) : EReal)) ∈ limitSet cemb flowS atTop (hA (0, w)) := by
  have he : ∀ t, flowS (hA (0, w)) t = (0 + t, epsA (0 + t) * w) := by
    intro t
    rw [flowS_hA]
    simp only [flowT, hA_apply, alphaA, clampA_of_mem hw0 hw1]
    ring_nf
  refine LimitTransport.mem_limitSet_cemb ?_ ?_
  · simp only [he]
    exact EReal.tendsto_coe_nhds_top_iff.2 (tendsto_atTop_add_const_left _ _ tendsto_id)
  · simp only [he]
    refine EReal.tendsto_coe.2 ?_
    have : Tendsto (fun t : ℝ => epsA (0 + t)) atTop (𝓝 0) := by
      simpa only [zero_add] using tendsto_epsA
    simpa using this.mul_const w

/-- There is no vertex-preserving equivalence from `ψ` back to `φ`. Two distinct `ψ`-orbits,
through `h(0, 0)` and `h(0, 1)`, have the common forward limit point `(+∞, 0)`; by Lemma A.1 (ii)
its image would be a forward limit point of two `φ`-orbits `g(h(0,0))`, `g(h(0,1))`, and the
forward limit set of the translation orbit through `z` is `{(+∞, w)}` with `w` its height, so the
two images lie on one `φ`-orbit, contradicting the orbit condition and injectivity. -/
theorem not_topEquiv_flowS_flowT : ¬ TopologicallyEquivalent cemb corners flowS flowT := by
  rintro ⟨E⟩
  have hφc : ∀ z, Continuous (flowT z) := fun z =>
    (continuous_const.add continuous_id).prodMk continuous_const
  have hb : ((⊤ : EReal), ((0 : ℝ) : EReal)) ∉ range cemb :=
    LimitTransport.not_mem_range_cemb_iff.2 (Or.inl rfl)
  have h0 := lemma_A_1_ii E LimitTransport.isEmbedding_cemb LimitTransport.denseRange_cemb hφc
    (top_zero_mem_limitSet_flowS le_rfl zero_le_one) hb
  have h1 := lemma_A_1_ii E LimitTransport.isEmbedding_cemb LimitTransport.denseRange_cemb hφc
    (top_zero_mem_limitSet_flowS zero_le_one le_rfl) hb
  rw [limitSet_flowT, mem_singleton_iff] at h0 h1
  have h2 : (E.h (hA (0, 0))).2 = (E.h (hA (0, 1))).2 := by
    have := h0.symm.trans h1
    simp only [Prod.mk.injEq, EReal.coe_eq_coe_iff, true_and] at this
    exact this
  have hmem : E.h (hA (0, 1)) ∈ range (flowT (E.h (hA (0, 0)))) := by
    refine ⟨(E.h (hA (0, 1))).1 - (E.h (hA (0, 0))).1, ?_⟩
    simp only [flowT, h2, add_sub_cancel]
  rw [← E.orbit_eq] at hmem
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hmem
  have h3 := E.h.injective ht
  rw [flowS_hA] at h3
  have h4 := congrArg Prod.snd (hA.injective h3)
  simp [flowT] at h4

theorem isPhaseFlow_flowT : IsPhaseFlow (fun _ => ((1 : ℝ), (0 : ℝ))) flowT := by
  intro z
  refine ⟨by simp [flowT], fun t => ?_⟩
  exact ((hasDerivAt_id' t).const_add z.1).prodMk (hasDerivAt_const t z.2)

/-- `ε'(v) = -ε(v)(1 - ε(v))`. -/
noncomputable def epsDerivA (v : ℝ) : ℝ := -(epsA v * (1 - epsA v))

theorem hasDerivAt_epsA (v : ℝ) : HasDerivAt epsA (epsDerivA v) v := by
  have h : HasDerivAt (fun x => Real.sigmoid (-x)) _ v :=
    (Real.hasDerivAt_sigmoid (-v)).comp v (hasDerivAt_neg v)
  have e : epsDerivA v = (-v).sigmoid * (1 - (-v).sigmoid) * -1 := by
    unfold epsDerivA epsA; ring
  rw [e]
  exact h

/-- The field of `ψ`: `(v, w) ↦ (1, ε'(v) clamp(α_v⁻¹(w)))`. -/
noncomputable def fieldS (y : ℝ × ℝ) : ℝ × ℝ := (1, epsDerivA y.1 * clampA (alphaInvA y.1 y.2))

theorem continuous_fieldS : Continuous fieldS := by
  have hd : Continuous epsDerivA := by
    unfold epsDerivA
    exact (continuous_epsA.mul (continuous_const.sub continuous_epsA)).neg
  exact continuous_const.prodMk ((hd.comp continuous_fst).mul
    (continuous_clampA.comp continuous_alphaInvA))

theorem isPhaseFlow_flowS : IsPhaseFlow fieldS flowS := by
  intro y
  have he : ∀ t, flowS y t = (y.1 + t, alphaA (y.1 + t) (alphaInvA y.1 y.2)) := fun t => rfl
  refine ⟨by rw [he, add_zero, alphaA_alphaInvA], fun t => ?_⟩
  rw [he]
  set w₀ := alphaInvA y.1 y.2
  have hv : HasDerivAt (fun r => y.1 + r) 1 t := (hasDerivAt_id' t).const_add y.1
  have heps : HasDerivAt (fun r => epsA (y.1 + r)) (epsDerivA (y.1 + t)) t :=
    (hasDerivAt_epsA (y.1 + t)).comp_const_add y.1 t
  have hα : HasDerivAt (fun r => alphaA (y.1 + r) w₀) (epsDerivA (y.1 + t) * clampA w₀) t := by
    have := ((heps.const_sub 1).mul_const (clampA w₀)).const_sub w₀
    unfold alphaA
    convert this using 1
    ring
  have hf : fieldS (y.1 + t, alphaA (y.1 + t) w₀) = (1, epsDerivA (y.1 + t) * clampA w₀) := by
    simp only [fieldS, alphaInvA_alphaA]
  rw [hf]
  exact hv.prodMk hα

/-- **Definition 3.1 is not symmetric in general.** Definition 3.1: "The definition is
directional: it relates the log-linear flow to the linear flow. Because `h̄` is required only to
be continuous, not injective, the relation it defines is not symmetric in general." An instance,
even in the log-odds model `ℝ² ⊆ [-∞, ∞]²` with the four corners as vertices and
for phase flows of continuous planar vector fields: the translation flow `φ` (field `(1, 0)`) is
equivalent to its conjugate `ψ = h ∘ φ ∘ h⁻¹` by `h(v, w) = (v, α_v(w))` (with `τ(z, t) = t`,
`h̄(+∞, 0) = h̄(+∞, 1)`), but `ψ` is not equivalent to `φ` by any map
(`not_topEquiv_flowS_flowT`). -/
theorem definition_3_1_not_symmetric :
    ∃ (F₁ F₂ : ℝ × ℝ → ℝ × ℝ) (φ ψ : ℝ × ℝ → ℝ → ℝ × ℝ), Continuous F₁ ∧ Continuous F₂ ∧
      IsPhaseFlow F₁ φ ∧ IsPhaseFlow F₂ ψ ∧ TopologicallyEquivalent cemb corners φ ψ ∧
      ¬ TopologicallyEquivalent cemb corners ψ φ :=
  ⟨_, _, flowT, flowS, continuous_const, continuous_fieldS, isPhaseFlow_flowT, isPhaseFlow_flowS,
    ⟨asymEquiv⟩, not_topEquiv_flowS_flowT⟩

end Asymmetry

end Symmetry

end DominanceInversion

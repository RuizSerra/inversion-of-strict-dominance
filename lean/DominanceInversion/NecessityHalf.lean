import DominanceInversion.Corridors
import DominanceInversion.Inversion
import DominanceInversion.Reduction

/-!
# The half-degenerate branch of the necessity proof (Appendix A, Part I)

Appendix A, Part I, of the paper, in the normal form `Δ₀ᴬ = 0 < Δ₁ᴬ` (to which `Symmetry.lean`
reduces every game in which some agent has exactly one vanishing differential):

"On the half-degenerate branch (`Δ₀ᴬ = 0 < Δ₁ᴬ` under the chosen orientation; the mirrored
variants follow by relabelling), `v̇_Log = Δ₁ᴬ |ln y₂|` degenerates as `y₁ → 0`, and a stall at
the boundary point `(x̄₁, 0)` requires `w → −∞` there, hence a non-positive limiting opponent
drift `c(v̄) = −Δ₀ᴮ ln x̄₁ − Δ₁ᴮ ln x̄₂ ≤ 0`. We distinguish the opponent's parameters." The four
cases follow (`Δ₁ᴮ > 0`; `Δ₁ᴮ < 0`; `Δ₁ᴮ = 0 = Δ₀ᴮ`; `Δ₁ᴮ = 0 ≠ Δ₀ᴮ`, the last in two sub-cases).

In log-odds coordinates (`x₁ = σ(v)`, `y₁ = σ(w)`): `v̇_Log = vLog Δ₀ᴬ Δ₁ᴬ w`, here
`Δ₁ᴬ splus(w)`; `ẇ_Log = vLog Δ₀ᴮ Δ₁ᴮ v = Δ₀ᴮ splus(-v) + Δ₁ᴮ splus(v)`, which is the drift
`c(v)`; `v̇_Lin = vLin Δ₀ᴬ Δ₁ᴬ w`, here `-Δ₁ᴬ y₂`; `ẇ_Lin = vLin Δ₀ᴮ Δ₁ᴮ v`. The vertices of the
paper are `(1, 1) = (⊤, ⊤)`, `(1, 0) = (⊤, ⊥)`, `(0, 1) = (⊥, ⊤)`, `(0, 0) = (⊥, ⊥)`.

Contents.

* The stall condition: `NecessityHalf.stall_drift_nonpos` ("a stall at `(x̄₁, 0)` requires
  [...] `c(v̄) ≤ 0`").
* Case `Δ₁ᴮ > 0`: `NecessityHalf.log_tendsto_top_top_of_B1_pos` (orbits started at large `v`
  converge to the vertex `(1, 1)`), `NecessityHalf.top_top_mem_log_limitSet_of_B1_pos`,
  `no_equiv_half_B1_pos` (vertex limit).
* Case `Δ₁ᴮ < 0`: `NecessityHalf.log_converges_of_B1_neg`, `NecessityHalf.stalls_of_B1_neg`
  ("Every orbit stalls"), `NecessityHalf.top_bot_mem_closure_of_B1_neg`, `no_equiv_half_B1_neg`
  (sweep with the corridor `F₀ ∪ G₁` at the vertex `(1, 0)`).
* Case `Δ₁ᴮ = 0 = Δ₀ᴮ`: `NecessityHalf.log_snd_const_of_B_zero`,
  `NecessityHalf.lin_snd_const_of_B_zero`, `NecessityHalf.log_limitSet_of_B_zero`,
  `NecessityHalf.iUnion_log_limitSet_of_B_zero` (the forward limit points sweep the face `F₁`,
  its two vertices excepted), `NecessityHalf.lin_limitSet_subset_faceF0_of_B_zero`,
  `no_equiv_half_B_zero` (sweep with `F₀`).
* Case `Δ₁ᴮ = 0 < Δ₀ᴮ`: `NecessityHalf.log_of_B0_pos` (`v → ∞`, `w` converges to
  `w_∞ ≥ w(0)`), `NecessityHalf.lin_limitSet_subset_faceF0_of_B0_pos`,
  `NecessityHalf.top_top_mem_closure_of_B0_pos`, `no_equiv_half_B1_zero_B0_pos` (sweep with `F₀`
  at the vertex `(1, 1)`).
* Case `Δ₁ᴮ = 0 > Δ₀ᴮ`: `NecessityHalf.log_bwd_of_B0_neg` (every orbit converges backwards to
  `(0, 1)`), `no_equiv_half_B1_zero_B0_neg` (vertex limit in backward time).
* The branch: `no_equiv_half`.
* The paragraph after Corollary 2.2: `weak_dominance_stalls` and the explicit game
  `NecessityHalf.weakGame` (`weak_dominance_stalls_example`); the fitness gap along a stall:
  `NecessityHalf.gap_tendsto_zero_iff`; the mechanism for `n × m` games:
  `NecessityHalf.logFit_gap_tendsto_zero_iff`, `NecessityHalf.logFit_gap_tendsto_atBot`; with two
  strict columns elimination persists: `NecessityHalf.logFit_gap_le_of_two_strict`,
  `weak_dominance_two_strict_eliminated`. Also `weak_dominance_stalls_simplex` (on the simplex,
  with `NecessityHalf.exists_logSolution_univ`) and `NecessityHalf.rowDominates_of_half`.
* The reverse direction of Definition 3.1 on this branch (not printed; Definition 3.1 is not
  symmetric in general, `Symmetry.definition_3_1_not_symmetric`): the five cases
  `no_equiv_half_rev_B1_pos`, `no_equiv_half_rev_B1_neg`, `no_equiv_half_rev_B_zero`,
  `no_equiv_half_rev_B1_zero_B0_pos`, `no_equiv_half_rev_B1_zero_B0_neg`, with the limit-set
  facts `NecessityHalf.lin_tendsto_bot_bot_of_B1_pos`, `NecessityHalf.lin_stalls_of_B1_neg`,
  `NecessityHalf.lin_bwd_of_B0_neg`, and the branch `no_equiv_half_rev`.

Four of the five cases (all but `Δ₁ᴮ < 0`) hold with the same proofs for `0 ≤ Δ₀ᴬ`, which also
covers the main branch; their statements say so. All statements are about every phase flow of
the two fields; for every game these flows exist and are unique
(`Game.existsUnique_phaseFlow_log`, `Game.existsUnique_phaseFlow_lin` in `Flow.lean`).
-/

open Set Filter Topology

namespace DominanceInversion

namespace NecessityHalf

/-! ## Elementary bounds -/

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith

/-- For `v ≥ 0`, `|Δ₀ splus(-v)| ≤ |Δ₀|`. -/
lemma abs_mul_splus_neg_le (b₀ : ℝ) {v : ℝ} (hv : 0 ≤ v) : |b₀ * splus (-v)| ≤ |b₀| := by
  rw [abs_mul, abs_of_pos (splus_pos _)]
  have h1 := splus_le_log_two (neg_nonpos.2 hv)
  have h2 := log_two_le_one
  calc |b₀| * splus (-v) ≤ |b₀| * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |b₀| := mul_one _

/-- The drift `c(v) = vLog Δ₀ Δ₁ v` is at least `Δ₁ v - |Δ₀|` for `v ≥ 0` and `Δ₁ ≥ 0`. -/
lemma vLog_ge_of_nonneg_right {b₀ b₁ v : ℝ} (hb : 0 ≤ b₁) (hv : 0 ≤ v) :
    b₁ * v - |b₀| ≤ vLog b₀ b₁ v := by
  rw [vLog_eq_splus]
  have h1 := abs_mul_splus_neg_le b₀ hv
  have h2 := mul_le_mul_of_nonneg_left (lt_splus v).le hb
  have h3 := neg_abs_le (b₀ * splus (-v))
  linarith

/-- The drift `c(v) = vLog Δ₀ Δ₁ v` is at most `Δ₁ v + |Δ₀|` for `v ≥ 0` and `Δ₁ ≤ 0`. -/
lemma vLog_le_of_nonpos_right {b₀ b₁ v : ℝ} (hb : b₁ ≤ 0) (hv : 0 ≤ v) :
    vLog b₀ b₁ v ≤ b₁ * v + |b₀| := by
  rw [vLog_eq_splus]
  have h1 := abs_mul_splus_neg_le b₀ hv
  have h2 := mul_le_mul_of_nonpos_left (lt_splus v).le hb
  have h3 := le_abs_self (b₀ * splus (-v))
  linarith

/-- `vLog Δ₀ 0 v = Δ₀ splus(-v)`. -/
lemma vLog_zero_right (b₀ v : ℝ) : vLog b₀ 0 v = b₀ * splus (-v) := by
  rw [vLog_eq_splus, zero_mul, add_zero]

/-- `vLin Δ₀ 0 v = -Δ₀ σ(v)`. -/
lemma vLin_zero_right (b₀ v : ℝ) : vLin b₀ 0 v = -(b₀ * Real.sigmoid v) := by
  unfold vLin
  ring

/-- Along a phase flow, `v(t) ≥ v(0) = z.1` for `t ≥ 0` when `v` increases. -/
lemma fst_ge_of_strictMono {φ : ℝ × ℝ → ℝ → ℝ × ℝ} {z : ℝ × ℝ} (hz : φ z 0 = z)
    (hm : StrictMono (fun t => (φ z t).1)) {t : ℝ} (ht : 0 ≤ t) : z.1 ≤ (φ z t).1 := by
  have h : (φ z 0).1 ≤ (φ z t).1 := hm.monotone ht
  rwa [hz] at h

/-! ## Convergence to points of `[-∞, ∞]²` and accumulation -/

/-- A sequence of extended reals with `x n ≥ n` tends to `+∞`. -/
lemma tendsto_top_of_ge {x : ℕ → EReal} (h : ∀ n : ℕ, ((n : ℝ) : EReal) ≤ x n) :
    Tendsto x atTop (𝓝 ⊤) :=
  tendsto_nhds_top_mono (EReal.tendsto_coe_nhds_top_iff.2 tendsto_natCast_atTop_atTop)
    (Eventually.of_forall h)

/-- A sequence of extended reals with `x n ≤ -n` tends to `-∞`. -/
lemma tendsto_bot_of_le {x : ℕ → EReal} (h : ∀ n : ℕ, x n ≤ ((-(n : ℝ) : ℝ) : EReal)) :
    Tendsto x atTop (𝓝 ⊥) :=
  tendsto_nhds_bot_mono (EReal.tendsto_coe_nhds_bot_iff.2
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)) (Eventually.of_forall h)

/-- The accumulation hypothesis of the sweep from boundary limit points `qs n ∈ T(zs n)` whose
two coordinates converge in `[-∞, ∞]`. -/
lemma mem_closure_of_coords {φ : ℝ × ℝ → ℝ → ℝ × ℝ} {l : Filter ℝ} {a b : EReal}
    (qs : ℕ → EReal × EReal) (zs : ℕ → ℝ × ℝ) (hmem : ∀ n, qs n ∈ limitSet cemb φ l (zs n))
    (hb : ∀ n, qs n ∉ range cemb) (h1 : Tendsto (fun n => (qs n).1) atTop (𝓝 a))
    (h2 : Tendsto (fun n => (qs n).2) atTop (𝓝 b)) :
    (a, b) ∈ closure {q | q ∉ range cemb ∧ ∃ z, q ∈ limitSet cemb φ l z} :=
  LimitTransport.mem_closure_of_seq_limitSet qs zs hmem hb (h1.prodMk_nhds h2)

end NecessityHalf

open NecessityHalf

/-! ## The stall condition -/

/-- **The stall condition** (Appendix A, Part I): "a stall at the boundary point
`(x̄₁, 0)` requires `w → −∞` there, hence a non-positive limiting opponent drift
`c(v̄) = −Δ₀ᴮ ln x̄₁ − Δ₁ᴮ ln x̄₂ ≤ 0`". If `v(t) → v̄ ∈ ℝ` along a log-linear orbit, then
`c(v̄) = vLog Δ₀ᴮ Δ₁ᴮ v̄ ≤ 0`. Stated for `Δ₀ᴬ ≥ 0 < Δ₁ᴬ` (on the main branch no orbit stalls). -/
theorem NecessityHalf.stall_drift_nonpos (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) {L : ℝ}
    (hL : Tendsto (fun t => (φ z t).1) atTop (𝓝 L)) : vLog G.B.Δ₀ G.B.Δ₁ L ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have hc : Tendsto (fun t => vLog G.B.Δ₀ G.B.Δ₁ (φ z t).1) atTop
      (𝓝 (vLog G.B.Δ₀ G.B.Δ₁ L)) := ((continuous_vLog _ _).tendsto L).comp hL
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hc.eventually (lt_mem_nhds (half_lt_self hpos)))
  have htop := Asymp.tendsto_atTop_of_deriv_ge (half_pos hpos)
    (fun t _ => hφ.hasDerivAt_snd z t) (fun t ht => (hT t ht).le)
  exact (corridor_log_stall G h0 h1 hφ z hL).not_tendsto disjoint_atBot_atTop htop

/-! ## Case `Δ₁ᴮ > 0`: vertex limit -/

/-- **Case `Δ₁ᴮ > 0`** (Appendix A, Part I): "Here `c(v) → +∞` as `v → +∞`, so orbits
started at sufficiently large `v` cannot stall; along them `v → ∞`, then
`ẇ → −Δ₁ᴮ ln x₂ → +∞`, so `w → +∞` and the orbit converges to the vertex `(1, 1)`".
Explicitly: from every `z` with `v(z) ≥ (1 + |Δ₀ᴮ|)/Δ₁ᴮ`, `v → +∞` and `w → +∞`. (Proof: there
`ẇ = c(v) ≥ 1` from time `0` on, so `w → +∞` at least linearly, `w ≥ w(0)` and
`v̇ ≥ Δ₁ᴬ splus(w(0)) > 0`. The stall condition is not needed.) For `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem NecessityHalf.log_tendsto_top_top_of_B1_pos (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB : 0 < G.B.Δ₁) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ)
    (hz : (1 + |G.B.Δ₀|) / G.B.Δ₁ ≤ z.1) :
    Tendsto (fun t => (φ z t).1) atTop atTop ∧ Tendsto (fun t => (φ z t).2) atTop atTop := by
  have hmono := Corridors.log_fst_strictMono h0 h1 hφ z
  have hV : 0 ≤ (1 + |G.B.Δ₀|) / G.B.Δ₁ := div_nonneg (by positivity) hB.le
  have hv : ∀ t, 0 ≤ t → (1 + |G.B.Δ₀|) / G.B.Δ₁ ≤ (φ z t).1 := fun t ht =>
    hz.trans (fst_ge_of_strictMono (hφ z).1 hmono ht)
  have hw' : ∀ t, 0 ≤ t → 1 ≤ vLog G.B.Δ₀ G.B.Δ₁ (φ z t).1 := fun t ht => by
    have h2 := vLog_ge_of_nonneg_right (b₀ := G.B.Δ₀) hB.le (hV.trans (hv t ht))
    have h3 : G.B.Δ₁ * ((1 + |G.B.Δ₀|) / G.B.Δ₁) ≤ G.B.Δ₁ * (φ z t).1 :=
      mul_le_mul_of_nonneg_left (hv t ht) hB.le
    rw [mul_div_cancel₀ _ hB.ne'] at h3
    linarith
  have hwtop := Asymp.tendsto_atTop_of_deriv_ge one_pos (fun t _ => hφ.hasDerivAt_snd z t) hw'
  have hwge : ∀ t, 0 ≤ t → z.2 ≤ (φ z t).2 := fun t ht => by
    have h2 := Asymp.add_mul_le_of_le_deriv (f := fun s => (φ z s).2)
      (fun t _ => hφ.hasDerivAt_snd z t) hw' t ht
    simp only [(hφ z).1] at h2
    linarith
  have hvtop := Asymp.tendsto_atTop_of_deriv_ge (mul_pos h1 (splus_pos z.2))
    (fun t _ => hφ.hasDerivAt_fst z t) (fun t ht =>
      (mul_le_mul_of_nonneg_left (splus_strictMono.monotone (hwge t ht)) h1.le).trans
        (Corridors.mul_splus_le_vLog h0 _))
  exact ⟨hvtop, hwtop⟩

/-- The vertex `(1, 1)` is a forward limit point of some log-linear orbit when `Δ₁ᴮ > 0`. -/
theorem NecessityHalf.top_top_mem_log_limitSet_of_B1_pos (G : Game) (h0 : 0 ≤ G.A.Δ₀)
    (h1 : 0 < G.A.Δ₁) (hB : 0 < G.B.Δ₁) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) :
    ((⊤ : EReal), (⊤ : EReal)) ∈ limitSet cemb φ atTop ((1 + |G.B.Δ₀|) / G.B.Δ₁, 0) := by
  obtain ⟨hv, hw⟩ :=
    log_tendsto_top_top_of_B1_pos G h0 h1 hB hφ ((1 + |G.B.Δ₀|) / G.B.Δ₁, 0) le_rfl
  exact LimitTransport.mem_limitSet_cemb (EReal.tendsto_coe_nhds_top_iff.2 hv)
    (EReal.tendsto_coe_nhds_top_iff.2 hw)

/-! DEVIATION (weaker hypotheses, hence stronger statements): the case theorems
`no_equiv_half_B1_pos`, `no_equiv_half_B_zero`, `no_equiv_half_B1_zero_B0_pos`,
`no_equiv_half_B1_zero_B0_neg`, their limit-set lemmas, and `NecessityHalf.stall_drift_nonpos`
assume only `0 ≤ Δ₀ᴬ` and `0 < Δ₁ᴬ` instead of the half-degenerate normal form `Δ₀ᴬ = 0 < Δ₁ᴬ`;
the same proofs then also cover these cases of the main branch. Only the case `Δ₁ᴮ < 0`
(`no_equiv_half_B1_neg`) uses `Δ₀ᴬ = 0`, as the paper's integrability argument does. The
interface theorem `no_equiv_half` has exactly the hypotheses `Δ₀ᴬ = 0 < Δ₁ᴬ`. -/

/-- **Appendix A, Part I, half-degenerate branch, case `Δ₁ᴮ > 0`**: "the orbit converges
to the vertex `(1, 1)`: vertex limit". The vertex `(1, 1)` lies on `F₁`, and "no forward linear
limit point lies on `F₁`" (`corridor_lin_fwd_not_mem_faceF1`). Proved for `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`
(a weaker hypothesis than `Δ₀ᴬ = 0`). -/
theorem no_equiv_half_B1_pos (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁) (hB : 0 < G.B.Δ₁)
    (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ) (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) : ¬ TopologicallyEquivalent cemb corners φLog φLin :=
  not_topEquiv_cemb_of_vertex_limit hLin.continuous_orbit LimitTransport.top_top_mem_corners
    (top_top_mem_log_limitSet_of_B1_pos G h0 h1 hB hLog)
    (fun z' hz' => corridor_lin_fwd_not_mem_faceF1 G h0 h1 hLin z' _ hz' rfl)

/-! ## Case `Δ₁ᴮ < 0`: every orbit stalls; sweep -/

/-- **Case `Δ₁ᴮ < 0`**, the integrability step (Appendix A, Part I): "were `v → ∞`,
eventually `ẇ ≤ −1`, so `w → −∞` at least linearly, `y₁ ∼ e^w` would decay exponentially, and
`v̇_Log = Δ₁ᴬ |ln(1 − y₁)| ∼ Δ₁ᴬ y₁` would be integrable, forcing `v` to converge". Here: once
`v(T) ≥ (1 + |Δ₀ᴮ|)/(-Δ₁ᴮ)`, `ẇ ≤ -1` from `T` on and `0 < v̇ ≤ Δ₁ᴬ e^{w(T) + T} e^{-t}`
(`splus(w) ≤ e^w`), so `v` converges. -/
theorem NecessityHalf.log_converges_of_B1_neg (G : Game) (h0 : G.A.Δ₀ = 0) (h1 : 0 < G.A.Δ₁)
    (hB : G.B.Δ₁ < 0) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ)
    {T : ℝ} (hT : (1 + |G.B.Δ₀|) / (-G.B.Δ₁) ≤ (φ z T).1) :
    ∃ L, Tendsto (fun t => (φ z t).1) atTop (𝓝 L) := by
  have hmono := Corridors.log_fst_strictMono h0.ge h1 hφ z
  have hnB : 0 < -G.B.Δ₁ := neg_pos.2 hB
  have hV : 0 ≤ (1 + |G.B.Δ₀|) / (-G.B.Δ₁) := div_nonneg (by positivity) hnB.le
  have hv : ∀ t, T ≤ t → (1 + |G.B.Δ₀|) / (-G.B.Δ₁) ≤ (φ z t).1 := fun t ht =>
    hT.trans (hmono.monotone ht)
  have hw' : ∀ t, T ≤ t → vLog G.B.Δ₀ G.B.Δ₁ (φ z t).1 ≤ -1 := fun t ht => by
    have h2 := vLog_le_of_nonpos_right (b₀ := G.B.Δ₀) hB.le (hV.trans (hv t ht))
    have h3 : (-G.B.Δ₁) * ((1 + |G.B.Δ₀|) / (-G.B.Δ₁)) ≤ (-G.B.Δ₁) * (φ z t).1 :=
      mul_le_mul_of_nonneg_left (hv t ht) hnB.le
    rw [mul_div_cancel₀ _ hnB.ne'] at h3
    linarith
  have hwle : ∀ t, T ≤ t → (φ z t).2 ≤ (φ z T).2 + (-1) * (t - T) :=
    Asymp.le_add_mul_of_deriv_le (f := fun s => (φ z s).2) (fun t _ => hφ.hasDerivAt_snd z t)
      hw'
  obtain ⟨L, hL, -⟩ := Asymp.tendsto_of_abs_deriv_le_exp (a := T)
    (C := G.A.Δ₁ * Real.exp ((φ z T).2 + T)) one_pos (fun t _ => hφ.hasDerivAt_fst z t)
    (fun t ht => by
      rw [h0, vLog_eq_splus, zero_mul, zero_add, abs_of_pos (mul_pos h1 (splus_pos _))]
      calc G.A.Δ₁ * splus (φ z t).2 ≤ G.A.Δ₁ * Real.exp (φ z t).2 :=
            mul_le_mul_of_nonneg_left (splus_le_exp _) h1.le
        _ ≤ G.A.Δ₁ * Real.exp ((φ z T).2 + T + -1 * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hwle t ht])) h1.le
        _ = G.A.Δ₁ * Real.exp ((φ z T).2 + T) * Real.exp (-1 * t) := by
            rw [Real.exp_add, mul_assoc])
  exact ⟨L, hL⟩

/-- **Case `Δ₁ᴮ < 0`** (Appendix A, Part I): "Every orbit stalls". Along every
log-linear orbit `v(t)` converges to a finite `v̄ > v(z)` and `w(t) → −∞`. -/
theorem NecessityHalf.stalls_of_B1_neg (G : Game) (h0 : G.A.Δ₀ = 0) (h1 : 0 < G.A.Δ₁)
    (hB : G.B.Δ₁ < 0) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    ∃ L : ℝ, z.1 < L ∧ Tendsto (fun t => (φ z t).1) atTop (𝓝 L) ∧
      Tendsto (fun t => (φ z t).2) atTop atBot := by
  rcases corridor_log_dichotomy G h0.ge h1 hφ z with h | h
  · exfalso
    obtain ⟨T, hT⟩ := (tendsto_atTop.1 h ((1 + |G.B.Δ₀|) / (-G.B.Δ₁))).exists
    obtain ⟨L, hL⟩ := log_converges_of_B1_neg G h0 h1 hB hφ z hT
    exact not_tendsto_atTop_of_tendsto_nhds hL h
  · exact h

/-- **Case `Δ₁ᴮ < 0`** (Appendix A, Part I): "The stall values `v̄(z) > v(z)` are
therefore unbounded above across orbits, and the stall points `(σ(v̄), 0) ∈ G₀` accumulate at
the vertex `(1, 0)`". -/
theorem NecessityHalf.top_bot_mem_closure_of_B1_neg (G : Game) (h0 : G.A.Δ₀ = 0) (h1 : 0 < G.A.Δ₁)
    (hB : G.B.Δ₁ < 0) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) :
    ((⊤ : EReal), (⊥ : EReal)) ∈
      closure {q | q ∉ range cemb ∧ ∃ z, q ∈ limitSet cemb φ atTop z} := by
  have h := fun n : ℕ => stalls_of_B1_neg G h0 h1 hB hφ ((n : ℝ), 0)
  choose L hL hvL hw using h
  refine mem_closure_of_coords (fun n => ((L n : EReal), ⊥)) (fun n => ((n : ℝ), 0))
    (fun n => ?_) (fun n => LimitTransport.faceG0_subset_boundary rfl)
    (tendsto_top_of_ge fun n => EReal.coe_le_coe_iff.2 (hL n).le) tendsto_const_nhds
  exact LimitTransport.mem_limitSet_cemb (EReal.tendsto_coe.2 (hvL n))
    (EReal.tendsto_coe_nhds_bot_iff.2 (hw n))

/-- **Appendix A, Part I, half-degenerate branch, case `Δ₁ᴮ < 0`**: "the stall points
`(σ(v̄), 0) ∈ G₀` accumulate at the vertex `(1, 0)`, which the closed corridor `F₀ ∪ G₁`
excludes: sweep". -/
theorem no_equiv_half_B1_neg (G : Game) (h0 : G.A.Δ₀ = 0) (h1 : 0 < G.A.Δ₁) (hB : G.B.Δ₁ < 0)
    (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ) (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) : ¬ TopologicallyEquivalent cemb corners φLog φLin :=
  not_topEquiv_cemb_of_sweep hLin.continuous_orbit isClosed_corridor_lin
    (corridor_lin G h0.ge h1 hLin) LimitTransport.top_bot_mem_corners
    top_bot_not_mem_corridor_lin (top_bot_mem_closure_of_B1_neg G h0 h1 hB hLog)

/-! ## Case `Δ₁ᴮ = 0 = Δ₀ᴮ`: sweep with `F₀` -/

/-- **Case `Δ₁ᴮ = 0 = Δ₀ᴮ`** (Appendix A, Part I): "Agent B's velocity vanishes
identically": `w` is constant along every log-linear orbit. -/
theorem NecessityHalf.log_snd_const_of_B_zero (G : Game) (hB0 : G.B.Δ₀ = 0) (hB1 : G.B.Δ₁ = 0)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) (t : ℝ) :
    (φ z t).2 = z.2 := by
  have hd : ∀ t, HasDerivAt (fun s => (φ z s).2) 0 t := fun t => by
    have h := hφ.hasDerivAt_snd z t
    rwa [hB0, hB1, vLog_eq_splus, zero_mul, zero_mul, add_zero] at h
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    t 0
  simpa [(hφ z).1] using h

/-- The same for the linear flow: `w` is constant along every linear orbit. -/
theorem NecessityHalf.lin_snd_const_of_B_zero (G : Game) (hB0 : G.B.Δ₀ = 0) (hB1 : G.B.Δ₁ = 0)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) (t : ℝ) :
    (φ z t).2 = z.2 := by
  have hd : ∀ t, HasDerivAt (fun s => (φ z s).2) 0 t := fun t => by
    have h := hφ.hasDerivAt_snd z t
    have e : vLin G.B.Δ₀ G.B.Δ₁ (φ z t).1 = 0 := by
      rw [hB0, hB1]
      unfold vLin
      ring
    rwa [e] at h
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    t 0
  simpa [(hφ z).1] using h

/-- **Case `Δ₁ᴮ = 0 = Δ₀ᴮ`** (Appendix A, Part I): "`v̇_Log` is constant in time along
each orbit, so no orbit stalls and the forward limit points `(1, y₀)`": the forward limit set of
the orbit through `z` is the single point `(+∞, w(z))`. For `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem NecessityHalf.log_limitSet_of_B_zero (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB0 : G.B.Δ₀ = 0) (hB1 : G.B.Δ₁ = 0) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    limitSet cemb φ atTop z = {((⊤ : EReal), (z.2 : EReal))} := by
  have hw := log_snd_const_of_B_zero G hB0 hB1 hφ z
  have hv : Tendsto (fun t => (φ z t).1) atTop atTop :=
    Asymp.tendsto_atTop_of_deriv_ge (t₁ := 0) (Corridors.vLog_pos h0 h1 z.2)
      (fun t _ => hφ.hasDerivAt_fst z t) (fun t _ => by rw [hw t])
  refine LimitTransport.limitSet_eq_singleton_cemb (EReal.tendsto_coe_nhds_top_iff.2 hv) ?_
  simp only [hw]
  exact tendsto_const_nhds

/-- **Case `Δ₁ᴮ = 0 = Δ₀ᴮ`** (Appendix A, Part I): "the forward limit points `(1, y₀)`
sweep the face `F₁` without its two vertices". The union over all orbits of the forward limit
sets is the face `F₁` with its two vertices `(1, 0)` and `(1, 1)` removed (`y₀ ∈ (0, 1)`); the
vertices are accumulation points, which is what the sweep uses. -/
theorem NecessityHalf.iUnion_log_limitSet_of_B_zero (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB0 : G.B.Δ₀ = 0) (hB1 : G.B.Δ₁ = 0) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLog φ) :
    ⋃ z, limitSet cemb φ atTop z = {p | p.1 = ⊤ ∧ p.2 ≠ ⊤ ∧ p.2 ≠ ⊥} := by
  ext p
  simp only [mem_iUnion, log_limitSet_of_B_zero G h0 h1 hB0 hB1 hφ, mem_singleton_iff,
    mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨rfl, EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · rintro ⟨h1', h2, h3⟩
    refine ⟨(0, p.2.toReal), ?_⟩
    ext
    · exact h1'
    · exact (EReal.coe_toReal h2 h3).symm

/-- **Case `Δ₁ᴮ = 0 = Δ₀ᴮ`** (Appendix A, Part I): "the linear flow never stalls either
(`v̇_Lin` is a non-zero constant along each orbit)": `T⁺(z, φ_Lin) ⊆ F₀`. -/
theorem NecessityHalf.lin_limitSet_subset_faceF0_of_B_zero (G : Game) (h0 : 0 ≤ G.A.Δ₀)
    (h1 : 0 < G.A.Δ₁) (hB0 : G.B.Δ₀ = 0) (hB1 : G.B.Δ₁ = 0) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) : limitSet cemb φ atTop z ⊆ faceF0 := by
  have hw := lin_snd_const_of_B_zero G hB0 hB1 hφ z
  refine LimitTransport.limitSet_subset_faceF0 ?_
  refine Asymp.tendsto_atBot_of_deriv_le (t₁ := 0) (c := -vLin G.A.Δ₀ G.A.Δ₁ z.2)
    (neg_pos.2 (Corridors.vLin_neg h0 h1 z.2)) (fun t _ => hφ.hasDerivAt_fst z t)
    (fun t _ => by rw [hw t, neg_neg])

/-- **Appendix A, Part I, half-degenerate branch, case `Δ₁ᴮ = 0 = Δ₀ᴮ`**: "sweep, with
`F₀`". The forward limit points `(+∞, n)` of the orbits through `(0, n)` accumulate at the
vertex `(1, 1) ∉ F₀`. For `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem no_equiv_half_B_zero (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB0 : G.B.Δ₀ = 0) (hB1 : G.B.Δ₁ = 0) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLog φLin := by
  refine not_topEquiv_cemb_of_sweep hLin.continuous_orbit LimitTransport.isClosed_faceF0
    (lin_limitSet_subset_faceF0_of_B_zero G h0 h1 hB0 hB1 hLin)
    LimitTransport.top_top_mem_corners (by simp [faceF0]) ?_
  refine mem_closure_of_coords (fun n => ((⊤ : EReal), (((n : ℝ) : ℝ) : EReal)))
    (fun n => (0, (n : ℝ))) (fun n => ?_) (fun n => LimitTransport.faceF1_subset_boundary rfl)
    tendsto_const_nhds (tendsto_top_of_ge fun n => le_rfl)
  rw [log_limitSet_of_B_zero G h0 h1 hB0 hB1 hLog]
  rfl

/-! ## Case `Δ₁ᴮ = 0 < Δ₀ᴮ`: sweep with `F₀` -/

/-- **Case `Δ₁ᴮ = 0 < Δ₀ᴮ`** (Appendix A, Part I): "For `Δ₀ᴮ > 0`, `w` increases, `y₂`
decreases, `v̇_Log` is bounded below along each orbit, no stalling occurs, `w` converges
(exponential decay of `|ln x₁|` as in the main branch)". Along every log-linear orbit `v → +∞`
and `w` converges to some `w_∞ ≥ w(z)`. For `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem NecessityHalf.log_of_B0_pos (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB1 : G.B.Δ₁ = 0) (hB0 : 0 < G.B.Δ₀) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    Tendsto (fun t => (φ z t).1) atTop atTop ∧
      ∃ wInf : ℝ, z.2 ≤ wInf ∧ Tendsto (fun t => (φ z t).2) atTop (𝓝 wInf) := by
  have hwd : ∀ t, HasDerivAt (fun s => (φ z s).2) (G.B.Δ₀ * splus (-(φ z t).1)) t := fun t => by
    have h := hφ.hasDerivAt_snd z t
    rwa [hB1, vLog_zero_right] at h
  have hwmono : StrictMono (fun t => (φ z t).2) := strictMono_of_deriv_pos fun t => by
    rw [(hwd t).deriv]
    exact mul_pos hB0 (splus_pos _)
  have hwge : ∀ t, 0 ≤ t → z.2 ≤ (φ z t).2 := fun t ht => by
    have h : (φ z 0).2 ≤ (φ z t).2 := hwmono.monotone ht
    rwa [(hφ z).1] at h
  set c := G.A.Δ₁ * splus z.2 with hc
  have hc0 : 0 < c := mul_pos h1 (splus_pos _)
  have hv' : ∀ t, 0 ≤ t → c ≤ vLog G.A.Δ₀ G.A.Δ₁ (φ z t).2 := fun t ht =>
    (mul_le_mul_of_nonneg_left (splus_strictMono.monotone (hwge t ht)) h1.le).trans
      (Corridors.mul_splus_le_vLog h0 _)
  have hvlin : ∀ t, 0 ≤ t → z.1 + c * t ≤ (φ z t).1 := fun t ht => by
    have h := Asymp.add_mul_le_of_le_deriv (f := fun s => (φ z s).1)
      (fun t _ => hφ.hasDerivAt_fst z t) hv' t ht
    simp only [(hφ z).1, sub_zero] at h
    exact h
  refine ⟨Asymp.tendsto_atTop_of_deriv_ge hc0 (fun t _ => hφ.hasDerivAt_fst z t) hv', ?_⟩
  obtain ⟨L, hL, -⟩ := Asymp.tendsto_of_abs_deriv_le_exp (a := 0)
    (C := G.B.Δ₀ * Real.exp (-z.1)) hc0 (fun t _ => hwd t) (fun t ht => by
      rw [abs_of_pos (mul_pos hB0 (splus_pos _))]
      calc G.B.Δ₀ * splus (-(φ z t).1) ≤ G.B.Δ₀ * Real.exp (-(φ z t).1) :=
            mul_le_mul_of_nonneg_left (splus_le_exp _) hB0.le
        _ ≤ G.B.Δ₀ * Real.exp (-z.1 + -c * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hvlin t ht])) hB0.le
        _ = G.B.Δ₀ * Real.exp (-z.1) * Real.exp (-c * t) := by
            rw [Real.exp_add, mul_assoc])
  refine ⟨L, ?_, hL⟩
  exact (hwge 0 le_rfl).trans (hwmono.monotone.ge_of_tendsto hL 0)

/-- **Case `Δ₁ᴮ = 0 < Δ₀ᴮ`** (Appendix A, Part I): "the linear flow cannot stall here
(a linear stall requires `y₁ → 1`, but the opponent's linear velocity `−Δ₀ᴮ x₁` drives `y₁`
downwards), so `T⁺(·, φ_Lin) ⊆ F₀`". For `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem NecessityHalf.lin_limitSet_subset_faceF0_of_B0_pos (G : Game) (h0 : 0 ≤ G.A.Δ₀)
    (h1 : 0 < G.A.Δ₁) (hB1 : G.B.Δ₁ = 0) (hB0 : 0 < G.B.Δ₀) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) : limitSet cemb φ atTop z ⊆ faceF0 := by
  have hwd : ∀ t, HasDerivAt (fun s => (φ z s).2) (-(G.B.Δ₀ * Real.sigmoid (φ z t).1)) t :=
    fun t => by
      have h := hφ.hasDerivAt_snd z t
      rwa [hB1, vLin_zero_right] at h
  have hwanti : StrictAnti (fun t => (φ z t).2) := strictAnti_of_deriv_neg fun t => by
    rw [(hwd t).deriv]
    exact neg_neg_of_pos (mul_pos hB0 (Real.sigmoid_pos _))
  have hwle : ∀ t, 0 ≤ t → (φ z t).2 ≤ z.2 := fun t ht => by
    have h : (φ z t).2 ≤ (φ z 0).2 := hwanti.antitone ht
    rwa [(hφ z).1] at h
  refine LimitTransport.limitSet_subset_faceF0 ?_
  refine Asymp.tendsto_atBot_of_deriv_le (t₁ := 0) (c := G.A.Δ₁ * Real.sigmoid (-z.2))
    (mul_pos h1 (Real.sigmoid_pos _)) (fun t _ => hφ.hasDerivAt_fst z t) (fun t ht => ?_)
  have h2 := Corridors.vLin_le_neg (Δ₁ := G.A.Δ₁) h0 (φ z t).2
  have h3 : Real.sigmoid (-z.2) ≤ Real.sigmoid (-(φ z t).2) :=
    Real.sigmoid_monotone (neg_le_neg (hwle t ht))
  have h4 := mul_le_mul_of_nonneg_left h3 h1.le
  linarith

/-- **Case `Δ₁ᴮ = 0 < Δ₀ᴮ`** (Appendix A, Part I): "the forward limit points `(1, y_∞)`
accumulate at the vertex `(1, 1)`". -/
theorem NecessityHalf.top_top_mem_closure_of_B0_pos (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB1 : G.B.Δ₁ = 0) (hB0 : 0 < G.B.Δ₀) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLog φ) :
    ((⊤ : EReal), (⊤ : EReal)) ∈
      closure {q | q ∉ range cemb ∧ ∃ z, q ∈ limitSet cemb φ atTop z} := by
  have h := fun n : ℕ => log_of_B0_pos G h0 h1 hB1 hB0 hφ (0, (n : ℝ))
  choose hv W hW hwW using h
  refine mem_closure_of_coords (fun n => ((⊤ : EReal), (W n : EReal))) (fun n => (0, (n : ℝ)))
    (fun n => LimitTransport.mem_limitSet_cemb (EReal.tendsto_coe_nhds_top_iff.2 (hv n))
      (EReal.tendsto_coe.2 (hwW n)))
    (fun n => LimitTransport.faceF1_subset_boundary rfl) tendsto_const_nhds
    (tendsto_top_of_ge fun n => EReal.coe_le_coe_iff.2 (hW n))

/-- **Appendix A, Part I, half-degenerate branch, case `Δ₁ᴮ = 0 < Δ₀ᴮ`**: "the forward
limit points `(1, y_∞)` accumulate at the vertex `(1, 1)`; [...] `T⁺(·, φ_Lin) ⊆ F₀`: sweep".
For `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem no_equiv_half_B1_zero_B0_pos (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB1 : G.B.Δ₁ = 0) (hB0 : 0 < G.B.Δ₀) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLog φLin :=
  not_topEquiv_cemb_of_sweep hLin.continuous_orbit LimitTransport.isClosed_faceF0
    (lin_limitSet_subset_faceF0_of_B0_pos G h0 h1 hB1 hB0 hLin)
    LimitTransport.top_top_mem_corners (by simp [faceF0])
    (top_top_mem_closure_of_B0_pos G h0 h1 hB1 hB0 hLog)

/-! ## Case `Δ₁ᴮ = 0 > Δ₀ᴮ`: vertex limit in backward time -/

/-- **Case `Δ₁ᴮ = 0 > Δ₀ᴮ`** (Appendix A, Part I): "argue backwards in time: backwards,
`v` decreases and `w` increases, so `y₂` decreases, `v̇_Log` stays bounded below, no backward
stall occurs, `v → −∞`, and `|ẇ| = |Δ₀ᴮ| |ln x₁| → ∞` sends `w → +∞`: every orbit converges
backwards to the vertex `(0, 1)`". As `t → −∞`: `v → −∞` and `w → +∞`. (Backwards, `ẇ` is even
bounded below by `|Δ₀ᴮ| splus(-v(z)) > 0`, which already sends `w → +∞`.) For
`Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem NecessityHalf.log_bwd_of_B0_neg (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB1 : G.B.Δ₁ = 0) (hB0 : G.B.Δ₀ < 0) {φ : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    Tendsto (fun t => (φ z t).1) atBot atBot ∧ Tendsto (fun t => (φ z t).2) atBot atTop := by
  -- the reversed coordinates `u(s) = v(-s)`, `ω(s) = w(-s)`
  have hu : ∀ s, 0 ≤ s → HasDerivAt (fun s => (φ z (-s)).1)
      (-vLog G.A.Δ₀ G.A.Δ₁ (φ z (-s)).2) s :=
    Asymp.comp_neg (f := fun t => (φ z t).1) (t₀ := 0) (fun t _ => hφ.hasDerivAt_fst z t)
  have hω : ∀ s, 0 ≤ s → HasDerivAt (fun s => (φ z (-s)).2)
      (-(G.B.Δ₀ * splus (-(φ z (-s)).1))) s := fun s hs => by
    have h := Asymp.comp_neg (f := fun t => (φ z t).2) (t₀ := 0)
      (fun t _ => hφ.hasDerivAt_snd z t) s hs
    rwa [hB1, vLog_zero_right] at h
  have hωmono : MonotoneOn (fun s => (φ z (-s)).2) (Ici 0) :=
    Asymp.monotoneOn_Ici_of_deriv_nonneg hω fun s _ =>
      (neg_pos.2 (mul_neg_of_neg_of_pos hB0 (splus_pos _))).le
  have hωge : ∀ s, 0 ≤ s → z.2 ≤ (φ z (-s)).2 := fun s hs => by
    have h := hωmono (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    simpa [(hφ z).1] using h
  have hu' : ∀ s, 0 ≤ s → -vLog G.A.Δ₀ G.A.Δ₁ (φ z (-s)).2 ≤ -(G.A.Δ₁ * splus z.2) :=
    fun s hs => neg_le_neg ((mul_le_mul_of_nonneg_left (splus_strictMono.monotone (hωge s hs))
      h1.le).trans (Corridors.mul_splus_le_vLog h0 _))
  have hubot : Tendsto (fun s => (φ z (-s)).1) atTop atBot :=
    Asymp.tendsto_atBot_of_deriv_le (mul_pos h1 (splus_pos _)) hu hu'
  have hule : ∀ s, 0 ≤ s → (φ z (-s)).1 ≤ z.1 := fun s hs => by
    have h := Asymp.le_add_mul_of_deriv_le hu (fun s hs =>
      (hu' s hs).trans (neg_nonpos.2 (mul_pos h1 (splus_pos _)).le)) s hs
    simp only [neg_zero, (hφ z).1] at h
    nlinarith [mul_pos h1 (splus_pos z.2)]
  have hωtop : Tendsto (fun s => (φ z (-s)).2) atTop atTop :=
    Asymp.tendsto_atTop_of_deriv_ge (c := -G.B.Δ₀ * splus (-z.1))
      (mul_pos (neg_pos.2 hB0) (splus_pos _)) hω (fun s hs => by
        have h2 : splus (-z.1) ≤ splus (-(φ z (-s)).1) :=
          splus_strictMono.monotone (neg_le_neg (hule s hs))
        have h3 := mul_le_mul_of_nonneg_left h2 (neg_pos.2 hB0).le
        linarith)
  exact ⟨Asymp.tendsto_comp_neg_atTop_iff.1 hubot, Asymp.tendsto_comp_neg_atTop_iff.1 hωtop⟩

/-- **Appendix A, Part I, half-degenerate branch, case `Δ₁ᴮ = 0 > Δ₀ᴮ`**: "every orbit
converges backwards to the vertex `(0, 1) ∈ F₀`, and the vertex-limit mechanism applies in
backward time" (no backward linear limit point lies on `F₀`, `corridor_lin_bwd_not_mem_faceF0`).
For `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem no_equiv_half_B1_zero_B0_neg (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB1 : G.B.Δ₁ = 0) (hB0 : G.B.Δ₀ < 0) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLog φLin := by
  obtain ⟨hv, hw⟩ := log_bwd_of_B0_neg G h0 h1 hB1 hB0 hLog 0
  exact not_topEquiv_cemb_of_vertex_limit_bwd hLin.continuous_orbit
    LimitTransport.bot_top_mem_corners
    (LimitTransport.mem_limitSet_cemb (EReal.tendsto_coe_nhds_bot_iff.2 hv)
      (EReal.tendsto_coe_nhds_top_iff.2 hw))
    (fun z' hz' => corridor_lin_bwd_not_mem_faceF0 G h0 h1 hLin z' _ hz' rfl)

/-! ## The half-degenerate branch -/

/-- **Theorem 3.1, necessity, the half-degenerate branch** (Appendix A, Part I). "On
the half-degenerate branch (`Δ₀ᴬ = 0 < Δ₁ᴬ` under the chosen orientation; the mirrored variants
follow by relabelling) [...] We distinguish the opponent's parameters." [Four cases.] "In every
case the assumed equivalence is contradicted."

For every game with `Δ₀ᴬ = 0 < Δ₁ᴬ` and all phase flows `φ_Log`, `φ_Lin` of the two fields (which
exist and are unique, `Game.existsUnique_phaseFlow_log`, `Game.existsUnique_phaseFlow_lin`), the
log-linear flow is not topologically equivalent to the linear flow in the sense of
Definition 3.1. -/
theorem no_equiv_half (G : Game) (h0 : G.A.Δ₀ = 0) (h1 : 0 < G.A.Δ₁)
    (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ) (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) : ¬ TopologicallyEquivalent cemb corners φLog φLin := by
  rcases lt_trichotomy G.B.Δ₁ 0 with hB1 | hB1 | hB1
  · exact no_equiv_half_B1_neg G h0 h1 hB1 φLog φLin hLog hLin
  · rcases lt_trichotomy G.B.Δ₀ 0 with hB0 | hB0 | hB0
    · exact no_equiv_half_B1_zero_B0_neg G h0.ge h1 hB1 hB0 φLog φLin hLog hLin
    · exact no_equiv_half_B_zero G h0.ge h1 hB0 hB1 φLog φLin hLog hLin
    · exact no_equiv_half_B1_zero_B0_pos G h0.ge h1 hB1 hB0 φLog φLin hLog hLin
  · exact no_equiv_half_B1_pos G h0.ge h1 hB1 φLog φLin hLog hLin

/-! ## Weak dominance does not force elimination (the paragraph after Corollary 2.2)

The paragraph after Corollary 2.2: "The uniform rate does not need strict dominance, only two
columns in which the dominance is strict. If `A_ik > A_jk` in two columns `k ≠ l`, the same
argument gives `f_i − f_j ≤ δ (ln y_k + ln y_l) ≤ −2δ ln 2`, where `δ` is the smaller of the two
margins and the second inequality holds because `y_k + y_l ≤ 1`, so `x_i/x_j → 0` and the weakly
dominant strategy `i` is eliminated. If the inequality is strict in exactly one column `k`, the
gap `(A_ik − A_jk) ln y_k` vanishes as the opponent concentrates on that column, and the ratio
`x_i/x_j` may converge to a positive limit. Elimination therefore does not extend to every
weakly dominant strategy (see the two-action stalling orbits in Appendix A)."

Two strict columns: `NecessityHalf.logFit_gap_le_of_two_strict`,
`weak_dominance_two_strict_eliminated`. One strict column: the gap
`f_i − f_j = Σ_k (A_ik − A_jk) ln y_k` vanishes exactly when the opponent concentrates on the
strict column (`NecessityHalf.logFit_gap_tendsto_zero_iff`, `NecessityHalf.gap_tendsto_zero_iff`),
and it diverges to `−∞` when the opponent's share of that column tends to `0`
(`NecessityHalf.logFit_gap_tendsto_atBot`); the ratio converges to a positive limit, and the
weakly dominant strategy is not eliminated (`weak_dominance_stalls`,
`weak_dominance_stalls_simplex`, `weak_dominance_stalls_example`). -/

namespace NecessityHalf

/-- With `Δ₀ = 0 < Δ₁` (that is, `T = R` and `P > S`), Strategy 2 weakly dominates Strategy 1
(`≥` entrywise with one strict inequality), and it is not strictly dominant. -/
theorem rowDominates_of_half (a : Payoffs) (h0 : a.Δ₀ = 0) (h1 : 0 < a.Δ₁) :
    RowDominates a.toMatrix 1 0 ∧ ¬ StrictlyDominant a.toMatrix 1 := by
  unfold Payoffs.Δ₀ at h0
  unfold Payoffs.Δ₁ at h1
  refine ⟨⟨fun k => ?_, ⟨1, ?_⟩⟩, fun h => ?_⟩
  · fin_cases k <;> simp [Payoffs.toMatrix] <;> linarith
  · simp [Payoffs.toMatrix]
    linarith
  · have := h 0 (by decide) 0
    simp [Payoffs.toMatrix] at this
    linarith

/-- An explicit game for the paragraph after Corollary 2.2: Agent A has
`(R, S, T, P) = (0, 0, 0, 1)`, so `Δ₀ᴬ = 0 < Δ₁ᴬ = 1` and Strategy 2 weakly dominates
Strategy 1; Agent B has `(R, S, T, P) = (0, 1, 0, 0)`, so `Δ₀ᴮ = 0` and `Δ₁ᴮ = -1 < 0`. -/
def weakGame : Game := ⟨⟨0, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩⟩

theorem weakGame_A_Δ₀ : weakGame.A.Δ₀ = 0 := by norm_num [weakGame, Payoffs.Δ₀]
theorem weakGame_A_Δ₁ : weakGame.A.Δ₁ = 1 := by norm_num [weakGame, Payoffs.Δ₁]
theorem weakGame_B_Δ₁ : weakGame.B.Δ₁ = -1 := by norm_num [weakGame, Payoffs.Δ₁]

/-- In a two-action game with `Δ₀ = 0 < Δ₁`, the log-linear fitness gap of the weakly dominant
Strategy 2 over Strategy 1 is `f₂ − f₁ = −v̇_Log = −Δ₁ splus(w) = Δ₁ ln y₂`
(`Reduction.logFit_sub_sig`). It tends to `0` along a curve `w(t)` iff `w → −∞`, that is iff
`y₂ → 1`: the opponent concentrates on column 2, the column in which the inequality
`P > S` is strict. -/
theorem gap_tendsto_zero_iff {α : Type*} {l : Filter α} {Δ₁ : ℝ} (h1 : 0 < Δ₁) (w : α → ℝ) :
    Tendsto (fun t => vLog 0 Δ₁ (w t)) l (𝓝 0) ↔ Tendsto w l atBot := by
  have e : ∀ x, vLog 0 Δ₁ x = Δ₁ * splus x := fun x => by
    rw [vLog_eq_splus]
    ring
  simp only [e]
  constructor
  · intro h
    rw [tendsto_atBot]
    intro b
    have hb : 0 < Δ₁ * splus b := mul_pos h1 (splus_pos b)
    filter_upwards [h.eventually (gt_mem_nhds hb)] with t ht
    exact (splus_strictMono.lt_iff_lt.1 (lt_of_mul_lt_mul_left ht h1.le)).le
  · intro h
    have h2 : Tendsto (fun t => Δ₁ * Real.exp (w t)) l (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h).const_mul Δ₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun t => ?_)
      (fun t => ?_)
    · exact (mul_pos h1 (splus_pos _)).le
    · exact mul_le_mul_of_nonneg_left (splus_le_exp _) h1.le

/-- If the inequality `A_ik ≥ A_jk` is an equality in every column but `k₀`, then
`f_i − f_j = (A_ik₀ − A_jk₀) ln y_k₀` (log-linear fitness, eq. (5)). -/
lemma logFit_sub_of_single_strict {ι κ : Type*} [Fintype κ] {A : Matrix ι κ ℝ} {i j : ι}
    {k₀ : κ} (heq : ∀ k, k ≠ k₀ → A i k = A j k) (y : κ → ℝ) :
    logFit A y i - logFit A y j = (A i k₀ - A j k₀) * Real.log (y k₀) := by
  rw [Inversion.logFit_sub]
  refine Finset.sum_eq_single k₀ (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ k₀) h)
  rw [heq k hk, sub_self, zero_mul]

/-- **The paragraph after Corollary 2.2**, one strict column: "the gap `(A_ik − A_jk) ln y_k`
vanishes as the opponent concentrates on that column". Suppose `A_ik ≥ A_jk` with equality in
every column but `k₀`, where it is strict. Then, along any family of interior opponent states
`y(t)`, the log-linear fitness gap `f_i − f_j` tends to `0` iff `y_k₀(t) → 1`, i.e. iff the
opponent concentrates on the strict column `k₀`. -/
theorem logFit_gap_tendsto_zero_iff {ι κ : Type*} [Fintype κ] {A : Matrix ι κ ℝ} {i j : ι}
    {k₀ : κ} (heq : ∀ k, k ≠ k₀ → A i k = A j k) (hk₀ : A j k₀ < A i k₀) {α : Type*}
    {l : Filter α} {y : α → κ → ℝ} (hy : ∀ t, y t ∈ openSimplex κ) :
    Tendsto (fun t => logFit A (y t) i - logFit A (y t) j) l (𝓝 0) ↔
      Tendsto (fun t => y t k₀) l (𝓝 1) := by
  simp only [logFit_sub_of_single_strict heq]
  have hc : 0 < A i k₀ - A j k₀ := sub_pos.2 hk₀
  constructor
  · intro h
    have h2 : Tendsto (fun t => Real.log (y t k₀)) l (𝓝 0) := by
      have := h.const_mul (A i k₀ - A j k₀)⁻¹
      simp only [mul_zero] at this
      refine this.congr fun t => ?_
      field_simp
    have h3 := (Real.continuous_exp.tendsto 0).comp h2
    simp only [Real.exp_zero] at h3
    refine h3.congr fun t => ?_
    simp [Real.exp_log ((hy t).1 k₀)]
  · intro h
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h
    simp only [Real.log_one] at h2
    simpa using h2.const_mul (A i k₀ - A j k₀)

/-- **The paragraph after Corollary 2.2**, one strict column: the gap vanishes only when the
opponent concentrates on that column. If
`A_ik ≥ A_jk` for all `k` and the inequality is strict in column `k₀`, then whenever the
opponent's share `y_k₀` of that strict column tends to `0` (in particular when the opponent
concentrates on the other columns), the gap `f_i − f_j ≤ (A_ik₀ − A_jk₀) ln y_k₀` tends to
`−∞`; it does not vanish. -/
theorem logFit_gap_tendsto_atBot {ι κ : Type*} [Fintype κ] {A : Matrix ι κ ℝ} {i j : ι}
    (hle : ∀ k, A j k ≤ A i k) {k₀ : κ} (hk₀ : A j k₀ < A i k₀) {α : Type*}
    {l : Filter α} {y : α → κ → ℝ} (hy : ∀ t, y t ∈ openSimplex κ)
    (h : Tendsto (fun t => y t k₀) l (𝓝 0)) :
    Tendsto (fun t => logFit A (y t) i - logFit A (y t) j) l atBot := by
  have hle' : ∀ t, logFit A (y t) i - logFit A (y t) j ≤
      (A i k₀ - A j k₀) * Real.log (y t k₀) := fun t => by
    rw [Inversion.logFit_sub]
    have hf : ∀ k, (A i k - A j k) * Real.log (y t k) ≤ 0 := fun k =>
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hle k))
        (Inversion.log_nonpos_of_mem_openSimplex (hy t) k)
    have := Finset.single_le_sum (f := fun k => -((A i k - A j k) * Real.log (y t k)))
      (fun k _ => neg_nonneg.2 (hf k)) (Finset.mem_univ k₀)
    simp only [Finset.sum_neg_distrib] at this
    linarith
  have h' : Tendsto (fun t => y t k₀) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun t => (hy t).1 k₀⟩
  exact tendsto_atBot_mono hle'
    ((Real.tendsto_log_nhdsGT_zero.comp h').const_mul_atBot (sub_pos.2 hk₀))

/-- **The paragraph after Corollary 2.2**, two strict columns: "If `A_ik > A_jk` in two columns
`k ≠ l`, the same argument gives `f_i − f_j ≤ δ (ln y_k + ln y_l) ≤ −2δ ln 2`". If
`A_ik ≥ A_jk` for all `k` and the inequality is strict in two columns `a ≠ b`, with margins at
least `δ ≥ 0`, then `f_i − f_j ≤ −2 ln 2 · δ` on the whole open simplex (as `y_a y_b ≤ 1/4`). The
gap cannot vanish: the uniform rate of Corollary 2.2 persists. -/
theorem logFit_gap_le_of_two_strict {ι κ : Type*} [Fintype κ] {A : Matrix ι κ ℝ} {i j : ι}
    (hle : ∀ k, A j k ≤ A i k) {a b : κ} (hab : a ≠ b) {δ : ℝ} (hδa : δ ≤ A i a - A j a)
    (hδb : δ ≤ A i b - A j b) (hδ0 : 0 ≤ δ) {y : κ → ℝ} (hy : y ∈ openSimplex κ) :
    logFit A y i - logFit A y j ≤ -(2 * Real.log 2 * δ) := by
  classical
  rw [Inversion.logFit_sub]
  set f : κ → ℝ := fun k => (A i k - A j k) * Real.log (y k) with hfdef
  have hf : ∀ k, f k ≤ 0 := fun k =>
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hle k))
      (Inversion.log_nonpos_of_mem_openSimplex hy k)
  have hsub : ∑ k, f k ≤ ∑ k ∈ ({a, b} : Finset κ), f k := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => -f k)
      (Finset.subset_univ ({a, b} : Finset κ)) (fun k _ _ => neg_nonneg.2 (hf k))
    simp only [Finset.sum_neg_distrib] at this
    linarith
  rw [Finset.sum_pair hab] at hsub
  have hya := hy.1 a
  have hyb := hy.1 b
  have hla : f a ≤ δ * Real.log (y a) :=
    mul_le_mul_of_nonpos_right hδa (Inversion.log_nonpos_of_mem_openSimplex hy a)
  have hlb : f b ≤ δ * Real.log (y b) :=
    mul_le_mul_of_nonpos_right hδb (Inversion.log_nonpos_of_mem_openSimplex hy b)
  have hsum : y a + y b ≤ 1 := by
    rw [← hy.2, ← Finset.sum_pair hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => (hy.1 k).le)
  have hprod : y a * y b ≤ 1 / 4 := by nlinarith [sq_nonneg (y a - y b)]
  have hlog : Real.log (y a) + Real.log (y b) ≤ -(2 * Real.log 2) := by
    rw [← Real.log_mul hya.ne' hyb.ne']
    calc Real.log (y a * y b) ≤ Real.log (1 / 4) := Real.log_le_log (mul_pos hya hyb) hprod
      _ = -(2 * Real.log 2) := by
        rw [one_div, Real.log_inv, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast
        ring
  have h4 := mul_le_mul_of_nonneg_left hlog hδ0
  show ∑ k, f k ≤ _
  nlinarith

end NecessityHalf

/-- **The paragraph after Corollary 2.2**, two strict columns: "so `x_i/x_j → 0` and the weakly
dominant strategy `i` is eliminated" under the log-linear fitness (5).
If `A_ik ≥ A_jk` for all `k`, with strict inequality in two columns `a ≠ b`, then along every
interior trajectory of the log-linear model on `[0, ∞)` (which exist from every interior start,
`exists_logSolution`) the ratio `x_i(t)/x_j(t)` tends to `0` at an exponential rate, and the
share `x_i(t)` of the weakly dominant strategy itself tends to `0` (as `x_i ≤ x_i/x_j`). -/
theorem weak_dominance_two_strict_eliminated {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {B : Matrix κ ι ℝ} {i j : ι} (hle : ∀ k, A j k ≤ A i k) {a b : κ}
    (hab : a ≠ b) (ha : A j a < A i a) (hb : A j b < A i b) {x : ℝ → ι → ℝ}
    {y : ℝ → κ → ℝ} (hxy : IsLogSolution A B (Ici 0) x y) :
    Tendsto (fun t => x t i / x t j) atTop (𝓝 0) ∧ Tendsto (fun t => x t i) atTop (𝓝 0) := by
  set δ := min (A i a - A j a) (A i b - A j b) with hδdef
  have hδ0 : 0 < δ := lt_min (sub_pos.2 ha) (sub_pos.2 hb)
  set r := 2 * Real.log 2 * δ with hr
  have hr0 : 0 < r := mul_pos (mul_pos two_pos (Real.log_pos one_lt_two)) hδ0
  set g : ℝ → ℝ := fun t => Real.log (x t i / x t j) + r * t with hg
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt g (logFit A (y t) i - logFit A (y t) j + r)
      (Ici 0) t := fun t ht =>
    (hxy.hasDerivWithinAt_log_ratio_x ht i j).add (by
      simpa using ((hasDerivWithinAt_id t (Ici 0)).const_mul r))
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => logFit A (y t) i - logFit A (y t) j + r) (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht ⊢
      exact (hd t (Ioi_subset_Ici_self ht)).mono Ioi_subset_Ici_self
    · rw [interior_Ici] at ht
      have := NecessityHalf.logFit_gap_le_of_two_strict hle hab (min_le_left _ _)
        (min_le_right _ _) hδ0.le ((hxy.interior t (Ioi_subset_Ici_self ht)).2)
      linarith
  set g0 := Real.log (x 0 i / x 0 j)
  have hup : ∀ t ∈ Ici (0:ℝ), x t i / x t j ≤ Real.exp g0 * Real.exp (-(r * t)) := by
    intro t ht
    have hx := (hxy.interior t ht).1
    have h1 := hanti (mem_Ici.mpr le_rfl) ht ht
    simp only [hg, mul_zero, add_zero] at h1
    rw [← Real.exp_add, ← Real.exp_log (div_pos (hx.1 i) (hx.1 j))]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlim : Tendsto (fun t => Real.exp g0 * Real.exp (-(r * t))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hr0)).const_mul (Real.exp g0)
    simpa using this
  have hratio : Tendsto (fun t => x t i / x t j) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have hx := (hxy.interior t ht).1
      exact (div_pos (hx.1 i) (hx.1 j)).le
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact hup t ht
  refine ⟨hratio, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact ((hxy.interior t ht).1.1 i).le
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have hx := (hxy.interior t ht).1
    rw [le_div_iff₀ (hx.1 j)]
    exact mul_le_of_le_one_right (hx.1 i).le (Inversion.le_one_of_mem_openSimplex hx j)

/-! DEVIATION (stronger, explicit): the paper says the ratio "may converge to a positive limit".
`weak_dominance_stalls` proves that it does along EVERY orbit, for every game with
`Δ₀ᴬ = 0 < Δ₁ᴬ` and `Δ₁ᴮ < 0` (an open condition on Agent B's payoffs, any `Δ₀ᴮ`), stated in
log-odds coordinates for the orbits of the log-linear phase flow; `weak_dominance_stalls_simplex`
is the same for interior trajectories of eq. (3) defined for all real times. -/

/-- **The paragraph after Corollary 2.2: "Elimination therefore does not extend to every
weakly dominant strategy (see the two-action stalling orbits in Appendix A)"**, in log-odds
coordinates. Let Agent A have `Δ₀ᴬ = 0 < Δ₁ᴬ` (so Strategy 2 weakly, but not strictly, dominates
Strategy 1: `NecessityHalf.rowDominates_of_half`) and Agent B have `Δ₁ᴮ < 0` (any `Δ₀ᴮ`). Then
along EVERY orbit of the log-linear phase flow, `v(t)` converges to a finite `v̄ > v(0)` and
`w(t) → −∞`.

On the simplex (`x₁ = σ(v)`, `y₁ = σ(w)`, Proposition 3.1): the share `x₂ = 1 − σ(v)` of the
weakly dominant strategy decreases (Proposition 2.3) but converges to `1 − σ(v̄) > 0`, so it is
not eliminated; the ratio `x₂/x₁ = e^{−v}` converges to the positive limit `e^{−v̄}`; and the
opponent's share `y₁ = σ(w) → 0`, i.e. the opponent concentrates on column 2, the column in
which Agent A's dominance is strict. See `weak_dominance_stalls_simplex` for the statement about
interior trajectories of eq. (3) on the simplex, and `weak_dominance_stalls_example` for an
explicit game. -/
theorem weak_dominance_stalls (G : Game) (h0 : G.A.Δ₀ = 0) (h1 : 0 < G.A.Δ₁) (hB : G.B.Δ₁ < 0)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    ∃ vbar : ℝ, z.1 < vbar ∧ Tendsto (fun t => (φ z t).1) atTop (𝓝 vbar) ∧
      Tendsto (fun t => (φ z t).2) atTop atBot :=
  stalls_of_B1_neg G h0 h1 hB hφ z

/-- Interior trajectories of the log-linear replicator dynamics eq. (3) defined for all real
times exist, for every `2 × 2` game, from every interior start: `(σ(v(t)), σ(w(t)))` for an orbit
`(v, w)` of the log-linear phase flow (`Reduction.isLogSolution_sig_iff`). So
`weak_dominance_stalls_simplex` is not vacuous. -/
theorem NecessityHalf.exists_logSolution_univ (G : Game) (z : ℝ × ℝ) :
    ∃ x y : ℝ → Fin 2 → ℝ, IsLogSolution G.A.toMatrix G.B.toMatrix univ x y ∧
      x 0 = LogOdds.sig z.1 ∧ y 0 = LogOdds.sig z.2 := by
  obtain ⟨φ, hφ, -⟩ := G.existsUnique_phaseFlow_log
  refine ⟨fun t => LogOdds.sig (φ z t).1, fun t => LogOdds.sig (φ z t).2, ?_, ?_, ?_⟩
  · exact (Reduction.isLogSolution_sig_iff G univ (fun t => (φ z t).1) (fun t => (φ z t).2)).2
      fun t _ => ⟨(hφ.hasDerivAt_fst z t).hasDerivWithinAt,
        (hφ.hasDerivAt_snd z t).hasDerivWithinAt⟩
  · simp [(hφ z).1]
  · simp [(hφ z).1]

/-- The paragraph after Corollary 2.2, on the simplex: under the hypotheses of
`weak_dominance_stalls`, along every interior trajectory `(x, y)` of the log-linear replicator
dynamics eq. (3) defined for all real times, the share `x₂(t)` of Agent A's weakly dominant
Strategy 2 converges to a limit `p ∈ (0, 1)`, the ratio `x₂/x₁` converges to `p/(1 − p) > 0`,
and `y₁(t) → 0`. (Such trajectories exist from every interior start:
`NecessityHalf.exists_logSolution_univ`, and `exists_logSolution_univ` in `Inversion.lean`.) -/
theorem weak_dominance_stalls_simplex (G : Game) (h0 : G.A.Δ₀ = 0) (h1 : 0 < G.A.Δ₁)
    (hB : G.B.Δ₁ < 0) {x y : ℝ → Fin 2 → ℝ}
    (hxy : IsLogSolution G.A.toMatrix G.B.toMatrix univ x y) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ Tendsto (fun t => x t 1) atTop (𝓝 p) ∧
      Tendsto (fun t => x t 1 / x t 0) atTop (𝓝 (p / (1 - p))) ∧
      Tendsto (fun t => y t 0) atTop (𝓝 0) := by
  obtain ⟨hint, hd⟩ := (Reduction.isLogSolution_univ_iff' G x y).1 hxy
  obtain ⟨φ, hφ, -⟩ := G.existsUnique_phaseFlow_log
  have heq : ∀ t, φ (LogOdds.lodds (x 0), LogOdds.lodds (y 0)) t =
      (LogOdds.lodds (x t), LogOdds.lodds (y t)) :=
    hφ.eq_of_solution_decoupled G.lipschitzWith_fieldLog (fun t => (hd t).1) (fun t => (hd t).2)
  obtain ⟨L, -, hvL, hwL⟩ := stalls_of_B1_neg G h0 h1 hB hφ
    (LogOdds.lodds (x 0), LogOdds.lodds (y 0))
  simp only [heq] at hvL hwL
  have hx1 : ∀ t, x t 1 = 1 - Real.sigmoid (LogOdds.lodds (x t)) := fun t => by
    conv_lhs => rw [← LogOdds.sig_lodds (hint t).1]
    rfl
  have hx0 : ∀ t, x t 0 = Real.sigmoid (LogOdds.lodds (x t)) := fun t => by
    conv_lhs => rw [← LogOdds.sig_lodds (hint t).1]
    rfl
  have hy0 : ∀ t, y t 0 = Real.sigmoid (LogOdds.lodds (y t)) := fun t => by
    conv_lhs => rw [← LogOdds.sig_lodds (hint t).2]
    rfl
  have hp0 : 0 < 1 - Real.sigmoid L := sub_pos.2 (Real.sigmoid_lt_one L)
  have hp1 : 1 - Real.sigmoid L < 1 := by linarith [Real.sigmoid_pos L]
  have hs := (continuous_sigmoid.tendsto L).comp hvL
  refine ⟨1 - Real.sigmoid L, hp0, hp1, ?_, ?_, ?_⟩
  · simp only [hx1]
    exact tendsto_const_nhds.sub hs
  · simp only [hx1, hx0, sub_sub_cancel]
    exact (tendsto_const_nhds.sub hs).div hs (Real.sigmoid_pos L).ne'
  · simp only [hy0]
    exact Real.tendsto_sigmoid_atBot.comp hwL

/-- The paragraph after Corollary 2.2, an explicit game (`NecessityHalf.weakGame`:
Agent A `(R, S, T, P) = (0, 0, 0, 1)`, Agent B `(0, 1, 0, 0)`). Strategy 2 weakly but not
strictly dominates Strategy 1 for Agent A, the log-linear phase flow exists, and along every one
of its orbits `v` converges to a finite limit above its initial value while `w → −∞`: the weakly
dominant strategy keeps the share `1 − σ(v̄) > 0`. -/
theorem weak_dominance_stalls_example :
    RowDominates NecessityHalf.weakGame.A.toMatrix 1 0 ∧
      ¬ StrictlyDominant NecessityHalf.weakGame.A.toMatrix 1 ∧
      (∃ φ, IsPhaseFlow NecessityHalf.weakGame.fieldLog φ) ∧
      ∀ φ : ℝ × ℝ → ℝ → ℝ × ℝ, IsPhaseFlow NecessityHalf.weakGame.fieldLog φ → ∀ z : ℝ × ℝ,
        ∃ vbar : ℝ, z.1 < vbar ∧ Tendsto (fun t => (φ z t).1) atTop (𝓝 vbar) ∧
          Tendsto (fun t => (φ z t).2) atTop atBot := by
  have h0 := NecessityHalf.weakGame_A_Δ₀
  have h1 : 0 < NecessityHalf.weakGame.A.Δ₁ := by rw [NecessityHalf.weakGame_A_Δ₁]; norm_num
  have hB : NecessityHalf.weakGame.B.Δ₁ < 0 := by rw [NecessityHalf.weakGame_B_Δ₁]; norm_num
  obtain ⟨hdom, hstrict⟩ := NecessityHalf.rowDominates_of_half _ h0 h1
  obtain ⟨φ, hφ, -⟩ := NecessityHalf.weakGame.existsUnique_phaseFlow_log
  exact ⟨hdom, hstrict, ⟨φ, hφ⟩, fun φ hφ z => weak_dominance_stalls _ h0 h1 hB hφ z⟩

/-! ## The reverse direction of Definition 3.1 on the half-degenerate branch (not printed)

Definition 3.1 is directional (`Symmetry.definition_3_1_not_symmetric`), and Theorem 3.1 is
stated in its direction: "The log-linear flow [...] is not topologically equivalent to its linear
flow". Here the roles of the two
flows are exchanged: limit points of LINEAR orbits are transported (Lemma A.1, for an equivalence
from `φ_Lin` to `φ_Log`) into forward limit sets of the log-linear flow, which lie in the closed
corridor `F₁ ∪ G₀` (`corridor_log`), contain no point of `F₀` (`corridor_log_fwd_not_mem_faceF0`),
and backward ones no point of `F₁` (`corridor_log_bwd_not_mem_faceF1`). The case analysis over
Agent B mirrors the printed one, with linear orbits stalling towards `y₁ → 1`
(`corridor_lin_stall`). -/

namespace NecessityHalf

/-- `σ(x) ≤ e^x`. -/
lemma sigmoid_le_exp (x : ℝ) : Real.sigmoid x ≤ Real.exp x := by
  rw [Real.sigmoid_def, inv_le_iff_one_le_mul₀ (by positivity), mul_add, mul_one,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith [Real.exp_pos x]

/-- `vLin 0 Δ₁ w = -Δ₁ σ(-w)`. -/
lemma vLin_zero_left (Δ₁ w : ℝ) : vLin 0 Δ₁ w = -(Δ₁ * Real.sigmoid (-w)) := by
  unfold vLin
  rw [Real.sigmoid_neg]
  ring

/-- Along a linear orbit with `Δ₁ᴮ = 0 < Δ₀ᴮ`, `w` decreases: `w(t) ≤ w(0)` for `t ≥ 0`. -/
lemma lin_snd_le_of_B0_pos (G : Game) (hB1 : G.B.Δ₁ = 0) (hB0 : 0 < G.B.Δ₀)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (φ z t).2 ≤ z.2 := by
  have hwd : ∀ t, HasDerivAt (fun s => (φ z s).2) (-(G.B.Δ₀ * Real.sigmoid (φ z t).1)) t :=
    fun t => by
      have h := hφ.hasDerivAt_snd z t
      rwa [hB1, vLin_zero_right] at h
  have hwanti : StrictAnti (fun t => (φ z t).2) := strictAnti_of_deriv_neg fun t => by
    rw [(hwd t).deriv]
    exact neg_neg_of_pos (mul_pos hB0 (Real.sigmoid_pos _))
  have h : (φ z t).2 ≤ (φ z 0).2 := hwanti.antitone ht
  rwa [(hφ z).1] at h

/-- Reverse direction, case `Δ₁ᴮ > 0`: linear orbits started far enough to the left (`x₁` small)
converge to the vertex `(0, 0)`: there `ẇ_Lin ≤ -Δ₁ᴮ/2`, so `w → -∞`, `y₂` stays bounded below
and `v → -∞`. For `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem lin_tendsto_bot_bot_of_B1_pos (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB : 0 < G.B.Δ₁) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) :
    ∃ V : ℝ, ∀ z : ℝ × ℝ, z.1 ≤ V →
      Tendsto (fun t => (φ z t).1) atTop atBot ∧ Tendsto (fun t => (φ z t).2) atTop atBot := by
  obtain ⟨V, hV⟩ := eventually_atBot.1 ((Reduction.tendsto_vLin_atBot G.B.Δ₀ G.B.Δ₁).eventually
    (gt_mem_nhds (by linarith : -G.B.Δ₁ < -G.B.Δ₁ / 2)))
  refine ⟨V, fun z hz => ?_⟩
  have hanti := Corridors.lin_fst_strictAnti h0 h1 hφ z
  have hv : ∀ t, 0 ≤ t → (φ z t).1 ≤ V := fun t ht => by
    have h : (φ z t).1 ≤ (φ z 0).1 := hanti.antitone ht
    rw [(hφ z).1] at h
    exact h.trans hz
  have hw' : ∀ t, 0 ≤ t → vLin G.B.Δ₀ G.B.Δ₁ (φ z t).1 ≤ -(G.B.Δ₁ / 2) := fun t ht => by
    have := hV _ (hv t ht)
    linarith
  have hwbot := Asymp.tendsto_atBot_of_deriv_le (t₁ := 0) (half_pos hB)
    (fun t _ => hφ.hasDerivAt_snd z t) hw'
  have hwle : ∀ t, 0 ≤ t → (φ z t).2 ≤ z.2 := fun t ht => by
    have h := Asymp.le_add_mul_of_deriv_le (f := fun s => (φ z s).2)
      (fun t _ => hφ.hasDerivAt_snd z t) hw' t ht
    simp only [(hφ z).1, sub_zero] at h
    nlinarith [half_pos hB]
  have hvbot := Asymp.tendsto_atBot_of_deriv_le (t₁ := 0)
    (c := G.A.Δ₁ * Real.sigmoid (-z.2)) (mul_pos h1 (Real.sigmoid_pos _))
    (fun t _ => hφ.hasDerivAt_fst z t) (fun t ht => by
      have h2 := Corridors.vLin_le_neg (Δ₁ := G.A.Δ₁) h0 (φ z t).2
      have h3 : Real.sigmoid (-z.2) ≤ Real.sigmoid (-(φ z t).2) :=
        Real.sigmoid_monotone (neg_le_neg (hwle t ht))
      have h4 := mul_le_mul_of_nonneg_left h3 h1.le
      linarith)
  exact ⟨hvbot, hwbot⟩

/-- Reverse direction, case `Δ₁ᴮ < 0`: linear orbits started far enough to the left stall:
there `ẇ_Lin ≥ -Δ₁ᴮ/2 > 0`, so `w → +∞` linearly and `|v̇_Lin| = Δ₁ᴬ y₂ ≤ Δ₁ᴬ e^{-w}` is
integrable; `v` converges to a value below its initial one. (Here `Δ₀ᴬ = 0` is needed.) -/
theorem lin_stalls_of_B1_neg (G : Game) (h0 : G.A.Δ₀ = 0) (h1 : 0 < G.A.Δ₁)
    (hB : G.B.Δ₁ < 0) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) :
    ∃ V : ℝ, ∀ z : ℝ × ℝ, z.1 ≤ V → ∃ L : ℝ, L < z.1 ∧
      Tendsto (fun t => (φ z t).1) atTop (𝓝 L) ∧ Tendsto (fun t => (φ z t).2) atTop atTop := by
  obtain ⟨V, hV⟩ := eventually_atBot.1 ((Reduction.tendsto_vLin_atBot G.B.Δ₀ G.B.Δ₁).eventually
    (lt_mem_nhds (by linarith : -G.B.Δ₁ / 2 < -G.B.Δ₁)))
  refine ⟨V, fun z hz => ?_⟩
  have hanti := Corridors.lin_fst_strictAnti h0.ge h1 hφ z
  have hv : ∀ t, 0 ≤ t → (φ z t).1 ≤ V := fun t ht => by
    have h : (φ z t).1 ≤ (φ z 0).1 := hanti.antitone ht
    rw [(hφ z).1] at h
    exact h.trans hz
  set c := -G.B.Δ₁ / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hw' : ∀ t, 0 ≤ t → c ≤ vLin G.B.Δ₀ G.B.Δ₁ (φ z t).1 := fun t ht => (hV _ (hv t ht)).le
  have hwtop := Asymp.tendsto_atTop_of_deriv_ge hc0 (fun t _ => hφ.hasDerivAt_snd z t) hw'
  have hwge : ∀ t, 0 ≤ t → z.2 + c * t ≤ (φ z t).2 := fun t ht => by
    have h := Asymp.add_mul_le_of_le_deriv (f := fun s => (φ z s).2)
      (fun t _ => hφ.hasDerivAt_snd z t) hw' t ht
    simp only [(hφ z).1, sub_zero] at h
    exact h
  obtain ⟨L, hL, -⟩ := Asymp.tendsto_of_abs_deriv_le_exp (a := 0)
    (C := G.A.Δ₁ * Real.exp (-z.2)) hc0 (fun t _ => hφ.hasDerivAt_fst z t) (fun t ht => by
      rw [h0, vLin_zero_left, abs_neg, abs_of_pos (mul_pos h1 (Real.sigmoid_pos _))]
      calc G.A.Δ₁ * Real.sigmoid (-(φ z t).2) ≤ G.A.Δ₁ * Real.exp (-(φ z t).2) :=
            mul_le_mul_of_nonneg_left (sigmoid_le_exp _) h1.le
        _ ≤ G.A.Δ₁ * Real.exp (-z.2 + -c * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hwge t ht])) h1.le
        _ = G.A.Δ₁ * Real.exp (-z.2) * Real.exp (-c * t) := by
            rw [Real.exp_add, mul_assoc])
  refine ⟨L, ?_, hL, hwtop⟩
  have h01 : (φ z 1).1 < (φ z 0).1 := hanti zero_lt_one
  have h1L := hanti.antitone.le_of_tendsto hL 1
  rw [(hφ z).1] at h01
  exact h1L.trans_lt h01

/-- Reverse direction, case `Δ₁ᴮ = 0 > Δ₀ᴮ`: backwards in time every linear orbit converges to
the vertex `(1, 0)`. Backwards, `w` decreases (`ẇ_Lin = |Δ₀ᴮ| x₁ > 0` forwards), so `y₂` stays
bounded below, `v → +∞`, and then `ẇ_Lin ≥ |Δ₀ᴮ| x₁(z)` sends `w → −∞`. For `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem lin_bwd_of_B0_neg (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁) (hB1 : G.B.Δ₁ = 0)
    (hB0 : G.B.Δ₀ < 0) {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) :
    Tendsto (fun t => (φ z t).1) atBot atTop ∧ Tendsto (fun t => (φ z t).2) atBot atBot := by
  have hu : ∀ s, 0 ≤ s → HasDerivAt (fun s => (φ z (-s)).1)
      (-vLin G.A.Δ₀ G.A.Δ₁ (φ z (-s)).2) s :=
    Asymp.comp_neg (f := fun t => (φ z t).1) (t₀ := 0) (fun t _ => hφ.hasDerivAt_fst z t)
  have hω : ∀ s, 0 ≤ s → HasDerivAt (fun s => (φ z (-s)).2)
      (G.B.Δ₀ * Real.sigmoid (φ z (-s)).1) s := fun s hs => by
    have h := Asymp.comp_neg (f := fun t => (φ z t).2) (t₀ := 0)
      (fun t _ => hφ.hasDerivAt_snd z t) s hs
    rwa [hB1, vLin_zero_right, neg_neg] at h
  have hωanti : AntitoneOn (fun s => (φ z (-s)).2) (Ici 0) :=
    Asymp.antitoneOn_Ici_of_deriv_nonpos hω fun s _ =>
      (mul_neg_of_neg_of_pos hB0 (Real.sigmoid_pos _)).le
  have hωle : ∀ s, 0 ≤ s → (φ z (-s)).2 ≤ z.2 := fun s hs => by
    have h := hωanti (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    simpa [(hφ z).1] using h
  have hu' : ∀ s, 0 ≤ s → G.A.Δ₁ * Real.sigmoid (-z.2) ≤ -vLin G.A.Δ₀ G.A.Δ₁ (φ z (-s)).2 :=
    fun s hs => by
      have h2 := Corridors.vLin_le_neg (Δ₁ := G.A.Δ₁) h0 (φ z (-s)).2
      have h3 : Real.sigmoid (-z.2) ≤ Real.sigmoid (-(φ z (-s)).2) :=
        Real.sigmoid_monotone (neg_le_neg (hωle s hs))
      have h4 := mul_le_mul_of_nonneg_left h3 h1.le
      linarith
  have hutop : Tendsto (fun s => (φ z (-s)).1) atTop atTop :=
    Asymp.tendsto_atTop_of_deriv_ge (mul_pos h1 (Real.sigmoid_pos _)) hu hu'
  have huge : ∀ s, 0 ≤ s → z.1 ≤ (φ z (-s)).1 := fun s hs => by
    have h := Asymp.add_mul_le_of_le_deriv hu hu' s hs
    simp only [neg_zero, (hφ z).1] at h
    nlinarith [mul_pos h1 (Real.sigmoid_pos (-z.2))]
  have hωbot : Tendsto (fun s => (φ z (-s)).2) atTop atBot :=
    Asymp.tendsto_atBot_of_deriv_le (c := -G.B.Δ₀ * Real.sigmoid z.1)
      (mul_pos (neg_pos.2 hB0) (Real.sigmoid_pos _)) hω (fun s hs => by
        have h2 : Real.sigmoid z.1 ≤ Real.sigmoid (φ z (-s)).1 :=
          Real.sigmoid_monotone (huge s hs)
        have h3 := mul_le_mul_of_nonneg_left h2 (neg_pos.2 hB0).le
        linarith)
  exact ⟨Asymp.tendsto_comp_neg_atTop_iff.1 hutop, Asymp.tendsto_comp_neg_atTop_iff.1 hωbot⟩

end NecessityHalf

open NecessityHalf in
/-- Reverse direction, case `Δ₁ᴮ > 0` (vertex limit): a linear orbit converges forwards to the
vertex `(0, 0) ∈ F₀`, and no forward log-linear limit point lies on `F₀`. -/
theorem no_equiv_half_rev_B1_pos (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB : 0 < G.B.Δ₁) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ) (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) : ¬ TopologicallyEquivalent cemb corners φLin φLog := by
  obtain ⟨V, hV⟩ := lin_tendsto_bot_bot_of_B1_pos G h0 h1 hB hLin
  obtain ⟨hv, hw⟩ := hV (V, 0) le_rfl
  exact not_topEquiv_cemb_of_vertex_limit hLog.continuous_orbit
    LimitTransport.bot_bot_mem_corners
    (LimitTransport.mem_limitSet_cemb (EReal.tendsto_coe_nhds_bot_iff.2 hv)
      (EReal.tendsto_coe_nhds_bot_iff.2 hw))
    (fun z' hz' => corridor_log_fwd_not_mem_faceF0 G h0 h1 hLog z' _ hz' rfl)

open NecessityHalf in
/-- Reverse direction, case `Δ₁ᴮ < 0` (sweep): the stall points `(v̄, +∞) ∈ G₁` of linear orbits
started at `v = V - n` accumulate at the vertex `(0, 1)`, which the closed corridor `F₁ ∪ G₀` of
the log-linear flow excludes. -/
theorem no_equiv_half_rev_B1_neg (G : Game) (h0 : G.A.Δ₀ = 0) (h1 : 0 < G.A.Δ₁)
    (hB : G.B.Δ₁ < 0) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ) (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) : ¬ TopologicallyEquivalent cemb corners φLin φLog := by
  obtain ⟨V, hV⟩ := lin_stalls_of_B1_neg G h0 h1 hB hLin
  have h := fun n : ℕ => hV (V - n, 0) (by simp)
  choose L hL hvL hwL using h
  refine not_topEquiv_cemb_of_sweep hLog.continuous_orbit isClosed_corridor_log
    (corridor_log G h0.ge h1 hLog) LimitTransport.bot_top_mem_corners
    bot_top_not_mem_corridor_log ?_
  refine mem_closure_of_coords (fun n => ((L n : EReal), ⊤)) (fun n => (V - n, 0))
    (fun n => LimitTransport.mem_limitSet_cemb (EReal.tendsto_coe.2 (hvL n))
      (EReal.tendsto_coe_nhds_top_iff.2 (hwL n)))
    (fun n => LimitTransport.faceG1_subset_boundary rfl) ?_ tendsto_const_nhds
  have hlin : Tendsto (fun n : ℕ => V - (n : ℝ)) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop V
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  exact EReal.tendsto_coe_nhds_bot_iff.2 (tendsto_atBot_mono (fun n => (hL n).le) hlin)

open NecessityHalf in
/-- Reverse direction, case `Δ₁ᴮ = 0 = Δ₀ᴮ` (sweep): the forward limit points `(-∞, n)` of the
linear orbits through `(0, n)` accumulate at the vertex `(0, 1) ∉ F₁ ∪ G₀`. -/
theorem no_equiv_half_rev_B_zero (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB0 : G.B.Δ₀ = 0) (hB1 : G.B.Δ₁ = 0) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLin φLog := by
  refine not_topEquiv_cemb_of_sweep hLog.continuous_orbit isClosed_corridor_log
    (corridor_log G h0 h1 hLog) LimitTransport.bot_top_mem_corners
    bot_top_not_mem_corridor_log ?_
  refine mem_closure_of_coords (fun n => ((⊥ : EReal), (((n : ℝ) : ℝ) : EReal)))
    (fun n => (0, (n : ℝ))) (fun n => ?_) (fun n => LimitTransport.faceF0_subset_boundary rfl)
    tendsto_const_nhds (tendsto_top_of_ge fun n => le_rfl)
  have hw := lin_snd_const_of_B_zero G hB0 hB1 hLin (0, (n : ℝ))
  have hv : Tendsto (fun t => (φLin (0, (n : ℝ)) t).1) atTop atBot :=
    Asymp.tendsto_atBot_of_deriv_le (t₁ := 0) (c := -vLin G.A.Δ₀ G.A.Δ₁ (n : ℝ))
      (neg_pos.2 (Corridors.vLin_neg h0 h1 _)) (fun t _ => hLin.hasDerivAt_fst _ t)
      (fun t _ => by rw [hw t, neg_neg])
  refine LimitTransport.mem_limitSet_cemb (EReal.tendsto_coe_nhds_bot_iff.2 hv) ?_
  simp only [hw]
  exact tendsto_const_nhds

open NecessityHalf in
/-- Reverse direction, case `Δ₁ᴮ = 0 < Δ₀ᴮ` (sweep): the forward limit points of the linear
orbits through `(0, -n)` lie on `F₀` below height `-n` and accumulate at the vertex `(0, 0)`;
every forward log-linear limit set lies in the face `F₁` (`log_of_B0_pos`), which excludes it. -/
theorem no_equiv_half_rev_B1_zero_B0_pos (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB1 : G.B.Δ₁ = 0) (hB0 : 0 < G.B.Δ₀) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLin φLog := by
  refine not_topEquiv_cemb_of_sweep hLog.continuous_orbit LimitTransport.isClosed_faceF1
    (fun z' => LimitTransport.limitSet_subset_faceF1 (log_of_B0_pos G h0 h1 hB1 hB0 hLog z').1)
    LimitTransport.bot_bot_mem_corners (by simp [faceF1]) ?_
  have h : ∀ n : ℕ, ∃ q ∈ limitSet cemb φLin atTop (0, -(n : ℝ)),
      q.1 = ⊥ ∧ q.2 ≤ ((-(n : ℝ) : ℝ) : EReal) := by
    intro n
    obtain ⟨q, hq⟩ := LimitTransport.limitSet_nonempty cemb φLin atTop (0, -(n : ℝ))
    refine ⟨q, hq, lin_limitSet_subset_faceF0_of_B0_pos G h0 h1 hB1 hB0 hLin _ hq, ?_⟩
    exact LimitTransport.limitSet_snd_le (eventually_atTop.2 ⟨0, fun t ht =>
      lin_snd_le_of_B0_pos G hB1 hB0 hLin _ ht⟩) q hq
  choose q hq hq1 hq2 using h
  refine mem_closure_of_coords q (fun n => (0, -(n : ℝ))) hq
    (fun n => LimitTransport.faceF0_subset_boundary (hq1 n)) ?_ (tendsto_bot_of_le hq2)
  exact tendsto_const_nhds.congr fun n => (hq1 n).symm

open NecessityHalf in
/-- Reverse direction, case `Δ₁ᴮ = 0 > Δ₀ᴮ` (vertex limit in backward time): every linear orbit
converges backwards to the vertex `(1, 0) ∈ F₁`, and no backward log-linear limit point lies on
`F₁`. -/
theorem no_equiv_half_rev_B1_zero_B0_neg (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    (hB1 : G.B.Δ₁ = 0) (hB0 : G.B.Δ₀ < 0) (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ)
    (hLog : IsPhaseFlow G.fieldLog φLog) (hLin : IsPhaseFlow G.fieldLin φLin) :
    ¬ TopologicallyEquivalent cemb corners φLin φLog := by
  obtain ⟨hv, hw⟩ := lin_bwd_of_B0_neg G h0 h1 hB1 hB0 hLin 0
  exact not_topEquiv_cemb_of_vertex_limit_bwd hLog.continuous_orbit
    LimitTransport.top_bot_mem_corners
    (LimitTransport.mem_limitSet_cemb (EReal.tendsto_coe_nhds_top_iff.2 hv)
      (EReal.tendsto_coe_nhds_bot_iff.2 hw))
    (fun z' hz' => corridor_log_bwd_not_mem_faceF1 G h0 h1 hLog z' _ hz' rfl)

/-- **Theorem 3.1, necessity, half-degenerate branch, in the reverse direction of
Definition 3.1** (not stated in the paper; Theorem 3.1 says "The log-linear flow of a `2 × 2`
bimatrix game is not topologically equivalent to its linear flow", and the relation of
Definition 3.1 is directional and not symmetric in general,
`Symmetry.definition_3_1_not_symmetric`). For every game with `Δ₀ᴬ = 0 < Δ₁ᴬ` and all phase flows,
the linear flow is not topologically equivalent to the log-linear flow either. -/
theorem no_equiv_half_rev (G : Game) (h0 : G.A.Δ₀ = 0) (h1 : 0 < G.A.Δ₁)
    (φLog φLin : ℝ × ℝ → ℝ → ℝ × ℝ) (hLog : IsPhaseFlow G.fieldLog φLog)
    (hLin : IsPhaseFlow G.fieldLin φLin) : ¬ TopologicallyEquivalent cemb corners φLin φLog := by
  rcases lt_trichotomy G.B.Δ₁ 0 with hB1 | hB1 | hB1
  · exact no_equiv_half_rev_B1_neg G h0 h1 hB1 φLog φLin hLog hLin
  · rcases lt_trichotomy G.B.Δ₀ 0 with hB0 | hB0 | hB0
    · exact no_equiv_half_rev_B1_zero_B0_neg G h0.ge h1 hB1 hB0 φLog φLin hLog hLin
    · exact no_equiv_half_rev_B_zero G h0.ge h1 hB0 hB1 φLog φLin hLog hLin
    · exact no_equiv_half_rev_B1_zero_B0_pos G h0.ge h1 hB1 hB0 φLog φLin hLog hLin
  · exact no_equiv_half_rev_B1_pos G h0.ge h1 hB1 φLog φLin hLog hLin

end DominanceInversion

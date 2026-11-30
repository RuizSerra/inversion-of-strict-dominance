import DominanceInversion.NecessityStrict

/-!
# Section 3.2 and Figure 2: strict dominance is inverted

Section 3.2, Figure 2 and the Conclusion: in a game in which both
agents have a strictly dominant pure strategy, the log-linear flow carries every interior orbit
to the profile of the dominated strategies, the linear flow to the profile of the dominant ones.
Everything is in log-odds coordinates (`v` Agent A's log-odds, `w` Agent B's, `x₁ = σ(v)`,
`y₁ = σ(w)`), and for interior trajectories of eq. (3) in the simplex. The lemmas on the
velocities and on orbits of decoupled fields used here are in `NecessityStrict.lean`; auxiliary
lemmas of this file are in the namespace `DominanceInversion.StrictDominance`.

Contents (numbers as printed in the paper).

* Section 3.2, the two velocity sentences: `sec_3_2_pd_velocity_pos` (`f_C - f_D > 0`
  in a Prisoner's Dilemma) and `sec_3_2_harmony_velocity_neg` (`v̇_Log < 0` everywhere in the
  Harmony game).
* Section 3.2, the orbits: `sec_3_2_pd_log`, `sec_3_2_pd_lin`, `sec_3_2_harmony_log`,
  `sec_3_2_harmony_lin` (every orbit of the phase flows), `sec_3_2_pd_log_simplex`,
  `sec_3_2_pd_lin_simplex`, `sec_3_2_harmony_log_simplex`, `sec_3_2_harmony_lin_simplex` (every
  interior trajectory of eq. (3)).
* Figure 2: `fig_2_log`, `fig_2_lin` for `(R, S, T, P) = (3, 0, 5, 1)`.

Phase flows of both fields exist and are unique for every game (`Game.existsUnique_phaseFlow_log`,
`Game.existsUnique_phaseFlow_lin` in `Flow.lean`), and interior trajectories of eq. (3) on all of
`ℝ` exist from every interior state (`NecessityStrict.exists_isLogSolution`,
`NecessityStrict.exists_isLinSolution`), so the statements about "every orbit" and "every
interior trajectory" are not vacuous.
-/

open Set Filter Topology

namespace DominanceInversion

open NecessityStrict

/-! ## Section 3.2 and Figure 2: the Prisoner's Dilemma and the Harmony game

Section 3.2: "In a Prisoner's Dilemma (`Δ₀ > 0, Δ₁ > 0`), the velocity is a sum of two
positive terms, so `f_C - f_D` is strictly positive everywhere in the interior of the simplex.
[...] Corollary 3.1 places the Harmony game in Set `𝒟`, where `Δ₀ < 0` and `Δ₁ < 0`. Under the
exact scalar velocity `v̇_Log = -Δ₀ ln y₁ - Δ₁ ln y₂`, both logarithmic terms are negative, so
`v̇_Log < 0` everywhere. Hence every interior orbit of the Harmony game [...] converges to mutual
defection: the log-linear flow carries every interior orbit of the Prisoner's Dilemma to mutual
cooperation and every interior orbit of the Harmony game to mutual defection."

Figure 2, for `(R, S, T, P) = (3, 0, 5, 1)` for both agents, Strategy 1 = Cooperate:
"Under linear fitness every interior trajectory converges to mutual defection at `(0, 0)`. Under
log-linear fitness [...] every interior trajectory converges to mutual cooperation at `(1, 1)`."
The Conclusion repeats these claims.

The statements below are for every game in which BOTH agents have `Δ₀, Δ₁ > 0` (both have the
strictly dominant pure Strategy 2, "defect"; this contains every Prisoner's Dilemma
`T > R > P > S` played by both agents), resp. both have `Δ₀, Δ₁ < 0` (Harmony: `R > T`,
`S > P`). They are stated for the phase flows in log-odds coordinates, and for interior
trajectories `(x, y)` of eq. (3) in the simplex, on any set of times containing a half line
`[t₀, ∞)` (for instance all of `ℝ`, or `[0, ∞)` with a one-sided derivative at `0`). -/

namespace StrictDominance

/-- A Prisoner's Dilemma `T > R > P > S` has `Δ₀ > 0`, `Δ₁ > 0` (only `T > R` and `P > S` are
used). -/
lemma pd_deltas_pos (a : Payoffs) (hTR : a.R < a.T) (hPS : a.S < a.P) :
    0 < a.Δ₀ ∧ 0 < a.Δ₁ :=
  ⟨sub_pos.2 hTR, sub_pos.2 hPS⟩

/-- The Harmony game `R > T`, `S > P` has `Δ₀ < 0`, `Δ₁ < 0`. -/
lemma harmony_deltas_neg (a : Payoffs) (hRT : a.T < a.R) (hSP : a.P < a.S) :
    a.Δ₀ < 0 ∧ a.Δ₁ < 0 :=
  ⟨sub_neg.2 hRT, sub_neg.2 hSP⟩

/-- A derivative bounded below by `c > 0` on a set of times containing `[t₀, ∞)` (the derivative
taken within that set) forces divergence to `+∞`. -/
lemma tendsto_atTop_of_hasDerivWithinAt {s : Set ℝ} {t₀ : ℝ} (hs : Ici t₀ ⊆ s)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t) {c : ℝ} (hc : 0 < c)
    (h : ∀ t ∈ s, c ≤ f' t) : Tendsto f atTop atTop := by
  have hmem : ∀ t, t₀ + 1 ≤ t → t ∈ s := fun t ht => hs (show t₀ ≤ t by linarith)
  have hnhds : ∀ t, t₀ + 1 ≤ t → s ∈ 𝓝 t := fun t ht =>
    mem_of_superset (Ioi_mem_nhds (show t₀ < t by linarith)) (Ioi_subset_Ici_self.trans hs)
  exact Asymp.tendsto_atTop_of_deriv_ge (t₁ := t₀ + 1) hc
    (fun t ht => (hf t (hmem t ht)).hasDerivAt (hnhds t ht)) (fun t ht => h t (hmem t ht))

/-- A derivative bounded above by `-c < 0` on a set of times containing `[t₀, ∞)` forces
divergence to `-∞`. -/
lemma tendsto_atBot_of_hasDerivWithinAt {s : Set ℝ} {t₀ : ℝ} (hs : Ici t₀ ⊆ s)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t) {c : ℝ} (hc : 0 < c)
    (h : ∀ t ∈ s, f' t ≤ -c) : Tendsto f atTop atBot := by
  have := tendsto_atTop_of_hasDerivWithinAt hs (f := fun t => -f t) (f' := fun t => -f' t)
    (fun t ht => (hf t ht).neg) hc (fun t ht => by linarith [h t ht])
  exact tendsto_neg_atTop_iff.1 this

/-- From the log-odds `ℓ(x(t)) → ±∞` to the probability `x₁(t) → 1` (resp. `0`) on the simplex. -/
lemma tendsto_val_of_lodds {s : Set ℝ} {t₀ : ℝ} (hs : Ici t₀ ⊆ s) {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t ∈ s, x t ∈ openSimplex (Fin 2)) {p : ℝ} {l : Filter ℝ}
    (hσ : Tendsto Real.sigmoid l (𝓝 p)) (h : Tendsto (fun t => LogOdds.lodds (x t)) atTop l) :
    Tendsto (fun t => x t 0) atTop (𝓝 p) := by
  refine (hσ.comp h).congr' (eventually_atTop.2 ⟨t₀, fun t ht => ?_⟩)
  exact LogOdds.sigmoid_lodds (hx t (hs ht))

end StrictDominance

open StrictDominance

/-- **Section 3.2**: "In a Prisoner's Dilemma (`Δ₀ > 0, Δ₁ > 0`), the velocity is a sum of
two positive terms, so `f_C - f_D` is strictly positive everywhere in the interior of the
simplex." Here `f_C - f_D = f₁ - f₂ = -Δ₀ ln y₁ - Δ₁ ln y₂` for the log-linear fitness eq. (5) of
the agent's matrix `[[R, S], [T, P]]`, at every interior opponent strategy `y`. -/
theorem sec_3_2_pd_velocity_pos (a : Payoffs) (h0 : 0 < a.Δ₀) (h1 : 0 < a.Δ₁)
    {y : Fin 2 → ℝ} (hy : y ∈ openSimplex (Fin 2)) :
    0 < -a.Δ₀ * Real.log (y 0) ∧ 0 < -a.Δ₁ * Real.log (y 1) ∧
      0 < logFit a.toMatrix y 0 - logFit a.toMatrix y 1 := by
  obtain ⟨hy0, hy1, hs⟩ := LogOdds.mem_openSimplex_iff.1 hy
  have l0 : Real.log (y 0) < 0 := Real.log_neg hy0 (by linarith)
  have l1 : Real.log (y 1) < 0 := Real.log_neg hy1 (by linarith)
  have a0 : 0 < -a.Δ₀ * Real.log (y 0) := by nlinarith
  have a1 : 0 < -a.Δ₁ * Real.log (y 1) := by nlinarith
  refine ⟨a0, a1, ?_⟩
  rw [Reduction.logFit_sub]
  linarith

/-- **Section 3.2**: "Corollary 3.1 places the Harmony game in Set `𝒟`, where `Δ₀ < 0`
and `Δ₁ < 0`. Under the exact scalar velocity `v̇_Log = -Δ₀ ln y₁ - Δ₁ ln y₂`, both logarithmic
terms are negative, so `v̇_Log < 0` everywhere." At every interior opponent strategy `y` the two
terms `-Δ₀ ln y₁`, `-Δ₁ ln y₂` are negative and so is `f_C - f_D = f₁ - f₂` for the log-linear
fitness eq. (5); in log-odds coordinates, `v̇_Log(w) < 0` for every `w`. (Only the signs of the
two differentials are used; the Harmony game `R > T`, `S > P` has them, `harmony_deltas_neg`.) -/
theorem sec_3_2_harmony_velocity_neg (a : Payoffs) (h0 : a.Δ₀ < 0) (h1 : a.Δ₁ < 0)
    {y : Fin 2 → ℝ} (hy : y ∈ openSimplex (Fin 2)) :
    -a.Δ₀ * Real.log (y 0) < 0 ∧ -a.Δ₁ * Real.log (y 1) < 0 ∧
      logFit a.toMatrix y 0 - logFit a.toMatrix y 1 < 0 ∧ ∀ w, vLog a.Δ₀ a.Δ₁ w < 0 := by
  obtain ⟨hy0, hy1, hs⟩ := LogOdds.mem_openSimplex_iff.1 hy
  have l0 : Real.log (y 0) < 0 := Real.log_neg hy0 (by linarith)
  have l1 : Real.log (y 1) < 0 := Real.log_neg hy1 (by linarith)
  have a0 : -a.Δ₀ * Real.log (y 0) < 0 := by nlinarith
  have a1 : -a.Δ₁ * Real.log (y 1) < 0 := by nlinarith
  refine ⟨a0, a1, ?_, fun w => ?_⟩
  · rw [Reduction.logFit_sub]
    linarith
  · have := two_log_two_mul_min_pos (neg_pos.2 h0) (neg_pos.2 h1)
    linarith [vLog_le_of_nonpos h0.le h1.le w]

/-! DEVIATION (weaker hypotheses): the paper speaks of "the Prisoner's Dilemma" (`T > R > P > S`
for both agents) and "the Harmony game" (`R > T`, `S > P` for both agents). The theorems below
assume only the signs of the four differentials (`pd_deltas_pos`, `harmony_deltas_neg` show that
the named games satisfy them). The simplex versions assume that the interior trajectory is
defined on a set of times `s ⊇ [t₀, ∞)` (an interior trajectory "converges" only if it is defined
for all large times; trajectories exist on all of `ℝ`, `NecessityStrict.exists_isLogSolution`). -/

/-- **Section 3.2, log-linear flow on the Prisoner's Dilemma branch**: "the log-linear flow
carries every interior orbit of the Prisoner's Dilemma to mutual cooperation". For a game in
which both agents have `Δ₀, Δ₁ > 0`, along every orbit of the log-linear phase flow `v → +∞` and
`w → +∞`, i.e. `x₁ = σ(v) → 1` and `y₁ = σ(w) → 1`, and the forward limit set is the vertex
`(1, 1)`. -/
theorem sec_3_2_pd_log (G : Game) (hA0 : 0 < G.A.Δ₀) (hA1 : 0 < G.A.Δ₁) (hB0 : 0 < G.B.Δ₀)
    (hB1 : 0 < G.B.Δ₁) {φLog : ℝ × ℝ → ℝ → ℝ × ℝ} (hLog : IsPhaseFlow G.fieldLog φLog)
    (z : ℝ × ℝ) :
    Tendsto (fun t => (φLog z t).1) atTop atTop ∧ Tendsto (fun t => (φLog z t).2) atTop atTop ∧
    Tendsto (fun t => Real.sigmoid (φLog z t).1) atTop (𝓝 1) ∧
    Tendsto (fun t => Real.sigmoid (φLog z t).2) atTop (𝓝 1) ∧
    limitSet cemb φLog atTop z = {((⊤ : EReal), (⊤ : EReal))} := by
  have hv : Tendsto (fun t => (φLog z t).1) atTop atTop :=
    tendsto_fst_atTop (a := vLog G.A.Δ₀ G.A.Δ₁) (b := vLog G.B.Δ₀ G.B.Δ₁) hLog
      (two_log_two_mul_min_pos hA0 hA1) (vLog_ge_of_nonneg hA0.le hA1.le) z
  have hw : Tendsto (fun t => (φLog z t).2) atTop atTop :=
    tendsto_snd_atTop (a := vLog G.A.Δ₀ G.A.Δ₁) (b := vLog G.B.Δ₀ G.B.Δ₁) hLog
      (two_log_two_mul_min_pos hB0 hB1) (vLog_ge_of_nonneg hB0.le hB1.le) z
  exact ⟨hv, hw, Real.tendsto_sigmoid_atTop.comp hv, Real.tendsto_sigmoid_atTop.comp hw,
    LimitTransport.limitSet_eq_singleton_cemb (EReal.tendsto_coe_nhds_top_iff.2 hv)
      (EReal.tendsto_coe_nhds_top_iff.2 hw)⟩

/-- **Figure 2 and Conclusion, linear flow on the Prisoner's Dilemma branch**: "Under linear
fitness every interior trajectory converges to mutual defection at `(0, 0)`". For a game in which
both agents have `Δ₀, Δ₁ > 0`, along every orbit of the linear phase flow `v → -∞`, `w → -∞`,
`x₁ → 0`, `y₁ → 0`, and the forward limit set is the vertex `(0, 0)`. -/
theorem sec_3_2_pd_lin (G : Game) (hA0 : 0 < G.A.Δ₀) (hA1 : 0 < G.A.Δ₁) (hB0 : 0 < G.B.Δ₀)
    (hB1 : 0 < G.B.Δ₁) {φLin : ℝ × ℝ → ℝ → ℝ × ℝ} (hLin : IsPhaseFlow G.fieldLin φLin)
    (z : ℝ × ℝ) :
    Tendsto (fun t => (φLin z t).1) atTop atBot ∧ Tendsto (fun t => (φLin z t).2) atTop atBot ∧
    Tendsto (fun t => Real.sigmoid (φLin z t).1) atTop (𝓝 0) ∧
    Tendsto (fun t => Real.sigmoid (φLin z t).2) atTop (𝓝 0) ∧
    limitSet cemb φLin atTop z = {((⊥ : EReal), (⊥ : EReal))} := by
  have hv : Tendsto (fun t => (φLin z t).1) atTop atBot :=
    tendsto_fst_atBot (a := vLin G.A.Δ₀ G.A.Δ₁) (b := vLin G.B.Δ₀ G.B.Δ₁) hLin (lt_min hA0 hA1)
      (vLin_le_neg_min G.A.Δ₀ G.A.Δ₁) z
  have hw : Tendsto (fun t => (φLin z t).2) atTop atBot :=
    tendsto_snd_atBot (a := vLin G.A.Δ₀ G.A.Δ₁) (b := vLin G.B.Δ₀ G.B.Δ₁) hLin (lt_min hB0 hB1)
      (vLin_le_neg_min G.B.Δ₀ G.B.Δ₁) z
  exact ⟨hv, hw, Real.tendsto_sigmoid_atBot.comp hv, Real.tendsto_sigmoid_atBot.comp hw,
    LimitTransport.limitSet_eq_singleton_cemb (EReal.tendsto_coe_nhds_bot_iff.2 hv)
      (EReal.tendsto_coe_nhds_bot_iff.2 hw)⟩

/-- **Section 3.2, log-linear flow on the Harmony branch**: "every interior orbit of the
Harmony game [...] converges to mutual defection". For a game in which both agents have
`Δ₀, Δ₁ < 0`, along every orbit of the log-linear phase flow `v, w → -∞`, `x₁, y₁ → 0`, and the
forward limit set is the vertex `(0, 0)`. -/
theorem sec_3_2_harmony_log (G : Game) (hA0 : G.A.Δ₀ < 0) (hA1 : G.A.Δ₁ < 0)
    (hB0 : G.B.Δ₀ < 0) (hB1 : G.B.Δ₁ < 0) {φLog : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLog : IsPhaseFlow G.fieldLog φLog) (z : ℝ × ℝ) :
    Tendsto (fun t => (φLog z t).1) atTop atBot ∧ Tendsto (fun t => (φLog z t).2) atTop atBot ∧
    Tendsto (fun t => Real.sigmoid (φLog z t).1) atTop (𝓝 0) ∧
    Tendsto (fun t => Real.sigmoid (φLog z t).2) atTop (𝓝 0) ∧
    limitSet cemb φLog atTop z = {((⊥ : EReal), (⊥ : EReal))} := by
  have hv : Tendsto (fun t => (φLog z t).1) atTop atBot :=
    tendsto_fst_atBot (a := vLog G.A.Δ₀ G.A.Δ₁) (b := vLog G.B.Δ₀ G.B.Δ₁) hLog
      (two_log_two_mul_min_pos (neg_pos.2 hA0) (neg_pos.2 hA1)) (vLog_le_of_nonpos hA0.le hA1.le) z
  have hw : Tendsto (fun t => (φLog z t).2) atTop atBot :=
    tendsto_snd_atBot (a := vLog G.A.Δ₀ G.A.Δ₁) (b := vLog G.B.Δ₀ G.B.Δ₁) hLog
      (two_log_two_mul_min_pos (neg_pos.2 hB0) (neg_pos.2 hB1)) (vLog_le_of_nonpos hB0.le hB1.le) z
  exact ⟨hv, hw, Real.tendsto_sigmoid_atBot.comp hv, Real.tendsto_sigmoid_atBot.comp hw,
    LimitTransport.limitSet_eq_singleton_cemb (EReal.tendsto_coe_nhds_bot_iff.2 hv)
      (EReal.tendsto_coe_nhds_bot_iff.2 hw)⟩

/-- **Section 3.2, linear flow on the Harmony branch**: for a game in which both agents have
`Δ₀, Δ₁ < 0`, along every orbit of the linear phase flow `v, w → +∞`, `x₁, y₁ → 1` (mutual
cooperation, the dominant profile), and the forward limit set is the vertex `(1, 1)`. -/
theorem sec_3_2_harmony_lin (G : Game) (hA0 : G.A.Δ₀ < 0) (hA1 : G.A.Δ₁ < 0)
    (hB0 : G.B.Δ₀ < 0) (hB1 : G.B.Δ₁ < 0) {φLin : ℝ × ℝ → ℝ → ℝ × ℝ}
    (hLin : IsPhaseFlow G.fieldLin φLin) (z : ℝ × ℝ) :
    Tendsto (fun t => (φLin z t).1) atTop atTop ∧ Tendsto (fun t => (φLin z t).2) atTop atTop ∧
    Tendsto (fun t => Real.sigmoid (φLin z t).1) atTop (𝓝 1) ∧
    Tendsto (fun t => Real.sigmoid (φLin z t).2) atTop (𝓝 1) ∧
    limitSet cemb φLin atTop z = {((⊤ : EReal), (⊤ : EReal))} := by
  have hv : Tendsto (fun t => (φLin z t).1) atTop atTop :=
    tendsto_fst_atTop (a := vLin G.A.Δ₀ G.A.Δ₁) (b := vLin G.B.Δ₀ G.B.Δ₁) hLin
      (lt_min (neg_pos.2 hA0) (neg_pos.2 hA1)) (min_le_vLin G.A.Δ₀ G.A.Δ₁) z
  have hw : Tendsto (fun t => (φLin z t).2) atTop atTop :=
    tendsto_snd_atTop (a := vLin G.A.Δ₀ G.A.Δ₁) (b := vLin G.B.Δ₀ G.B.Δ₁) hLin
      (lt_min (neg_pos.2 hB0) (neg_pos.2 hB1)) (min_le_vLin G.B.Δ₀ G.B.Δ₁) z
  exact ⟨hv, hw, Real.tendsto_sigmoid_atTop.comp hv, Real.tendsto_sigmoid_atTop.comp hw,
    LimitTransport.limitSet_eq_singleton_cemb (EReal.tendsto_coe_nhds_top_iff.2 hv)
      (EReal.tendsto_coe_nhds_top_iff.2 hw)⟩

/-- **Section 3.2, in the simplex**: for a game in which both agents have `Δ₀, Δ₁ > 0`,
every interior trajectory `(x, y)` of the log-linear dynamics (eq. (3) with fitness eq. (5)),
defined on a set of times containing `[t₀, ∞)`, converges to mutual cooperation:
`x₁(t) → 1` and `y₁(t) → 1`. -/
theorem sec_3_2_pd_log_simplex (G : Game) (hA0 : 0 < G.A.Δ₀) (hA1 : 0 < G.A.Δ₁)
    (hB0 : 0 < G.B.Δ₀) (hB1 : 0 < G.B.Δ₁) {s : Set ℝ} {t₀ : ℝ} (hs : Ici t₀ ⊆ s)
    {x y : ℝ → Fin 2 → ℝ} (hxy : IsLogSolution G.A.toMatrix G.B.toMatrix s x y) :
    Tendsto (fun t => x t 0) atTop (𝓝 1) ∧ Tendsto (fun t => y t 0) atTop (𝓝 1) := by
  obtain ⟨hint, hder⟩ := (Reduction.isLogSolution_iff G s x y).1 hxy
  exact ⟨tendsto_val_of_lodds hs (fun t ht => (hint t ht).1) Real.tendsto_sigmoid_atTop
      (tendsto_atTop_of_hasDerivWithinAt hs (fun t ht => (hder t ht).1)
        (two_log_two_mul_min_pos hA0 hA1) (fun _ _ => vLog_ge_of_nonneg hA0.le hA1.le _)),
    tendsto_val_of_lodds hs (fun t ht => (hint t ht).2) Real.tendsto_sigmoid_atTop
      (tendsto_atTop_of_hasDerivWithinAt hs (fun t ht => (hder t ht).2)
        (two_log_two_mul_min_pos hB0 hB1) (fun _ _ => vLog_ge_of_nonneg hB0.le hB1.le _))⟩

/-- **Figure 2 and Conclusion, in the simplex**: for a game in which both agents have
`Δ₀, Δ₁ > 0`, every interior trajectory of the linear replicator dynamics (eq. (3) with fitness
eq. (4)), defined on a set of times containing `[t₀, ∞)`, converges to mutual defection:
`x₁(t) → 0` and `y₁(t) → 0`. -/
theorem sec_3_2_pd_lin_simplex (G : Game) (hA0 : 0 < G.A.Δ₀) (hA1 : 0 < G.A.Δ₁)
    (hB0 : 0 < G.B.Δ₀) (hB1 : 0 < G.B.Δ₁) {s : Set ℝ} {t₀ : ℝ} (hs : Ici t₀ ⊆ s)
    {x y : ℝ → Fin 2 → ℝ} (hxy : IsLinSolution G.A.toMatrix G.B.toMatrix s x y) :
    Tendsto (fun t => x t 0) atTop (𝓝 0) ∧ Tendsto (fun t => y t 0) atTop (𝓝 0) := by
  obtain ⟨hint, hder⟩ := (Reduction.isLinSolution_iff G s x y).1 hxy
  exact ⟨tendsto_val_of_lodds hs (fun t ht => (hint t ht).1) Real.tendsto_sigmoid_atBot
      (tendsto_atBot_of_hasDerivWithinAt hs (fun t ht => (hder t ht).1) (lt_min hA0 hA1)
        (fun _ _ => vLin_le_neg_min _ _ _)),
    tendsto_val_of_lodds hs (fun t ht => (hint t ht).2) Real.tendsto_sigmoid_atBot
      (tendsto_atBot_of_hasDerivWithinAt hs (fun t ht => (hder t ht).2) (lt_min hB0 hB1)
        (fun _ _ => vLin_le_neg_min _ _ _))⟩

/-- **Section 3.2, in the simplex**: for a game in which both agents have `Δ₀, Δ₁ < 0`
(Harmony), every interior trajectory of the log-linear dynamics converges to mutual defection:
`x₁(t) → 0` and `y₁(t) → 0`. -/
theorem sec_3_2_harmony_log_simplex (G : Game) (hA0 : G.A.Δ₀ < 0) (hA1 : G.A.Δ₁ < 0)
    (hB0 : G.B.Δ₀ < 0) (hB1 : G.B.Δ₁ < 0) {s : Set ℝ} {t₀ : ℝ} (hs : Ici t₀ ⊆ s)
    {x y : ℝ → Fin 2 → ℝ} (hxy : IsLogSolution G.A.toMatrix G.B.toMatrix s x y) :
    Tendsto (fun t => x t 0) atTop (𝓝 0) ∧ Tendsto (fun t => y t 0) atTop (𝓝 0) := by
  obtain ⟨hint, hder⟩ := (Reduction.isLogSolution_iff G s x y).1 hxy
  exact ⟨tendsto_val_of_lodds hs (fun t ht => (hint t ht).1) Real.tendsto_sigmoid_atBot
      (tendsto_atBot_of_hasDerivWithinAt hs (fun t ht => (hder t ht).1)
        (two_log_two_mul_min_pos (neg_pos.2 hA0) (neg_pos.2 hA1))
        (fun _ _ => vLog_le_of_nonpos hA0.le hA1.le _)),
    tendsto_val_of_lodds hs (fun t ht => (hint t ht).2) Real.tendsto_sigmoid_atBot
      (tendsto_atBot_of_hasDerivWithinAt hs (fun t ht => (hder t ht).2)
        (two_log_two_mul_min_pos (neg_pos.2 hB0) (neg_pos.2 hB1))
        (fun _ _ => vLog_le_of_nonpos hB0.le hB1.le _))⟩

/-- **Section 3.2, in the simplex**: for a game in which both agents have `Δ₀, Δ₁ < 0` (Harmony),
every interior trajectory of the linear replicator dynamics converges to mutual cooperation:
`x₁(t) → 1` and `y₁(t) → 1`. -/
theorem sec_3_2_harmony_lin_simplex (G : Game) (hA0 : G.A.Δ₀ < 0) (hA1 : G.A.Δ₁ < 0)
    (hB0 : G.B.Δ₀ < 0) (hB1 : G.B.Δ₁ < 0) {s : Set ℝ} {t₀ : ℝ} (hs : Ici t₀ ⊆ s)
    {x y : ℝ → Fin 2 → ℝ} (hxy : IsLinSolution G.A.toMatrix G.B.toMatrix s x y) :
    Tendsto (fun t => x t 0) atTop (𝓝 1) ∧ Tendsto (fun t => y t 0) atTop (𝓝 1) := by
  obtain ⟨hint, hder⟩ := (Reduction.isLinSolution_iff G s x y).1 hxy
  exact ⟨tendsto_val_of_lodds hs (fun t ht => (hint t ht).1) Real.tendsto_sigmoid_atTop
      (tendsto_atTop_of_hasDerivWithinAt hs (fun t ht => (hder t ht).1)
        (lt_min (neg_pos.2 hA0) (neg_pos.2 hA1)) (fun _ _ => min_le_vLin _ _ _)),
    tendsto_val_of_lodds hs (fun t ht => (hint t ht).2) Real.tendsto_sigmoid_atTop
      (tendsto_atTop_of_hasDerivWithinAt hs (fun t ht => (hder t ht).2)
        (lt_min (neg_pos.2 hB0) (neg_pos.2 hB1)) (fun _ _ => min_le_vLin _ _ _))⟩

namespace StrictDominance

/-- The Prisoner's Dilemma of Figure 2: `(R, S, T, P) = (3, 0, 5, 1)` for both agents. -/
def pdFig2 : Game := ⟨⟨3, 0, 5, 1⟩, ⟨3, 0, 5, 1⟩⟩

lemma pdFig2_deltas :
    pdFig2.A.Δ₀ = 2 ∧ pdFig2.A.Δ₁ = 1 ∧ pdFig2.B.Δ₀ = 2 ∧ pdFig2.B.Δ₁ = 1 := by
  simp only [pdFig2, Payoffs.Δ₀, Payoffs.Δ₁]; norm_num

end StrictDominance

/-- **Figure 2**, log-linear panel: for the Prisoner's Dilemma `(R, S, T, P) = (3, 0, 5, 1)`
for both agents, "Under log-linear fitness [...] every interior trajectory converges to mutual
cooperation at `(1, 1)`" (for trajectories defined on a set of times containing `[t₀, ∞)`). -/
theorem fig_2_log {s : Set ℝ} {t₀ : ℝ} (hs : Ici t₀ ⊆ s) {x y : ℝ → Fin 2 → ℝ}
    (hxy : IsLogSolution pdFig2.A.toMatrix pdFig2.B.toMatrix s x y) :
    Tendsto (fun t => x t 0) atTop (𝓝 1) ∧ Tendsto (fun t => y t 0) atTop (𝓝 1) := by
  obtain ⟨e0, e1, e2, e3⟩ := pdFig2_deltas
  exact sec_3_2_pd_log_simplex pdFig2 (by rw [e0]; norm_num) (by rw [e1]; norm_num)
    (by rw [e2]; norm_num) (by rw [e3]; norm_num) hs hxy

/-- **Figure 2**, linear panel: for the Prisoner's Dilemma `(R, S, T, P) = (3, 0, 5, 1)`
for both agents, "Under linear fitness every interior trajectory converges to mutual defection at
`(0, 0)`" (for trajectories defined on a set of times containing `[t₀, ∞)`). -/
theorem fig_2_lin {s : Set ℝ} {t₀ : ℝ} (hs : Ici t₀ ⊆ s) {x y : ℝ → Fin 2 → ℝ}
    (hxy : IsLinSolution pdFig2.A.toMatrix pdFig2.B.toMatrix s x y) :
    Tendsto (fun t => x t 0) atTop (𝓝 0) ∧ Tendsto (fun t => y t 0) atTop (𝓝 0) := by
  obtain ⟨e0, e1, e2, e3⟩ := pdFig2_deltas
  exact sec_3_2_pd_lin_simplex pdFig2 (by rw [e0]; norm_num) (by rw [e1]; norm_num)
    (by rw [e2]; norm_num) (by rw [e3]; norm_num) hs hxy

end DominanceInversion

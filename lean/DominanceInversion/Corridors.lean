import DominanceInversion.Defs
import DominanceInversion.Softplus
import DominanceInversion.Asymptotics
import DominanceInversion.Flow
import DominanceInversion.LimitTransport

/-!
# Limit corridors (Appendix A, Part I)

Appendix A, Part I, of the paper proves the necessity half of Theorem 3.1. After relabelling
(see `Symmetry.lean`) the agent satisfying `𝒫_A` has `v̇_Log > 0 > v̇_Lin` on all of `𝓜`, with
`Δ₀ᴬ, Δ₁ᴬ > 0` (main branch) or `Δ₀ᴬ = 0 < Δ₁ᴬ` (half-degenerate branch). Both are covered by the
hypotheses `0 ≤ Δ₀ᴬ`, `0 < Δ₁ᴬ` used throughout this file. In log-odds coordinates
`x₁ = σ(v)`, `y₁ = σ(w)` the two fields are
`v̇_Log = Δ₀ᴬ splus(-w) + Δ₁ᴬ splus(w) ≥ Δ₁ᴬ splus(w) > 0` (`vLog_eq_splus`) and
`v̇_Lin = -Δ₀ᴬ y₁ - Δ₁ᴬ y₂ ≤ -Δ₁ᴬ y₂ < 0`, with `y₂ = σ(-w)`.

The paragraph "Limit corridors" states:

"Along every log-linear orbit `v` is increasing, so either `v → +∞` and the forward limit points
lie on `F₁`, or `v` converges (the orbit *stalls*), and then `y₁(t) → 0`: the forward limit points
lie on `G₀`. [...] Thus `T⁺(z, φ_Log) ⊆ F₁ ∪ G₀`, and in particular every limit point is a
boundary point, so Lemma A.1(ii) applies to it. Symmetrically, linear orbits stall only towards
`y₁ → 1`, so `T⁺(h(z), φ_Lin) ⊆ F₀ ∪ G₁`, a closed set that does not contain the vertex `(1, 0)`.
Because `v` decreases along linear orbits, we also have `T⁺(h(z), φ_Lin) ⊆ {x₁ ≤ x₁(h(z))}` and
`T⁻(h(z), φ_Lin) ⊆ {x₁ ≥ x₁(h(z))}`: no forward linear limit point lies on `F₁`, and no backward
one on `F₀`."

Contents (faces `faceF1 = {v = +∞}`, `faceF0`, `faceG1`, `faceG0` of `LimitTransport.lean`; the
vertex `(1, 0)` is `(⊤, ⊥)`).

* The stalling argument, in a general one-variable form: `Corridors.tendsto_atBot_of_stall`
  (Barbalat type: if `v' ≥ g(w)` with `g` monotone and positive, `w'` bounded and `v` converges,
  then `w → -∞`), with `Corridors.add_mul_le_of_le_deriv_Icc`.
* Signs of the velocities: `Corridors.mul_splus_le_vLog`, `Corridors.vLog_pos`,
  `Corridors.vLin_le_neg`, `Corridors.vLin_neg`; monotonicity along orbits:
  `Corridors.log_fst_strictMono`, `Corridors.lin_fst_strictAnti`.
* Log-linear corridor: `corridor_log_stall` ("if `v` converges then `y₁(t) → 0`"),
  `corridor_log_dichotomy`, `corridor_log` (`T⁺(z, φ_Log) ⊆ F₁ ∪ G₀`),
  `corridor_log_boundary` ("every limit point is a boundary point"), `corridor_log_stall_limitSet`
  (the limit set of a stalling orbit is the single point `(v̄, -∞)`); `isClosed_corridor_log`,
  `bot_top_not_mem_corridor_log` (for the reverse direction of Definition 3.1).
* Linear corridor: `corridor_lin_stall` ("linear orbits stall only towards `y₁ → 1`"),
  `corridor_lin_dichotomy`, `corridor_lin` (`T⁺(z, φ_Lin) ⊆ F₀ ∪ G₁`), `isClosed_corridor_lin`,
  `top_bot_not_mem_corridor_lin` ("a closed set that does not contain the vertex `(1, 0)`").
* The bounds by `x₁(z)`: `corridor_lin_fwd` (`T⁺(z, φ_Lin) ⊆ {x₁ ≤ x₁(z)}`), `corridor_lin_bwd`
  (`T⁻(z, φ_Lin) ⊆ {x₁ ≥ x₁(z)}`), `corridor_lin_fwd_not_mem_faceF1`,
  `corridor_lin_bwd_not_mem_faceF0`, and the same with the roles of the two flows exchanged
  (used for the reverse direction of Definition 3.1 in `NecessityHalf.lean`): `corridor_log_fwd`,
  `corridor_log_bwd`, `corridor_log_fwd_not_mem_faceF0`, `corridor_log_bwd_not_mem_faceF1`.

The paper's argument for the stalling case counts excursions of `y₁` above `ε`. The proof here is
shorter: on the tail of a stalling orbit `v` stays in a compact interval, so `|ẇ|` is bounded and
`w` is Lipschitz in `t`; if `w(t) ≥ b` for arbitrarily large `t`, then `w ≥ b - M` on `[t, t + 1]`
and `v(t + 1) - v(t) ≥ Δ₁ᴬ splus(b - M) > 0` for arbitrarily large `t`, contradicting the
convergence of `v`. Both routes use the same two bounds as the paper.

`x₁ = σ(v)` is strictly increasing in `v`, so `{x₁ ≤ x₁(z)}` is `{v ≤ z.1}` in `[-∞, ∞]²`. Here a
statement about `T^±(h(z), φ_Lin)` is stated for an arbitrary point `z` of `ℝ²` (as `h(z)`
is one). The statements are about every phase flow of the two fields; for every game these flows
exist and are unique (`Game.existsUnique_phaseFlow_log`, `Game.existsUnique_phaseFlow_lin` in
`Flow.lean`).
-/

open Set Filter Topology

namespace DominanceInversion

namespace Corridors

/-! ## One-variable lemmas -/

/-- A derivative bounded below by `c` on `[a, b]` gives `f a + c (b - a) ≤ f b`. -/
lemma add_mul_le_of_le_deriv_Icc {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hd : ∀ t ∈ Icc a b, c ≤ f' t) :
    f a + c * (b - a) ≤ f b := by
  have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b) (f := f)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (C := c) (fun t ht => by
      rw [(hf t (interior_subset ht)).deriv]
      exact hd t (interior_subset ht))
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  linarith

/-- **The stalling argument** of "Limit corridors" (Appendix A, Part I), in one-variable
form. Suppose that from time `t₀` on `v' ≥ g(w)` with `g` monotone and everywhere positive
("`v̇_Log` is bounded below by a positive constant wherever `y₁ ≥ ε`"), that `|w'| ≤ M` ("the
opponent's velocity is bounded along the tail"), and that `v` converges. Then `w → -∞`.

(A shorter route than the excursion count of the paper: if `w(t) > b` for arbitrarily large `t`,
then `w ≥ b - M` on `[t, t + 1]`, so `v(t + 1) - v(t) ≥ g(b - M) > 0` for arbitrarily large `t`,
whereas `v(t + 1) - v(t) → 0`.) -/
theorem tendsto_atBot_of_stall {v w v' w' g : ℝ → ℝ} {t₀ L M : ℝ} (hg : Monotone g)
    (hgpos : ∀ x, 0 < g x) (hv : ∀ t, t₀ ≤ t → HasDerivAt v (v' t) t)
    (hw : ∀ t, t₀ ≤ t → HasDerivAt w (w' t) t) (hgv : ∀ t, t₀ ≤ t → g (w t) ≤ v' t)
    (hM : ∀ t, t₀ ≤ t → |w' t| ≤ M) (hL : Tendsto v atTop (𝓝 L)) :
    Tendsto w atTop atBot := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t₀ le_rfl)
  rw [tendsto_atBot]
  by_contra hcon
  obtain ⟨b, hb⟩ := not_forall.1 hcon
  have hfreq : ∃ᶠ t in atTop, b < w t :=
    (Filter.not_eventually.1 hb).mono fun t ht => lt_of_not_ge ht
  have hη0 : 0 < g (b - M) := hgpos _
  have hdiff : Tendsto (fun t => v (t + 1) - v t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => v (t + 1)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
    simpa using h1.sub hL
  have hev : ∀ᶠ t in atTop, v (t + 1) - v t < g (b - M) ∧ t₀ ≤ t :=
    (hdiff.eventually (gt_mem_nhds hη0)).and (eventually_ge_atTop t₀)
  obtain ⟨t, hbt, hlt, ht₀⟩ := (hfreq.and_eventually hev).exists
  -- on `[t, t + 1]`, `w ≥ b - M`, hence `v' ≥ g(b - M)`
  have hwlow : ∀ s ∈ Icc t (t + 1), b - M ≤ w s := by
    intro s hs
    have h := Asymp.add_mul_le_of_le_deriv (f := w) (f' := w') (a := t) (c := -M)
      (fun u hu => hw u (ht₀.trans hu)) (fun u hu => by
        have h1 := hM u (ht₀.trans hu)
        have h2 := neg_abs_le (w' u)
        linarith) s hs.1
    have h3 : M * (s - t) ≤ M := by nlinarith [hs.1, hs.2]
    linarith
  have hinc := add_mul_le_of_le_deriv_Icc (f := v) (f' := v') (c := g (b - M))
    (by linarith : t ≤ t + 1) (fun s hs => hv s (ht₀.trans hs.1))
    (fun s hs => (hg (hwlow s hs)).trans (hgv s (ht₀.trans hs.1)))
  linarith

/-! ## Signs of the two velocities of Agent A -/

/-- `Δ₁ splus(w) ≤ v̇_Log` when `Δ₀ ≥ 0`. -/
lemma mul_splus_le_vLog {Δ₀ Δ₁ : ℝ} (h0 : 0 ≤ Δ₀) (w : ℝ) : Δ₁ * splus w ≤ vLog Δ₀ Δ₁ w := by
  rw [vLog_eq_splus]
  have := mul_nonneg h0 (splus_pos (-w)).le
  linarith

/-- `v̇_Log > 0` when `Δ₀ ≥ 0 < Δ₁`. -/
lemma vLog_pos {Δ₀ Δ₁ : ℝ} (h0 : 0 ≤ Δ₀) (h1 : 0 < Δ₁) (w : ℝ) : 0 < vLog Δ₀ Δ₁ w :=
  (mul_pos h1 (splus_pos w)).trans_le (mul_splus_le_vLog h0 w)

/-- `v̇_Lin ≤ -Δ₁ y₂ = -Δ₁ σ(-w)` when `Δ₀ ≥ 0`. -/
lemma vLin_le_neg {Δ₀ Δ₁ : ℝ} (h0 : 0 ≤ Δ₀) (w : ℝ) :
    vLin Δ₀ Δ₁ w ≤ -(Δ₁ * Real.sigmoid (-w)) := by
  unfold vLin
  rw [Real.sigmoid_neg]
  have := mul_nonneg h0 (Real.sigmoid_pos w).le
  linarith

/-- `v̇_Lin < 0` when `Δ₀ ≥ 0 < Δ₁`. -/
lemma vLin_neg {Δ₀ Δ₁ : ℝ} (h0 : 0 ≤ Δ₀) (h1 : 0 < Δ₁) (w : ℝ) : vLin Δ₀ Δ₁ w < 0 := by
  have h2 := vLin_le_neg (Δ₁ := Δ₁) h0 w
  have h3 := mul_pos h1 (Real.sigmoid_pos (-w))
  linarith

/-- "Along every log-linear orbit `v` is increasing." -/
lemma log_fst_strictMono {G : Game} (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    StrictMono (fun t => (φ z t).1) :=
  strictMono_of_deriv_pos fun t => by
    rw [(hφ.hasDerivAt_fst z t).deriv]
    exact vLog_pos h0 h1 _

/-- "`v` decreases along linear orbits." -/
lemma lin_fst_strictAnti {G : Game} (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) :
    StrictAnti (fun t => (φ z t).1) :=
  strictAnti_of_deriv_neg fun t => by
    rw [(hφ.hasDerivAt_fst z t).deriv]
    exact vLin_neg h0 h1 _

end Corridors

open Corridors

/-! ## The log-linear corridor -/

/-- **Limit corridors, the stalling case** (Appendix A, Part I): "or `v` converges (the
orbit *stalls*), and then `y₁(t) → 0`". Along a log-linear orbit on which `v(t)` converges to a
finite limit as `t → +∞`, `w(t) → -∞` (that is, `y₁ = σ(w) → 0`). Stated for `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`,
which covers both the main branch and the half-degenerate branch `Δ₀ᴬ = 0 < Δ₁ᴬ`. -/
theorem corridor_log_stall (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) {L : ℝ}
    (hL : Tendsto (fun t => (φ z t).1) atTop (𝓝 L)) :
    Tendsto (fun t => (φ z t).2) atTop atBot := by
  have hmono := log_fst_strictMono h0 h1 hφ z
  have hle : ∀ t, (φ z t).1 ≤ L := fun t => hmono.monotone.ge_of_tendsto hL t
  refine tendsto_atBot_of_stall (g := fun x => G.A.Δ₁ * splus x) (t₀ := 0) (L := L)
    (M := (|G.B.Δ₀| + |G.B.Δ₁|) * (max |z.1| |L| + Real.log 2))
    (fun x y hxy => mul_le_mul_of_nonneg_left (splus_strictMono.monotone hxy) h1.le)
    (fun x => mul_pos h1 (splus_pos x)) (fun t _ => hφ.hasDerivAt_fst z t)
    (fun t _ => hφ.hasDerivAt_snd z t) (fun t _ => mul_splus_le_vLog h0 _) ?_ hL
  intro t ht
  have hv0 : z.1 ≤ (φ z t).1 := by
    have := hmono.monotone ht
    simpa [(hφ z).1] using this
  refine (abs_vLog_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : |(φ z t).1| ≤ max |z.1| |L| := abs_le_max_abs_abs hv0 (hle t)
  linarith

/-- **Limit corridors** (Appendix A, Part I): "Along every log-linear orbit `v` is
increasing, so either `v → +∞` [...] or `v` converges (the orbit *stalls*), and then
`y₁(t) → 0`". The stall value exceeds the initial one: `v̄ > v(z)`. -/
theorem corridor_log_dichotomy (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    Tendsto (fun t => (φ z t).1) atTop atTop ∨
      ∃ L : ℝ, z.1 < L ∧ Tendsto (fun t => (φ z t).1) atTop (𝓝 L) ∧
        Tendsto (fun t => (φ z t).2) atTop atBot := by
  have hmono := log_fst_strictMono h0 h1 hφ z
  rcases Asymp.extLimit_of_monotoneOn (hmono.monotone.monotoneOn (Ici 0)) with ⟨L, hL⟩ | h
  · refine Or.inr ⟨L, ?_, hL, corridor_log_stall G h0 h1 hφ z hL⟩
    have h01 : (φ z 0).1 < (φ z 1).1 := hmono zero_lt_one
    have h1L := hmono.monotone.ge_of_tendsto hL 1
    rw [(hφ z).1] at h01
    exact h01.trans_le h1L
  · exact Or.inl h

/-- **Limit corridors** (Appendix A, Part I): "Thus `T⁺(z, φ_Log) ⊆ F₁ ∪ G₀`". For
`Δ₀ᴬ ≥ 0 < Δ₁ᴬ` (both the main branch and the half-degenerate branch). -/
theorem corridor_log (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    limitSet cemb φ atTop z ⊆ faceF1 ∪ faceG0 := by
  rcases corridor_log_dichotomy G h0 h1 hφ z with h | ⟨L, -, -, hw⟩
  · exact (LimitTransport.limitSet_subset_faceF1 h).trans subset_union_left
  · exact (LimitTransport.limitSet_subset_faceG0 hw).trans subset_union_right

/-- **Limit corridors** (Appendix A, Part I): "and in particular every limit point is a
boundary point, so Lemma A.1(ii) applies to it". -/
theorem corridor_log_boundary (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    limitSet cemb φ atTop z ⊆ (range cemb)ᶜ :=
  (corridor_log G h0 h1 hφ z).trans
    (union_subset LimitTransport.faceF1_subset_boundary LimitTransport.faceG0_subset_boundary)

/-- A stalling log-linear orbit (`v → v̄ ∈ ℝ`) has the single forward limit point `(v̄, -∞)`, the
paper's "stall point" `(σ(v̄), 0) ∈ G₀`. -/
theorem corridor_log_stall_limitSet (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) {L : ℝ}
    (hL : Tendsto (fun t => (φ z t).1) atTop (𝓝 L)) :
    limitSet cemb φ atTop z = {((L : EReal), ⊥)} :=
  LimitTransport.limitSet_eq_singleton_cemb (EReal.tendsto_coe.2 hL)
    (EReal.tendsto_coe_nhds_bot_iff.2 (corridor_log_stall G h0 h1 hφ z hL))

/-- `F₁ ∪ G₀` is closed (used for the reverse direction of Definition 3.1). -/
theorem isClosed_corridor_log : IsClosed (faceF1 ∪ faceG0) :=
  LimitTransport.isClosed_faceF1.union LimitTransport.isClosed_faceG0

/-- The vertex `(x₁, y₁) = (0, 1)`, that is `(-∞, +∞)`, is not in `F₁ ∪ G₀`. -/
theorem bot_top_not_mem_corridor_log : ((⊥ : EReal), (⊤ : EReal)) ∉ faceF1 ∪ faceG0 := by
  simp [faceF1, faceG0]

/-! ## The linear corridor -/

/-- **Limit corridors** (Appendix A, Part I): "Symmetrically, linear orbits stall only
towards `y₁ → 1`". Along a linear orbit on which `v(t)` converges to a finite limit as
`t → +∞`, `w(t) → +∞`. For `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem corridor_lin_stall (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) {L : ℝ}
    (hL : Tendsto (fun t => (φ z t).1) atTop (𝓝 L)) :
    Tendsto (fun t => (φ z t).2) atTop atTop := by
  have h := tendsto_atBot_of_stall (v := fun t => -(φ z t).1) (w := fun t => -(φ z t).2)
    (v' := fun t => -vLin G.A.Δ₀ G.A.Δ₁ (φ z t).2)
    (w' := fun t => -vLin G.B.Δ₀ G.B.Δ₁ (φ z t).1)
    (g := fun x => G.A.Δ₁ * Real.sigmoid x) (t₀ := 0) (L := -L)
    (M := max |G.B.Δ₀| |G.B.Δ₁|)
    (fun x y hxy => mul_le_mul_of_nonneg_left (Real.sigmoid_monotone hxy) h1.le)
    (fun x => mul_pos h1 (Real.sigmoid_pos x)) (fun t _ => (hφ.hasDerivAt_fst z t).neg)
    (fun t _ => (hφ.hasDerivAt_snd z t).neg)
    (fun t _ => by
      have := vLin_le_neg (Δ₁ := G.A.Δ₁) h0 ((φ z t).2)
      linarith)
    (fun t _ => by
      simp only [abs_neg]
      exact abs_vLin_le _ _ _) hL.neg
  exact tendsto_neg_atBot_iff.mp h

/-- **Limit corridors** for the linear flow: either `v → -∞`, or `v` converges (to a value below
the initial one) and `y₁(t) → 1`. -/
theorem corridor_lin_dichotomy (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) :
    Tendsto (fun t => (φ z t).1) atTop atBot ∨
      ∃ L : ℝ, L < z.1 ∧ Tendsto (fun t => (φ z t).1) atTop (𝓝 L) ∧
        Tendsto (fun t => (φ z t).2) atTop atTop := by
  have hanti := lin_fst_strictAnti h0 h1 hφ z
  rcases Asymp.extLimit_of_antitoneOn (hanti.antitone.antitoneOn (Ici 0)) with ⟨L, hL⟩ | h
  · refine Or.inr ⟨L, ?_, hL, corridor_lin_stall G h0 h1 hφ z hL⟩
    have h01 : (φ z 1).1 < (φ z 0).1 := hanti zero_lt_one
    have h1L := hanti.antitone.le_of_tendsto hL 1
    rw [(hφ z).1] at h01
    exact h1L.trans_lt h01
  · exact Or.inl h

/-- **Limit corridors** (Appendix A, Part I): "`T⁺(h(z), φ_Lin) ⊆ F₀ ∪ G₁`", for every
point of `ℝ²` (in particular for `h(z)`). For `Δ₀ᴬ ≥ 0 < Δ₁ᴬ`. -/
theorem corridor_lin (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) :
    limitSet cemb φ atTop z ⊆ faceF0 ∪ faceG1 := by
  rcases corridor_lin_dichotomy G h0 h1 hφ z with h | ⟨L, -, -, hw⟩
  · exact (LimitTransport.limitSet_subset_faceF0 h).trans subset_union_left
  · exact (LimitTransport.limitSet_subset_faceG1 hw).trans subset_union_right

/-- "`F₀ ∪ G₁`, a closed set". -/
theorem isClosed_corridor_lin : IsClosed (faceF0 ∪ faceG1) :=
  LimitTransport.isClosed_faceF0.union LimitTransport.isClosed_faceG1

/-- "`F₀ ∪ G₁`, a closed set that does not contain the vertex `(1, 0)`": in log-odds
coordinates the vertex `(x₁, y₁) = (1, 0)` is `(+∞, -∞)`. -/
theorem top_bot_not_mem_corridor_lin : ((⊤ : EReal), (⊥ : EReal)) ∉ faceF0 ∪ faceG1 := by
  simp [faceF0, faceG1]

/-! ## The bounds by the initial point -/

/-- **Limit corridors** (Appendix A, Part I): "Because `v` decreases along linear orbits,
we also have `T⁺(h(z), φ_Lin) ⊆ {x₁ ≤ x₁(h(z))}`". Here for an arbitrary initial point `z`, in
log-odds coordinates (`x₁ = σ(v)` is increasing in `v`). -/
theorem corridor_lin_fwd (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) :
    ∀ p ∈ limitSet cemb φ atTop z, p.1 ≤ (z.1 : EReal) :=
  LimitTransport.limitSet_fst_le (eventually_atTop.2 ⟨0, fun t ht => by
    have := (lin_fst_strictAnti h0 h1 hφ z).antitone ht
    simpa [(hφ z).1] using this⟩)

/-- **Limit corridors** (Appendix A, Part I): "and `T⁻(h(z), φ_Lin) ⊆ {x₁ ≥ x₁(h(z))}`".
-/
theorem corridor_lin_bwd (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) :
    ∀ p ∈ limitSet cemb φ atBot z, (z.1 : EReal) ≤ p.1 :=
  LimitTransport.limitSet_le_fst (eventually_atBot.2 ⟨0, fun t ht => by
    have := (lin_fst_strictAnti h0 h1 hφ z).antitone ht
    simpa [(hφ z).1] using this⟩)

/-- "no forward linear limit point lies on `F₁`". -/
theorem corridor_lin_fwd_not_mem_faceF1 (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) :
    ∀ p ∈ limitSet cemb φ atTop z, p ∉ faceF1 := by
  intro p hp hF
  have h := corridor_lin_fwd G h0 h1 hφ z p hp
  rw [show p.1 = ⊤ from hF] at h
  exact absurd h (not_le.2 (EReal.coe_lt_top _))

/-- "and no backward one on `F₀`". -/
theorem corridor_lin_bwd_not_mem_faceF0 (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLin φ) (z : ℝ × ℝ) :
    ∀ p ∈ limitSet cemb φ atBot z, p ∉ faceF0 := by
  intro p hp hF
  have h := corridor_lin_bwd G h0 h1 hφ z p hp
  rw [show p.1 = ⊥ from hF] at h
  exact absurd h (not_le.2 (EReal.bot_lt_coe _))

/-- The log-linear counterpart of `corridor_lin_fwd` (not printed; used for the reverse
direction of Definition 3.1): `v` increases along log-linear orbits, so
`T⁺(z, φ_Log) ⊆ {x₁ ≥ x₁(z)}`. -/
theorem corridor_log_fwd (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    ∀ p ∈ limitSet cemb φ atTop z, (z.1 : EReal) ≤ p.1 :=
  LimitTransport.limitSet_le_fst (eventually_atTop.2 ⟨0, fun t ht => by
    have := (log_fst_strictMono h0 h1 hφ z).monotone ht
    simpa [(hφ z).1] using this⟩)

/-- The log-linear counterpart of `corridor_lin_bwd`: `T⁻(z, φ_Log) ⊆ {x₁ ≤ x₁(z)}`. -/
theorem corridor_log_bwd (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    ∀ p ∈ limitSet cemb φ atBot z, p.1 ≤ (z.1 : EReal) :=
  LimitTransport.limitSet_fst_le (eventually_atBot.2 ⟨0, fun t ht => by
    have := (log_fst_strictMono h0 h1 hφ z).monotone ht
    simpa [(hφ z).1] using this⟩)

/-- No forward log-linear limit point lies on `F₀`. -/
theorem corridor_log_fwd_not_mem_faceF0 (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    ∀ p ∈ limitSet cemb φ atTop z, p ∉ faceF0 := by
  intro p hp hF
  have h := corridor_log_fwd G h0 h1 hφ z p hp
  rw [show p.1 = ⊥ from hF] at h
  exact absurd h (not_le.2 (EReal.bot_lt_coe _))

/-- No backward log-linear limit point lies on `F₁`. -/
theorem corridor_log_bwd_not_mem_faceF1 (G : Game) (h0 : 0 ≤ G.A.Δ₀) (h1 : 0 < G.A.Δ₁)
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} (hφ : IsPhaseFlow G.fieldLog φ) (z : ℝ × ℝ) :
    ∀ p ∈ limitSet cemb φ atBot z, p ∉ faceF1 := by
  intro p hp hF
  have h := corridor_log_bwd G h0 h1 hφ z p hp
  rw [show p.1 = ⊤ from hF] at h
  exact absurd h (not_le.2 (EReal.coe_lt_top _))

end DominanceInversion

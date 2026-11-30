import Mathlib

/-!
# Autonomous ODEs: uniqueness, local existence, continuation, maximal and global solutions

Adapted from `RiskDominance/ODE.lean` of the formalisation of *Selection against risk dominance*
(commit `a74037b`, MIT licence, same author). Only the namespace and the header comments are
changed.

General theory for an autonomous equation `γ' = f(γ)` in a real normed space `E`, for
forward time `t ≥ 0`, with a vector field that is locally Lipschitz on an open set `Ω`. Mathlib
has the Picard-Lindelöf theorem on bounded intervals and uniqueness (`Mathlib/Analysis/ODE`); this
file glues these into global statements.

Conventions (forward time; two-sided solutions are built from these in `Flow.lean`):

* `IsSolOn f Ω T γ`: for every `t ∈ [0, T)`, `γ` has derivative `f (γ t)` at `t` within `[0, ∞)`
  (a right derivative at `t = 0`, two-sided for `t > 0`), and `γ t ∈ Ω`. Values of `γ` outside
  `[0, T)` are not constrained.
* `IsGlobalSol f Ω γ`: the same for every `t ≥ 0`.
* `IsMaximalSol f Ω T γ`: a solution on `[0, T)` that no solution on a longer `[0, T')` extends.

For `Ω = univ` the membership condition is vacuous (`isSolOn_univ_iff`).

Main results (`E` a proper space, e.g. finite-dimensional, wherever compactness is used):

1. `IsSolOn.eqOn` (uniqueness): two solutions on `[0, T)` with the same value at `0` agree on
   `[0, T)`. Needs only `LocallyLipschitzOn Ω f`.
2. `exists_isSolOn_pos` (local existence): from every `x₀ ∈ Ω` there is a solution on some
   `[0, ε)`, `ε > 0`.
3. `IsSolOn.exists_extend_of_mem_compact`, `IsSolOn.exists_extend_of_bounded` (continuation): a
   solution on a finite `[0, T)` whose values on `[0, T)` lie in a compact subset of `Ω` (for
   `Ω = univ`: are bounded) extends to a solution on a longer interval.
4. `exists_global_or_maximal` (maximal solutions): from every `x₀ ∈ Ω`, either there is a global
   solution, or a maximal solution on some finite `[0, T)`, `T > 0`.
   `IsMaximalSol.eventually_not_mem` : a maximal solution on a finite interval eventually leaves
   every compact subset of `Ω`; for `Ω = univ`, `IsMaximalSol.tendsto_norm_atTop` (its norm
   tends to `∞` as `t ↑ T`) and `IsMaximalSol.not_bounded`.
5. `exists_global_of_bounded`, `exists_global_of_linear_growth` (global existence): from a priori
   bounds on finite intervals, and from `‖f x‖ ≤ a ‖x‖ + b`.
6. The same for an open set `Ω`: all of the above are stated for `Ω`.

Also: restriction, congruence, time shift (`IsSolOn.comp_add`), continuity and two-sided
derivatives in the interior.
-/

open Set Filter Topology Metric
open scoped NNReal

namespace DominanceInversion

namespace AutoODE

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {Ω : Set E} {T T' : ℝ} {γ γ' : ℝ → E}

/-- `γ` solves `γ' = f(γ)` on `[0, T)` and stays in `Ω` there: for `t ∈ [0, T)` the derivative
of `γ` at `t` within `[0, ∞)` is `f (γ t)` (one-sided at `t = 0`, two-sided for `t > 0`). -/
def IsSolOn (f : E → E) (Ω : Set E) (T : ℝ) (γ : ℝ → E) : Prop :=
  ∀ t ∈ Ico (0:ℝ) T, HasDerivWithinAt γ (f (γ t)) (Ici 0) t ∧ γ t ∈ Ω

/-- `γ` solves `γ' = f(γ)` for all `t ≥ 0` and stays in `Ω`. -/
def IsGlobalSol (f : E → E) (Ω : Set E) (γ : ℝ → E) : Prop :=
  ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt γ (f (γ t)) (Ici 0) t ∧ γ t ∈ Ω

/-- `γ` is a solution on `[0, T)` that cannot be continued: no solution on a longer interval
`[0, T')` agrees with it on `[0, T)`. -/
def IsMaximalSol (f : E → E) (Ω : Set E) (T : ℝ) (γ : ℝ → E) : Prop :=
  IsSolOn f Ω T γ ∧ ¬ ∃ T' > T, ∃ γ' : ℝ → E, IsSolOn f Ω T' γ' ∧ EqOn γ' γ (Ico 0 T)

lemma isSolOn_univ_iff :
    IsSolOn f univ T γ ↔ ∀ t ∈ Ico (0:ℝ) T, HasDerivWithinAt γ (f (γ t)) (Ici 0) t := by
  simp [IsSolOn]

lemma isGlobalSol_univ_iff :
    IsGlobalSol f univ γ ↔ ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt γ (f (γ t)) (Ici 0) t := by
  simp [IsGlobalSol]

/-- Restriction to a shorter interval. -/
lemma IsSolOn.mono (h : IsSolOn f Ω T γ) (hT : T' ≤ T) : IsSolOn f Ω T' γ :=
  fun t ht => h t ⟨ht.1, ht.2.trans_le hT⟩

lemma IsGlobalSol.isSolOn (h : IsGlobalSol f Ω γ) (T : ℝ) : IsSolOn f Ω T γ :=
  fun t ht => h t ht.1

lemma isGlobalSol_iff_forall_isSolOn : IsGlobalSol f Ω γ ↔ ∀ T, IsSolOn f Ω T γ :=
  ⟨fun h T => h.isSolOn T, fun h t ht => h (t + 1) t ⟨ht, by linarith⟩⟩

/-- A solution is continuous on `[0, T)`. -/
lemma IsSolOn.continuousOn (h : IsSolOn f Ω T γ) : ContinuousOn γ (Ico 0 T) :=
  fun t ht => ((h t ht).1.continuousWithinAt).mono Ico_subset_Ici_self

lemma IsSolOn.continuousOn_Icc {t : ℝ} (h : IsSolOn f Ω T γ) (ht : t < T) :
    ContinuousOn γ (Icc 0 t) :=
  h.continuousOn.mono (Icc_subset_Ico_right ht)

/-- A global solution is continuous on `[0, ∞)`. -/
lemma IsGlobalSol.continuousOn (h : IsGlobalSol f Ω γ) : ContinuousOn γ (Ici 0) :=
  fun t ht => (h t ht).1.continuousWithinAt

/-- In the interior of `[0, T)` the derivative is two-sided. -/
lemma IsSolOn.hasDerivAt {t : ℝ} (h : IsSolOn f Ω T γ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt γ (f (γ t)) t :=
  (h t ⟨ht.1.le, ht.2⟩).1.hasDerivAt (Ici_mem_nhds ht.1)

lemma IsGlobalSol.hasDerivAt {t : ℝ} (h : IsGlobalSol f Ω γ) (ht : 0 < t) :
    HasDerivAt γ (f (γ t)) t :=
  (h t ht.le).1.hasDerivAt (Ici_mem_nhds ht)

/-- A function that agrees with a solution on `[0, T)` is a solution on `[0, T)`. -/
lemma IsSolOn.congr (h : IsSolOn f Ω T γ) (heq : EqOn γ' γ (Ico 0 T)) : IsSolOn f Ω T γ' := by
  intro t ht
  have hev : γ' =ᶠ[𝓝[Ici 0] t] γ := by
    filter_upwards [inter_mem_nhdsWithin (Ici (0:ℝ)) (Iio_mem_nhds ht.2),
      self_mem_nhdsWithin] with s hs _ using heq ⟨hs.1, hs.2⟩
  rw [heq ht]
  exact ⟨(h t ht).1.congr_of_eventuallyEq hev (heq ht), (h t ht).2⟩

/-- Time shift: if `γ` solves on `[0, T)` and `0 ≤ t₀`, then `t ↦ γ (t + t₀)` solves on
`[0, T - t₀)`. -/
lemma IsSolOn.comp_add {t₀ : ℝ} (h : IsSolOn f Ω T γ) (ht₀ : 0 ≤ t₀) :
    IsSolOn f Ω (T - t₀) (fun t => γ (t + t₀)) := by
  intro t ht
  have ht' : t + t₀ ∈ Ico (0:ℝ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, (h _ ht').2⟩
  have hd := (h _ ht').1
  have hsh : HasDerivWithinAt (fun s : ℝ => s + t₀) 1 (Ici 0) t :=
    (hasDerivWithinAt_id t (Ici 0)).add_const t₀
  have := hd.scomp t hsh (fun s (hs : (0:ℝ) ≤ s) => show (0:ℝ) ≤ s + t₀ by linarith)
  simpa [Function.comp_def] using this

/-- Time shift of a global solution. -/
lemma IsGlobalSol.comp_add {t₀ : ℝ} (h : IsGlobalSol f Ω γ) (ht₀ : 0 ≤ t₀) :
    IsGlobalSol f Ω (fun t => γ (t + t₀)) := by
  rw [isGlobalSol_iff_forall_isSolOn]
  intro T
  have := (h.isSolOn (T + t₀)).comp_add ht₀
  simpa using this

end Basic

/-- A curve in a product space has a derivative iff both components have (useful to pass between
componentwise systems and `IsSolOn` in a product). -/
lemma hasDerivWithinAt_prodMk_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {v : ℝ → E₁} {w : ℝ → E₂} {a : E₁} {b : E₂}
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun t => (v t, w t)) (a, b) s t ↔
      HasDerivWithinAt v a s t ∧ HasDerivWithinAt w b s t := by
  constructor
  · intro h
    have h1 := (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt.comp_hasDerivWithinAt t h
    have h2 := (ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt.comp_hasDerivWithinAt t h
    exact ⟨by simpa [Function.comp_def] using h1, by simpa [Function.comp_def] using h2⟩
  · rintro ⟨h1, h2⟩
    exact h1.prodMk h2

/-! ## Uniqueness -/

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {Ω : Set E} {T : ℝ} {γ₁ γ₂ : ℝ → E}

/-- **Uniqueness.** If `f` is locally Lipschitz on `Ω`, two solutions on `[0, T)` (staying in `Ω`)
with the same value at `0` agree on `[0, T)`. -/
theorem IsSolOn.eqOn (hf : LocallyLipschitzOn Ω f) (h₁ : IsSolOn f Ω T γ₁)
    (h₂ : IsSolOn f Ω T γ₂) (h0 : γ₁ 0 = γ₂ 0) : EqOn γ₁ γ₂ (Ico 0 T) := by
  intro t ht
  have hc₁ : ContinuousOn γ₁ (Icc 0 t) := h₁.continuousOn_Icc ht.2
  have hc₂ : ContinuousOn γ₂ (Icc 0 t) := h₂.continuousOn_Icc ht.2
  set K := γ₁ '' Icc 0 t ∪ γ₂ '' Icc 0 t with hK_def
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hc₁).union (isCompact_Icc.image_of_continuousOn hc₂)
  have hKΩ : K ⊆ Ω := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact (h₁ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2
    · exact (h₂ s ⟨hs.1, hs.2.trans_lt ht.2⟩).2
  obtain ⟨C, hC⟩ := (hf.mono hKΩ).exists_lipschitzOnWith_of_compact hK
  have key := ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => K) (K := C)
    (fun _ _ => hC) hc₁
    (fun s hs => (h₁ s ⟨hs.1, hs.2.trans ht.2⟩).1.mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs => Or.inl ⟨s, Ico_subset_Icc_self hs, rfl⟩) hc₂
    (fun s hs => (h₂ s ⟨hs.1, hs.2.trans ht.2⟩).1.mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs => Or.inr ⟨s, Ico_subset_Icc_self hs, rfl⟩) h0
  exact key ⟨ht.1, le_rfl⟩

/-- Uniqueness for global solutions. -/
theorem IsGlobalSol.eqOn (hf : LocallyLipschitzOn Ω f) (h₁ : IsGlobalSol f Ω γ₁)
    (h₂ : IsGlobalSol f Ω γ₂) (h0 : γ₁ 0 = γ₂ 0) : EqOn γ₁ γ₂ (Ici 0) := fun t ht =>
  (h₁.isSolOn (t + 1)).eqOn hf (h₂.isSolOn (t + 1)) h0 ⟨ht, by linarith⟩

/-- A solution on `[0, T)` is the restriction of the global solution with the same start. -/
theorem IsSolOn.eqOn_global (hf : LocallyLipschitzOn Ω f) (h₁ : IsSolOn f Ω T γ₁)
    (h₂ : IsGlobalSol f Ω γ₂) (h0 : γ₁ 0 = γ₂ 0) : EqOn γ₁ γ₂ (Ico 0 T) :=
  h₁.eqOn hf (h₂.isSolOn T) h0

end Unique

/-! ## Local existence with a uniform time on compact sets -/

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {Ω : Set E}

/-- Picard-Lindelöf for an autonomous field, keeping track of the closed ball in which the
solution stays (Mathlib's `exists_eq_forall_mem_Icc_hasDerivWithinAt` forgets it). -/
lemma exists_sol_Icc_mem_closedBall [CompleteSpace E] {t₀ ε : ℝ} (hε : 0 ≤ ε) {x : E}
    {a L K : ℝ≥0} (hb : ∀ y ∈ closedBall x a, ‖f y‖ ≤ L)
    (hl : LipschitzOnWith K f (closedBall x a)) (hm : (L : ℝ) * ε ≤ a) :
    ∃ α : ℝ → E, α t₀ = x ∧ ∀ t ∈ Icc t₀ (t₀ + ε),
      HasDerivWithinAt α (f (α t)) (Icc t₀ (t₀ + ε)) t ∧ α t ∈ closedBall x a := by
  have hmem : t₀ ∈ Icc t₀ (t₀ + ε) := ⟨le_rfl, by linarith⟩
  have hPL : IsPicardLindelof (fun _ => f) (tmin := t₀) (tmax := t₀ + ε) ⟨t₀, hmem⟩ x a 0 L K :=
    IsPicardLindelof.of_time_independent hb hl (by
      simp only [add_sub_cancel_left, sub_self, NNReal.coe_zero, sub_zero]
      rw [max_eq_left hε]
      exact hm)
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
  refine ⟨α.compProj, ?_, fun t ht => ⟨?_, α.compProj_mem_closedBall hPL.mul_max_le⟩⟩
  · rw [ODE.FunSpace.compProj_of_mem hmem]
    rw [← hα, ODE.FunSpace.next_apply₀]
  · apply ODE.hasDerivWithinAt_picard_Icc (⟨t₀, hmem⟩ : Icc t₀ (t₀ + ε)).2
      hPL.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ => α.compProj_mem_closedBall hPL.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- **Local existence, uniform on compact sets.** If `f` is locally Lipschitz on the open set
`Ω` and `K ⊆ Ω` is compact, there is `ε > 0` such that from every `x ∈ K` and every initial time
`t₀` there is a solution on `[t₀, t₀ + ε]` staying in `Ω`. -/
theorem exists_uniform_local [ProperSpace E] (hf : LocallyLipschitzOn Ω f) (hΩ : IsOpen Ω)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ε > (0:ℝ), ∀ x ∈ K, ∀ t₀ : ℝ, ∃ α : ℝ → E, α t₀ = x ∧ ∀ t ∈ Icc t₀ (t₀ + ε),
      HasDerivWithinAt α (f (α t)) (Icc t₀ (t₀ + ε)) t ∧ α t ∈ Ω := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hC : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨Lf, hLf⟩ := (hf.mono hδΩ).exists_lipschitzOnWith_of_compact hC
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hf.mono hδΩ).continuousOn
  set L : ℝ≥0 := M.toNNReal with hL
  set a : ℝ≥0 := δ.toNNReal with ha
  have haδ : (a : ℝ) = δ := Real.coe_toNNReal _ hδ.le
  have hL0 : (0:ℝ) ≤ L := L.2
  refine ⟨δ / (L + 1), by positivity, fun x hx t₀ => ?_⟩
  have hball : closedBall x a ⊆ cthickening δ K := by
    rw [haδ]; exact closedBall_subset_cthickening hx δ
  have hm : (L : ℝ) * (δ / (L + 1)) ≤ a := by
    rw [haδ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨α, hα0, hα⟩ := exists_sol_Icc_mem_closedBall (t₀ := t₀) (by positivity)
    (fun y hy => (hM y (hball hy)).trans (Real.le_coe_toNNReal M)) (hLf.mono hball) hm
  exact ⟨α, hα0, fun t ht => ⟨(hα t ht).1, hδΩ (hball (hα t ht).2)⟩⟩

/-- A solution on `[0, ε]` in the sense of `Icc` derivatives is a solution on `[0, ε)`. -/
lemma isSolOn_of_Icc {ε : ℝ} {α : ℝ → E}
    (hα : ∀ t ∈ Icc 0 ε, HasDerivWithinAt α (f (α t)) (Icc 0 ε) t ∧ α t ∈ Ω) :
    IsSolOn f Ω ε α := by
  intro t ht
  have hmem : Icc 0 ε ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds ht.2)
  exact ⟨(hα t ⟨ht.1, ht.2.le⟩).1.mono_of_mem_nhdsWithin hmem, (hα t ⟨ht.1, ht.2.le⟩).2⟩

/-- **Local existence.** If `f` is locally Lipschitz on the open set `Ω`, from every `x₀ ∈ Ω`
there is a solution on some `[0, ε)`, `ε > 0`. -/
theorem exists_isSolOn_pos [ProperSpace E] (hf : LocallyLipschitzOn Ω f) (hΩ : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) : ∃ ε > (0:ℝ), ∃ γ : ℝ → E, IsSolOn f Ω ε γ ∧ γ 0 = x₀ := by
  obtain ⟨ε, hε, h⟩ := exists_uniform_local hf hΩ isCompact_singleton (singleton_subset_iff.2 hx₀)
  obtain ⟨α, hα0, hα⟩ := h x₀ rfl 0
  rw [zero_add] at hα
  exact ⟨ε, hε, α, isSolOn_of_Icc hα, hα0⟩

end Local

/-! ## Gluing and continuation -/

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {Ω : Set E} {T : ℝ} {γ : ℝ → E}

/-- Gluing a solution `γ` on `[0, T)` at a time `t₁ ∈ [0, T)` with a solution `α` on
`[t₁, t₁ + ε]` that starts at `γ t₁`. -/
lemma IsSolOn.glue (hγ : IsSolOn f Ω T γ) {t₁ ε : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ < T)
    {α : ℝ → E} (hα0 : α t₁ = γ t₁)
    (hα : ∀ t ∈ Icc t₁ (t₁ + ε), HasDerivWithinAt α (f (α t)) (Icc t₁ (t₁ + ε)) t ∧ α t ∈ Ω) :
    IsSolOn f Ω (t₁ + ε) (fun t => if t ≤ t₁ then γ t else α t) ∧
      EqOn (fun t => if t ≤ t₁ then γ t else α t) γ (Iic t₁) := by
  set g : ℝ → E := fun t => if t ≤ t₁ then γ t else α t with hg_def
  have hle : ∀ s ≤ t₁, g s = γ s := fun s hs => ite_eq_left_iff.mpr (fun h => absurd hs h)
  have hgt : ∀ s, t₁ < s → g s = α s := fun s hs =>
    ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs))
  have hge : ∀ s, t₁ ≤ s → g s = α s := fun s hs => by
    rcases hs.lt_or_eq with h | h
    · exact hgt s h
    · rw [← h, hle t₁ le_rfl, hα0]
  clear_value g
  refine ⟨fun t ht => ?_, fun s hs => hle s hs⟩
  rcases lt_trichotomy t t₁ with h | h | h
  · have ht' : t ∈ Ico (0:ℝ) T := ⟨ht.1, h.trans ht₁T⟩
    rw [hle t h.le]
    refine ⟨(hγ t ht').1.congr_of_eventuallyEq ?_ (hle t h.le), (hγ t ht').2⟩
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with s hs using hle s (le_of_lt hs)
  · subst h
    rw [hle t le_rfl]
    refine ⟨?_, (hγ t ⟨ht₁, ht₁T⟩).2⟩
    rw [← Icc_union_Ici_eq_Ici ht₁]
    apply HasDerivWithinAt.union
    · exact ((hγ t ⟨ht₁, ht₁T⟩).1.mono Icc_subset_Ici_self).congr (fun s hs => hle s hs.2)
        (hle t le_rfl)
    · have hd := (hα t ⟨le_rfl, by linarith [ht.2]⟩).1.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE (by linarith [ht.2]))
      rw [hα0] at hd
      exact hd.congr (fun s hs => hge s hs) (hge t le_rfl)
  · have ht' : t ∈ Icc t₁ (t₁ + ε) := ⟨h.le, ht.2.le⟩
    rw [hgt t h]
    refine ⟨?_, (hα t ht').2⟩
    have hd : HasDerivAt α (f (α t)) t := (hα t ht').1.hasDerivAt (Icc_mem_nhds h ht.2)
    refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hgt t h)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with s hs using hgt s hs

/-- **Continuation, quantitative form.** For a compact `K ⊆ Ω` there is `ε > 0` such that any
solution on `[0, T)` that is in `K` at some time `t₁ ∈ [0, T)` with `T ≤ t₁ + ε` extends to a
solution on `[0, t₁ + ε)` agreeing with it on `[0, T)`. -/
theorem exists_extend_time [ProperSpace E] (hf : LocallyLipschitzOn Ω f) (hΩ : IsOpen Ω)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ε > (0:ℝ), ∀ (T : ℝ) (γ : ℝ → E), IsSolOn f Ω T γ → ∀ t₁, 0 ≤ t₁ → t₁ < T →
      T ≤ t₁ + ε → γ t₁ ∈ K → ∃ γ' : ℝ → E, IsSolOn f Ω (t₁ + ε) γ' ∧ EqOn γ' γ (Ico 0 T) := by
  obtain ⟨ε, hε, hloc⟩ := exists_uniform_local hf hΩ hK hKΩ
  refine ⟨ε, hε, fun T γ hγ t₁ ht₁ ht₁T hTε hK₁ => ?_⟩
  obtain ⟨α, hα0, hα⟩ := hloc (γ t₁) hK₁ t₁
  obtain ⟨hg, hgeq⟩ := hγ.glue ht₁ ht₁T hα0 hα
  exact ⟨_, hg, (hg.mono hTε).eqOn hf hγ (hgeq (show (0:ℝ) ∈ Iic t₁ from ht₁))⟩

/-- **Continuation.** A solution on a finite `[0, T)`, `T > 0`, that returns to a compact
`K ⊆ Ω` at times arbitrarily close to `T` extends to a solution on a longer interval. -/
theorem IsSolOn.exists_extend_of_frequently [ProperSpace E] (hf : LocallyLipschitzOn Ω f)
    (hΩ : IsOpen Ω) (hγ : IsSolOn f Ω T γ) (hT : 0 < T) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hγK : ∃ᶠ t in 𝓝[<] T, γ t ∈ K) :
    ∃ T' > T, ∃ γ' : ℝ → E, IsSolOn f Ω T' γ' ∧ EqOn γ' γ (Ico 0 T) := by
  obtain ⟨ε, hε, hext⟩ := exists_extend_time hf hΩ hK hKΩ
  have hev : Ioo (max 0 (T - ε)) T ∈ 𝓝[<] T := Ioo_mem_nhdsLT (max_lt hT (by linarith))
  obtain ⟨t₁, hK₁, ht₁⟩ := (hγK.and_eventually hev).exists
  have h0 : 0 ≤ t₁ := (le_max_left _ _).trans ht₁.1.le
  have hTε : T ≤ t₁ + ε := by linarith [(le_max_right 0 (T - ε)).trans_lt ht₁.1]
  obtain ⟨γ', hγ', heq⟩ := hext T γ hγ t₁ h0 ht₁.2 hTε hK₁
  exact ⟨t₁ + ε, by linarith [(le_max_right 0 (T - ε)).trans_lt ht₁.1], γ', hγ', heq⟩

/-- **Continuation (item 3).** A solution on a finite `[0, T)`, `T > 0`, whose values on `[0, T)`
lie in a compact `K ⊆ Ω` extends to a solution on some `[0, T')`, `T' > T`, agreeing with it on
`[0, T)`. -/
theorem IsSolOn.exists_extend_of_mem_compact [ProperSpace E] (hf : LocallyLipschitzOn Ω f)
    (hΩ : IsOpen Ω) (hγ : IsSolOn f Ω T γ) (hT : 0 < T) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hγK : ∀ t ∈ Ico 0 T, γ t ∈ K) :
    ∃ T' > T, ∃ γ' : ℝ → E, IsSolOn f Ω T' γ' ∧ EqOn γ' γ (Ico 0 T) := by
  refine hγ.exists_extend_of_frequently hf hΩ hT hK hKΩ (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht using hγK t ⟨ht.1.le, ht.2⟩

/-- **Continuation, `Ω = univ` (item 3).** In a proper space (e.g. finite-dimensional), a
solution on a finite `[0, T)`, `T > 0`, that is bounded on `[0, T)` extends to a solution on some
`[0, T')`, `T' > T`, agreeing with it on `[0, T)`. -/
theorem IsSolOn.exists_extend_of_bounded [ProperSpace E] (hf : LocallyLipschitz f)
    (hγ : IsSolOn f univ T γ) (hT : 0 < T) {R : ℝ} (hR : ∀ t ∈ Ico 0 T, ‖γ t‖ ≤ R) :
    ∃ T' > T, ∃ γ' : ℝ → E, IsSolOn f univ T' γ' ∧ EqOn γ' γ (Ico 0 T) :=
  hγ.exists_extend_of_mem_compact hf.locallyLipschitzOn isOpen_univ hT
    (isCompact_closedBall 0 R) (subset_univ _) (fun t ht => by simpa using hR t ht)

/-- A maximal solution on a finite `[0, T)`, `T > 0`, eventually leaves every compact subset of
`Ω` as `t ↑ T`. -/
theorem IsMaximalSol.eventually_not_mem [ProperSpace E] (hf : LocallyLipschitzOn Ω f)
    (hΩ : IsOpen Ω) (hγ : IsMaximalSol f Ω T γ) (hT : 0 < T) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∀ᶠ t in 𝓝[<] T, γ t ∉ K := by
  by_contra h
  rw [not_eventually] at h
  simp only [not_not] at h
  exact hγ.2 (hγ.1.exists_extend_of_frequently hf hΩ hT hK hKΩ h)

/-- A maximal solution on a finite `[0, T)`, `T > 0`, of a locally Lipschitz field on a proper
space blows up: `‖γ t‖ → ∞` as `t ↑ T`. -/
theorem IsMaximalSol.tendsto_norm_atTop [ProperSpace E] (hf : LocallyLipschitz f)
    (hγ : IsMaximalSol f univ T γ) (hT : 0 < T) :
    Tendsto (fun t => ‖γ t‖) (𝓝[<] T) atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  filter_upwards [hγ.eventually_not_mem hf.locallyLipschitzOn isOpen_univ hT
    (isCompact_closedBall 0 R) (subset_univ _)] with t ht
  simp only [mem_closedBall, dist_zero_right, not_le] at ht
  exact ht.le

/-- **Item 4, second part.** A maximal solution on a finite `[0, T)`, `T > 0`, is unbounded on
`[0, T)`. -/
theorem IsMaximalSol.not_bounded [ProperSpace E] (hf : LocallyLipschitz f)
    (hγ : IsMaximalSol f univ T γ) (hT : 0 < T) : ¬ ∃ R, ∀ t ∈ Ico 0 T, ‖γ t‖ ≤ R := by
  rintro ⟨R, hR⟩
  obtain ⟨T', hT', γ', hγ', heq⟩ := hγ.1.exists_extend_of_bounded hf hT hR
  exact hγ.2 ⟨T', hT', γ', hγ', heq⟩

/-- Gluing a compatible family of solutions. -/
lemma glue_family (hf : LocallyLipschitzOn Ω f) {x₀ : E} {D U : Set ℝ} (sol : ℝ → ℝ → E)
    (hsol : ∀ T ∈ D, IsSolOn f Ω T (sol T) ∧ sol T 0 = x₀) (τ : ℝ → ℝ)
    (hτ : ∀ t ∈ U, t < τ t ∧ τ t ∈ D) (hU : ∀ t ∈ U, ∀ s, 0 ≤ s → s < τ t → s ∈ U) :
    ∀ t ∈ U, 0 ≤ t → HasDerivWithinAt (fun s => sol (τ s) s) (f (sol (τ t) t)) (Ici 0) t ∧
      sol (τ t) t ∈ Ω := by
  intro t ht ht0
  have claim : ∀ s, 0 ≤ s → s < τ t → sol (τ s) s = sol (τ t) s := by
    intro s hs0 hst
    have hsU := hU t ht s hs0 hst
    have h₁ := (hsol _ (hτ s hsU).2).1.mono (min_le_left (τ s) (τ t))
    have h₂ := (hsol _ (hτ t ht).2).1.mono (min_le_right (τ s) (τ t))
    exact h₁.eqOn hf h₂ (by rw [(hsol _ (hτ s hsU).2).2, (hsol _ (hτ t ht).2).2])
      ⟨hs0, lt_min (hτ s hsU).1 hst⟩
  have hd := (hsol _ (hτ t ht).2).1 t ⟨ht0, (hτ t ht).1⟩
  refine ⟨hd.1.congr_of_eventuallyEq ?_ (claim t ht0 (hτ t ht).1), hd.2⟩
  filter_upwards [inter_mem_nhdsWithin (Ici (0:ℝ)) (Iio_mem_nhds (hτ t ht).1),
    self_mem_nhdsWithin] with s hs _ using claim s hs.1 hs.2

/-- Solutions on every `[0, T')` with `T' < T` glue to a solution on `[0, T)`. -/
theorem exists_isSolOn_of_forall_lt (hf : LocallyLipschitzOn Ω f) {x₀ : E}
    (h : ∀ T' < T, ∃ γ : ℝ → E, IsSolOn f Ω T' γ ∧ γ 0 = x₀) :
    ∃ γ : ℝ → E, IsSolOn f Ω T γ ∧ γ 0 = x₀ := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨fun _ => x₀, fun t ht => absurd (ht.1.trans_lt ht.2) (not_lt.mpr hT), rfl⟩
  have h' : ∀ T', ∃ γ : ℝ → E, T' < T → IsSolOn f Ω T' γ ∧ γ 0 = x₀ := fun T' => by
    by_cases hT' : T' < T
    · obtain ⟨γ, hγ⟩ := h T' hT'
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨fun _ => x₀, fun h => absurd h hT'⟩
  choose sol hsol using h'
  have key := glue_family hf (D := Iio T) (U := Iio T) sol (fun T' hT' => hsol T' hT')
    (fun t => (t + T) / 2) (fun t (ht : t < T) => ⟨by linarith, show (t + T) / 2 < T by linarith⟩)
    (fun t (ht : t < T) s _ hs => show s < T by linarith)
  refine ⟨fun s => sol ((s + T) / 2) s, fun t ht => key t ht.2 ht.1, ?_⟩
  exact (hsol _ (show (0 + T) / 2 < T by linarith)).2

/-- Solutions on every `[0, T)` glue to a global solution. -/
theorem exists_global_of_forall (hf : LocallyLipschitzOn Ω f) {x₀ : E}
    (h : ∀ T, ∃ γ : ℝ → E, IsSolOn f Ω T γ ∧ γ 0 = x₀) :
    ∃ γ : ℝ → E, IsGlobalSol f Ω γ ∧ γ 0 = x₀ := by
  choose sol hsol using h
  have key := glue_family hf (D := univ) (U := univ) sol (fun T _ => hsol T)
    (fun t => t + 1) (fun t _ => ⟨by linarith, trivial⟩) (fun _ _ _ _ _ => trivial)
  exact ⟨fun s => sol (s + 1) s, fun t ht => key t trivial ht, (hsol _).2⟩

/-- **Maximal solutions (item 4).** If `f` is locally Lipschitz on the open set `Ω` of a proper
space, from every `x₀ ∈ Ω` either there is a global solution, or there is a maximal solution on
some finite `[0, T)`, `T > 0`. -/
theorem exists_global_or_maximal [ProperSpace E] (hf : LocallyLipschitzOn Ω f) (hΩ : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    (∃ γ : ℝ → E, IsGlobalSol f Ω γ ∧ γ 0 = x₀) ∨
      ∃ T > (0:ℝ), ∃ γ : ℝ → E, IsMaximalSol f Ω T γ ∧ γ 0 = x₀ := by
  set S := {T : ℝ | ∃ γ : ℝ → E, IsSolOn f Ω T γ ∧ γ 0 = x₀} with hS
  have hdown : ∀ T ∈ S, ∀ T' ≤ T, T' ∈ S := fun T ⟨γ, hγ, h0⟩ T' hT' => ⟨γ, hγ.mono hT', h0⟩
  by_cases hall : ∀ T, T ∈ S
  · exact Or.inl (exists_global_of_forall hf hall)
  right
  push Not at hall
  obtain ⟨T₁, hT₁⟩ := hall
  have hbdd : BddAbove S := ⟨T₁, fun T hT => by
    by_contra h
    exact hT₁ (hdown T hT T₁ (not_le.mp h).le)⟩
  obtain ⟨ε, hε, hεS⟩ := exists_isSolOn_pos hf hΩ hx₀
  have hne : S.Nonempty := ⟨ε, hεS⟩
  have hεTs : ε ≤ sSup S := le_csSup hbdd hεS
  have hlt : ∀ T' < sSup S, ∃ γ : ℝ → E, IsSolOn f Ω T' γ ∧ γ 0 = x₀ := fun T' hT' => by
    obtain ⟨T'', hT''S, hT''⟩ := exists_lt_of_lt_csSup hne hT'
    exact hdown T'' hT''S T' hT''.le
  obtain ⟨γ, hγ, hγ0⟩ := exists_isSolOn_of_forall_lt hf hlt
  refine ⟨sSup S, by linarith, γ, ⟨hγ, ?_⟩, hγ0⟩
  rintro ⟨T', hT', γ', hγ', heq⟩
  have hT'S : T' ∈ S := ⟨γ', hγ', by rw [heq ⟨le_rfl, by linarith⟩, hγ0]⟩
  exact absurd (le_csSup hbdd hT'S) (not_le.mpr hT')

/-- **Global existence from a priori bounds (item 5, flexible form), open `Ω`.** If every
solution from `x₀ ∈ Ω` on a finite `[0, T)` stays in some compact subset of `Ω`, there is a
global solution from `x₀`. -/
theorem exists_global_of_compact_bound [ProperSpace E] (hf : LocallyLipschitzOn Ω f)
    (hΩ : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hbd : ∀ T > (0:ℝ), ∀ γ : ℝ → E, IsSolOn f Ω T γ → γ 0 = x₀ →
      ∃ K, IsCompact K ∧ K ⊆ Ω ∧ ∀ t ∈ Ico 0 T, γ t ∈ K) :
    ∃ γ : ℝ → E, IsGlobalSol f Ω γ ∧ γ 0 = x₀ := by
  rcases exists_global_or_maximal hf hΩ hx₀ with h | ⟨T, hT, γ, hγ, hγ0⟩
  · exact h
  obtain ⟨K, hK, hKΩ, hγK⟩ := hbd T hT γ hγ.1 hγ0
  exact absurd (hγ.1.exists_extend_of_mem_compact hf hΩ hT hK hKΩ hγK) hγ.2

/-- **Global existence from a priori bounds (item 5, flexible form), `Ω = univ`.** If every
solution from `x₀` on a finite `[0, T)` is bounded there, there is a global solution from `x₀`. -/
theorem exists_global_of_bounded [ProperSpace E] (hf : LocallyLipschitz f) {x₀ : E}
    (hbd : ∀ T > (0:ℝ), ∀ γ : ℝ → E, IsSolOn f univ T γ → γ 0 = x₀ →
      ∃ R, ∀ t ∈ Ico 0 T, ‖γ t‖ ≤ R) :
    ∃ γ : ℝ → E, IsGlobalSol f univ γ ∧ γ 0 = x₀ := by
  refine exists_global_of_compact_bound hf.locallyLipschitzOn isOpen_univ (mem_univ x₀)
    (fun T hT γ hγ hγ0 => ?_)
  obtain ⟨R, hR⟩ := hbd T hT γ hγ hγ0
  exact ⟨closedBall 0 R, isCompact_closedBall 0 R, subset_univ _,
    fun t ht => by simpa using hR t ht⟩

/-- A maximal solution and a global solution cannot have the same start (`f` locally
Lipschitz on `Ω`). -/
theorem IsMaximalSol.not_isGlobalSol (hf : LocallyLipschitzOn Ω f) (hγ : IsMaximalSol f Ω T γ)
    {γ' : ℝ → E} (hγ' : IsGlobalSol f Ω γ') (h0 : γ' 0 = γ 0) : False :=
  hγ.2 ⟨T + 1, by linarith, γ', hγ'.isSolOn _, (hγ'.isSolOn T).eqOn hf hγ.1 h0⟩

/-- Maximal solutions are unique: two maximal solutions with the same start have the same
interval of existence and agree on it. -/
theorem IsMaximalSol.unique (hf : LocallyLipschitzOn Ω f) (hγ : IsMaximalSol f Ω T γ)
    {T' : ℝ} {γ' : ℝ → E} (hγ' : IsMaximalSol f Ω T' γ') (h0 : γ 0 = γ' 0) :
    T = T' ∧ EqOn γ γ' (Ico 0 T) := by
  have hT : T = T' := by
    rcases lt_trichotomy T T' with h | h | h
    · exact absurd ⟨T', h, γ', hγ'.1, (hγ'.1.mono h.le).eqOn hf hγ.1 h0.symm⟩ hγ.2
    · exact h
    · exact absurd ⟨T, h, γ, hγ.1, (hγ.1.mono h.le).eqOn hf hγ'.1 h0⟩ hγ'.2
  subst hT
  exact ⟨rfl, hγ.1.eqOn hf hγ'.1 h0⟩

end Glue

/-! ## Linear growth -/

section Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {Ω : Set E} {T : ℝ} {γ : ℝ → E}

/-- Grönwall: under `‖f x‖ ≤ a ‖x‖ + b` on `Ω`, a solution on `[0, T)` satisfies
`‖γ t‖ ≤ gronwallBound ‖γ 0‖ a b t`. -/
theorem IsSolOn.norm_le_gronwallBound (hγ : IsSolOn f Ω T γ) {a b : ℝ}
    (hgrowth : ∀ x ∈ Ω, ‖f x‖ ≤ a * ‖x‖ + b) :
    ∀ t ∈ Ico 0 T, ‖γ t‖ ≤ gronwallBound ‖γ 0‖ a b t := by
  intro t ht
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := γ) (f' := fun s => f (γ s))
    (hγ.continuousOn_Icc ht.2)
    (fun s hs => (hγ s ⟨hs.1, hs.2.trans ht.2⟩).1.mono (Ici_subset_Ici.mpr hs.1)) le_rfl
    (fun s hs => hgrowth _ (hγ s ⟨hs.1, hs.2.trans ht.2⟩).2) t ⟨ht.1, le_rfl⟩
  simpa using this

/-- Under `‖f x‖ ≤ a ‖x‖ + b` on `Ω`, every solution on a finite `[0, T)` is bounded there. -/
theorem IsSolOn.bounded_of_linear_growth (hγ : IsSolOn f Ω T γ) {a b : ℝ}
    (hgrowth : ∀ x ∈ Ω, ‖f x‖ ≤ a * ‖x‖ + b) : ∃ R, ∀ t ∈ Ico 0 T, ‖γ t‖ ≤ R := by
  have hg' : ∀ x ∈ Ω, ‖f x‖ ≤ max a 0 * ‖x‖ + max b 0 := fun x hx =>
    (hgrowth x hx).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _)) (le_max_left _ _))
  refine ⟨gronwallBound ‖γ 0‖ (max a 0) (max b 0) T, fun t ht => ?_⟩
  exact (hγ.norm_le_gronwallBound hg' t ht).trans
    (gronwallBound_mono (norm_nonneg _) (le_max_right _ _) (le_max_right _ _) ht.2.le)

/-- **Global existence under linear growth (item 5).** If `f` is locally Lipschitz on a proper
space and `‖f x‖ ≤ a ‖x‖ + b` for all `x`, then from every `x₀` there is a global solution. -/
theorem exists_global_of_linear_growth [ProperSpace E] (hf : LocallyLipschitz f) {a b : ℝ}
    (hgrowth : ∀ x, ‖f x‖ ≤ a * ‖x‖ + b) (x₀ : E) :
    ∃ γ : ℝ → E, IsGlobalSol f univ γ ∧ γ 0 = x₀ :=
  exists_global_of_bounded hf fun _ _ _ hγ _ =>
    hγ.bounded_of_linear_growth (fun x _ => hgrowth x)

/-- Under linear growth no solution is maximal on a bounded interval: every solution on `[0, T)`
extends to a longer interval (indeed it is the restriction of a global solution). -/
theorem not_isMaximalSol_of_linear_growth [ProperSpace E] (hf : LocallyLipschitz f) {a b : ℝ}
    (hgrowth : ∀ x, ‖f x‖ ≤ a * ‖x‖ + b) (T : ℝ) (γ : ℝ → E) : ¬ IsMaximalSol f univ T γ := by
  rintro ⟨hγ, hmax⟩
  obtain ⟨γ', hγ', h0⟩ := exists_global_of_linear_growth hf hgrowth (γ 0)
  refine hmax ⟨T + 1, by linarith, γ', hγ'.isSolOn _, fun t ht => ?_⟩
  exact (hγ.eqOn_global hf.locallyLipschitzOn hγ' h0.symm ht).symm

end Growth

end AutoODE

end DominanceInversion

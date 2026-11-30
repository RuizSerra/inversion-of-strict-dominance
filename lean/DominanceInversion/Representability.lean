import DominanceInversion.Stiemke
import DominanceInversion.Gauge

/-!
# Conventional Bayesian representability (Sections 2.4 and 3.2)

The conventional Bayesian representation of Section 2.4: some gauge representative `A + 𝟏cᵀ`
has every row equal to the entrywise logarithm of a (strictly positive) probability vector
(`ConvRepresentable`, in `Defs.lean`).

Contents, with the paper's numbering:
* `Representability.convRepresentable_iff_exists_pos_solution`: "(i) holds if and only if some
  `u ∈ ℝᵐ_{>0}` solves `Mu = 𝟏`" (proofs of Propositions 2.1 and 2.2).
* `prop_2_1`: Proposition 2.1, with its "equivalently" clause.
* `prop_2_2_of_nonempty`: Proposition 2.2, for `m ≥ 1`. The paper's statement presupposes
  `m ≥ 1` (a "completely mixed opponent strategy `β ∈ 𝓢°ₘ`" needs an opponent action); in the
  formal setting the degenerate case `m = 0` (no opponent actions, `𝓢₀ = ∅`, no game) must be
  excluded: `prop_2_2_no_actions`, `prop_2_2_not_tfae_no_actions`, `prop_2_2_no_actions_example`,
  `prop_2_2_holds_iff` (the equivalence holds for every `A` exactly when `m ≥ 1`). For `n = 0`
  and `m ≥ 1` all three conditions hold (`prop_2_2_rows_empty`).
* The proof of Proposition 2.2 via Stiemke's lemma (`Stiemke.lean`) applied to `K = [M, -𝟏]`:
  `Representability.equalises_iff_first`, `Representability.not_noMixedDominance_of_second`,
  `Representability.second_of_mixedDominates`.
* After Proposition 2.2 (namespace `Representability`): `rowDominates_expMat_iff`,
  `rowDominates_iff_mixedDominates_single`, `prop_2_1_of_prop_2_2` (Proposition 2.1 is the pure
  case), `exp_vecMul_le_vecMul_expMat` (Jensen), `mixedDominates_expMat_of_vecMul`,
  `not_noMixedDominance_of_vecMul`, `not_convRepresentable_of_vecMul`.
* `cor_2_1`: Corollary 2.1, for every `m ≥ 1` (the paper has `m ≥ 2`); `cor_2_1_printed`, with
  the paper's hypothesis `m ≥ 2`; `cor_2_1_one` (`m = 1`); `cor_2_1_no_actions` (the degenerate
  case `m = 0`, outside the paper's hypothesis).
* Remark 2.1: `Representability.one_mem_range_of_convRepresentable`,
  `Representability.rank_fromCols_one_le`; `remark_2_1_null` (for `n > m` the representable
  matrices form a Lebesgue-null set); the `3 × 3` example `Representability.exA` with
  `remark_2_1_example`, `remark_2_1_uniform`, `remark_2_1_noMixedDominance`,
  `remark_2_1_even_mixture`, `remark_2_1_excess`, `remark_2_1_mixedDominates`,
  `remark_2_1_excess_bounds`, `remark_2_1_unique_solution`,
  `remark_2_1_not_convRepresentable`, `remark_2_1_not_convRepresentable_direct`, and the
  sentence after Proposition 3.2: `remark_2_1_equalises`, `remark_2_1_rest_point_lin`.
* `prop_3_2`: Proposition 3.2, derived from Corollary 2.1 through
  `Representability.toMatrix_row_sub` ("the difference of the two payoff rows is
  `(R - T, S - P) = (-Δ₀, -Δ₁)`"); `prop_3_2_consequence` (the sets `𝒟` and `ℰ`);
  `Representability.condP_iff_rowDominates` ("weakly dominant pure strategy", with the strict
  entry of Section 2.4 and Appendix A, Part III; `Representability.indifferent_nonstrict_dominant`
  shows why the strict entry matters for a fully indifferent agent); the steps of the
  paper's proof (`Representability.det_expMat_toMatrix`, `sign_det_expMat_toMatrix`,
  `cramer_toMatrix`, `sign_cramer_numerators`, and the five cases `case_both_zero`,
  `case_equal_nonzero`, `case_opposite`, `case_same_sign`, `case_one_zero`) and
  `prop_3_2_direct`, the proposition assembled from them as in the paper.

Results not attached to a printed number are in the namespace `Representability`.
-/

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace DominanceInversion

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Representability

omit [Fintype κ] in
/-- A real row is the entrywise logarithm of a probability vector iff its exponentials sum to
one (the probability vector is then `exp` of the row). -/
theorem isLogProbRow_iff [Fintype κ] (r : κ → ℝ) : IsLogProbRow r ↔ ∑ k, Real.exp (r k) = 1 := by
  constructor
  · rintro ⟨p, ⟨hp, hsum⟩, hr⟩
    rw [← hsum]
    exact Finset.sum_congr rfl fun k _ => by rw [hr k, Real.exp_log (hp k)]
  · intro h
    exact ⟨fun k => Real.exp (r k), ⟨fun k => Real.exp_pos _, h⟩, fun k => (Real.log_exp _).symm⟩

omit [Fintype ι] [Fintype κ] in
theorem expMat_pos (A : Matrix ι κ ℝ) (i : ι) (k : κ) : 0 < expMat A i k := Real.exp_pos _

omit [Fintype ι] in
theorem single_mem_closedSimplex [Fintype ι] [DecidableEq ι] (i : ι) :
    (Pi.single i 1 : ι → ℝ) ∈ closedSimplex ι := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem closedSimplex_nonempty_type {p : ι → ℝ} (hp : p ∈ closedSimplex ι) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hp.2
  simp at this

end Representability

open Representability

namespace Representability

omit [Fintype ι] in
/-- Proofs of Propositions 2.1 and 2.2: "Such a representative requires `u ∈ ℝᵐ_{>0}`,
with `uₖ = exp(cₖ)`, satisfying `Σₖ exp(Aᵢₖ) uₖ = 1` for every row", and conversely: "(i) holds
if and only if some `u ∈ ℝᵐ_{>0}` solves `Mu = 𝟏`, with `uₖ = exp(cₖ)`", `M = exp(A)`. -/
theorem convRepresentable_iff_exists_pos_solution (A : Matrix ι κ ℝ) :
    ConvRepresentable A ↔ ∃ u : κ → ℝ, (∀ k, 0 < u k) ∧ expMat A *ᵥ u = 1 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun k => Real.exp (c k), fun k => Real.exp_pos _, ?_⟩
    funext i
    have := (isLogProbRow_iff _).1 (hc i)
    simp only [mulVec, dotProduct, expMat, Pi.one_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by simp [gauge, Real.exp_add]
  · rintro ⟨u, hu, hMu⟩
    refine ⟨fun k => Real.log (u k), fun i => (isLogProbRow_iff _).2 ?_⟩
    have := congrFun hMu i
    simp only [mulVec, dotProduct, expMat, Pi.one_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by simp [gauge, Real.exp_add, Real.exp_log (hu k)]

end Representability

/-! ## Proposition 2.1 -/

omit [Fintype ι] in
/-- **Proposition 2.1** (Dominance obstructs the conventional Bayesian representation).
"Let `A ∈ ℝⁿˣᵐ` and suppose row `i` dominates row `j` entrywise: `Aᵢₖ ≥ Aⱼₖ` for all `k`, with
at least one strict inequality. Then no gauge representative `A + 𝟏cᵀ`, `c ∈ ℝᵐ`, has every
row equal to the entrywise logarithm of a probability vector; equivalently, no assignment of
predictive distributions renders the linear fitness, modulo the gauge, the expected
log-likelihood `Σₖ yₖ ln pᵢ(k)` for every strategy simultaneously."

The second conjunct is the "equivalently" clause: no gauge vector `c` and strictly positive
predictive distributions `pᵢ` make `((A + 𝟏cᵀ) y)ᵢ = Σₖ yₖ ln pᵢ(k)` for every `i` and every
`y` in the simplex (`convRepresentable_iff_expectedLogLik` in `Gauge.lean` shows the two
clauses are equivalent; `convRepresentable_iff_expectedLogLik_common` shows the same for an
arbitrary common term). The proof is the paper's: `Σₖ (exp(Aᵢₖ) - exp(Aⱼₖ)) uₖ > 0`. -/
theorem prop_2_1 (A : Matrix ι κ ℝ) {i j : ι} (h : RowDominates A i j) :
    ¬ ConvRepresentable A ∧
      ¬ ∃ (c : κ → ℝ) (p : ι → κ → ℝ), (∀ i, p i ∈ openSimplex κ) ∧
        ∀ y ∈ closedSimplex κ, ∀ i, linFit (gauge A c) y i = ∑ k, y k * Real.log (p i k) := by
  have key : ¬ ConvRepresentable A := by
    rw [convRepresentable_iff_exists_pos_solution]
    rintro ⟨u, hu, hMu⟩
    obtain ⟨hle, k₀, hlt⟩ := h
    have hi := congrFun hMu i
    have hj := congrFun hMu j
    simp only [mulVec, dotProduct, expMat, Pi.one_apply] at hi hj
    have hpos : 0 < ∑ k, (Real.exp (A i k) - Real.exp (A j k)) * u k := by
      refine Finset.sum_pos'
        (fun k _ => mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (hle k))) (hu k).le) ?_
      exact ⟨k₀, Finset.mem_univ _, mul_pos (sub_pos.2 (Real.exp_lt_exp.2 hlt)) (hu k₀)⟩
    simp only [sub_mul, Finset.sum_sub_distrib] at hpos
    linarith
  exact ⟨key, by rwa [← Gauge.convRepresentable_iff_expectedLogLik]⟩

/-! ## Proposition 2.2 -/

namespace Representability

/-- The `n × (m + 1)` matrix `K = [M, -𝟏]` of the proof of Proposition 2.2. -/
def augNeg (M : Matrix ι κ ℝ) : Matrix ι (κ ⊕ Unit) ℝ :=
  fromCols M (Matrix.of fun (_ : ι) (_ : Unit) => (-1 : ℝ))

omit [Fintype ι] in
theorem augNeg_mulVec (M : Matrix ι κ ℝ) (β : κ → ℝ) (t : ℝ) :
    augNeg M *ᵥ Sum.elim β (fun _ => t) = M *ᵥ β - fun _ => t := by
  rw [augNeg, fromCols_mulVec_sumElim]
  funext i
  simp [mulVec, dotProduct, sub_eq_add_neg]

omit [Fintype κ] in
theorem vecMul_augNeg (M : Matrix ι κ ℝ) (l : ι → ℝ) :
    l ᵥ* augNeg M = Sum.elim (l ᵥ* M) (fun _ => -∑ i, l i) := by
  rw [augNeg, vecMul_fromCols]
  congr 1
  funext u
  simp [vecMul, dotProduct]

omit [Fintype ι] in
theorem mulVec_pos [Nonempty κ] {M : Matrix ι κ ℝ} (hM : ∀ i k, 0 < M i k) {β : κ → ℝ}
    (hβ : ∀ k, 0 < β k) (i : ι) : 0 < (M *ᵥ β) i := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_pos (fun k _ => mul_pos (hM i k) (hβ k)) Finset.univ_nonempty

omit [Fintype ι] in
/-- Proof of Proposition 2.2: "Condition (ii) asks for a vector `z = (β, t) ∈ ℝᵐ⁺¹`,
with every entry strictly positive, in the kernel of the `n × (m + 1)` matrix `[M, -𝟏]`."
For `M` entrywise positive and `m ≥ 1`. -/
theorem equalises_iff_first [Nonempty κ] {M : Matrix ι κ ℝ} (hM : ∀ i k, 0 < M i k) :
    (∃ β ∈ openSimplex κ, Equalises M β) ↔
      ∃ z : κ ⊕ Unit → ℝ, (∀ k, 0 < z k) ∧ augNeg M *ᵥ z = 0 := by
  constructor
  · rintro ⟨β, hβ, heq⟩
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · refine ⟨Sum.elim β (fun _ => 1), ?_, funext fun i => (IsEmpty.false i).elim⟩
      rintro (k | u)
      · exact hβ.1 k
      · exact one_pos
    · refine ⟨Sum.elim β (fun _ => (M *ᵥ β) i₀), ?_, ?_⟩
      · rintro (k | u)
        · exact hβ.1 k
        · exact mulVec_pos hM hβ.1 i₀
      · rw [augNeg_mulVec]
        funext i
        simp [heq i i₀]
  · rintro ⟨z, hz, hKz⟩
    set β' : κ → ℝ := z ∘ Sum.inl with hβ'
    set t : ℝ := z (Sum.inr ()) with ht
    have hz' : z = Sum.elim β' (fun _ => t) := by
      funext k; rcases k with k | u
      · rfl
      · simp [ht]
    rw [hz', augNeg_mulVec, sub_eq_zero] at hKz
    have hβ'pos : ∀ k, 0 < β' k := fun k => hz _
    set S := ∑ k, β' k with hS
    have hSpos : 0 < S := Finset.sum_pos (fun k _ => hβ'pos k) Finset.univ_nonempty
    refine ⟨S⁻¹ • β', ⟨fun k => ?_, ?_⟩, fun i j => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.2 hSpos) (hβ'pos k)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hS]
      exact inv_mul_cancel₀ hSpos.ne'
    · rw [mulVec_smul, hKz]
      rfl

/-- Proof of Proposition 2.2: if the second alternative of Stiemke's lemma holds for
`K = [M, -𝟏]` (`λᵀM ≥ 0`, `Σᵢ λᵢ ≤ 0`, not all `m + 1` quantities zero), then, splitting
`λ = λ⁺ - λ⁻`, the mixed strategies `p = λ⁺/a` and `q = λ⁻/b` satisfy
`pᵀM ≥ (b/a) qᵀM ≥ qᵀM` with a strict entry, so (iii) fails. For `M` entrywise positive and
`m ≥ 1`. -/
theorem not_noMixedDominance_of_second [Nonempty κ] {M : Matrix ι κ ℝ}
    (hM : ∀ i k, 0 < M i k)
    (h : ∃ l : ι → ℝ, (∀ k, 0 ≤ (l ᵥ* augNeg M) k) ∧ l ᵥ* augNeg M ≠ 0) :
    ¬ NoMixedDominance M := by
  obtain ⟨l, hl, hne⟩ := h
  rw [vecMul_augNeg] at hl hne
  have hlM : ∀ k, 0 ≤ (l ᵥ* M) k := fun k => hl (Sum.inl k)
  have hsum : ∑ i, l i ≤ 0 := by have := hl (Sum.inr ()); simpa using this
  have hne' : l ᵥ* M ≠ 0 ∨ ∑ i, l i ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hne
    funext k; rcases k with k | u
    · simp [hc.1]
    · simp [hc.2]
  -- the split `λ = λ⁺ - λ⁻`
  set lp : ι → ℝ := fun i => max (l i) 0 with hlp
  set ln : ι → ℝ := fun i => max (-l i) 0 with hln
  have hl_eq : l = lp - ln := by funext i; simp [hlp, hln]
  have hlp0 : ∀ i, 0 ≤ lp i := fun i => le_max_right _ _
  have hln0 : ∀ i, 0 ≤ ln i := fun i => le_max_right _ _
  set a := ∑ i, lp i with ha
  set b := ∑ i, ln i with hb
  have hab : a - b = ∑ i, l i := by
    rw [ha, hb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hl_eq]; rfl
  -- `λ⁻ ≠ 0`
  have hbpos : 0 < b := by
    by_contra hb0
    push Not at hb0
    have hln_zero : ∀ i, ln i = 0 := fun i =>
      le_antisymm ((Finset.single_le_sum (fun j _ => hln0 j) (Finset.mem_univ i)).trans hb0)
        (hln0 i)
    have hl_nonneg : ∀ i, 0 ≤ l i := by
      intro i; have := hln_zero i; simp only [hln, max_eq_right_iff] at this
      · linarith
    have hl_zero : ∀ i, l i = 0 := fun i =>
      le_antisymm ((Finset.single_le_sum (fun j _ => hl_nonneg j) (Finset.mem_univ i)).trans
        hsum) (hl_nonneg i)
    have : l = 0 := funext hl_zero
    rcases hne' with h1 | h1
    · exact h1 (by simp [this])
    · exact h1 (by simp [this])
  -- `λ⁻ᵀM` is entrywise strictly positive
  obtain ⟨i₁, hi₁⟩ : ∃ i, 0 < ln i := by
    by_contra hc
    push Not at hc
    have : b ≤ 0 := Finset.sum_nonpos fun i _ => hc i
    linarith
  set P := lp ᵥ* M with hP
  set Q := ln ᵥ* M with hQ
  have hQpos : ∀ k, 0 < Q k := by
    intro k
    simp only [hQ, vecMul, dotProduct]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hln0 i) (hM i k).le)
      ⟨i₁, Finset.mem_univ _, mul_pos hi₁ (hM i₁ k)⟩
  have hPQ : l ᵥ* M = P - Q := by rw [hl_eq, sub_vecMul]
  have hQP : ∀ k, Q k ≤ P k := by
    intro k; have := hlM k; rw [hPQ] at this; simp at this; linarith
  -- `λ⁺ ≠ 0`
  have hapos : 0 < a := by
    by_contra ha0
    push Not at ha0
    have hlp_zero : ∀ i, lp i = 0 := fun i =>
      le_antisymm ((Finset.single_le_sum (fun j _ => hlp0 j) (Finset.mem_univ i)).trans ha0)
        (hlp0 i)
    have hP0 : P = 0 := by
      have : lp = 0 := funext hlp_zero
      simp [hP, this]
    obtain ⟨k₀⟩ := (inferInstance : Nonempty κ)
    have := hQP k₀
    rw [hP0] at this
    have := hQpos k₀
    simp at *
    linarith
  have hab_le : a ≤ b := by linarith
  -- the two mixed strategies
  intro hNMD
  have hp : a⁻¹ • lp ∈ closedSimplex ι := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hapos.le) (hlp0 i)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← ha]
      exact inv_mul_cancel₀ hapos.ne'
  have hq : b⁻¹ • ln ∈ closedSimplex ι := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hbpos.le) (hln0 i)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hb]
      exact inv_mul_cancel₀ hbpos.ne'
  apply hNMD _ hp _ hq
  rw [MixedDominates, smul_vecMul, smul_vecMul, ← hP, ← hQ]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hinv : b⁻¹ ≤ a⁻¹ := inv_anti₀ hapos hab_le
  have hle : ∀ k, b⁻¹ * Q k ≤ a⁻¹ * P k := fun k =>
    (mul_le_mul_of_nonneg_right hinv (hQpos k).le).trans
      (mul_le_mul_of_nonneg_left (hQP k) (inv_nonneg.2 hapos.le))
  refine ⟨hle, ?_⟩
  rcases hab_le.lt_or_eq with hlt | heq
  · -- `a < b`: the second inequality is strict in every entry
    obtain ⟨k₀⟩ := (inferInstance : Nonempty κ)
    refine ⟨k₀, ?_⟩
    have hinv' : b⁻¹ < a⁻¹ := (inv_lt_inv₀ hbpos hapos).2 hlt
    exact (mul_lt_mul_of_pos_right hinv' (hQpos k₀)).trans_le
      (mul_le_mul_of_nonneg_left (hQP k₀) (inv_nonneg.2 hapos.le))
  · -- `a = b`: the first inequality is strict in some entry, because `λᵀM ≠ 0`
    have hsum0 : ∑ i, l i = 0 := by rw [← hab, heq, sub_self]
    have hlM_ne : l ᵥ* M ≠ 0 := hne'.resolve_right (by rw [hsum0]; exact fun h => h rfl)
    obtain ⟨k, hk⟩ : ∃ k, (l ᵥ* M) k ≠ 0 := by
      by_contra hc; push Not at hc; exact hlM_ne (funext hc)
    have hkpos : 0 < (l ᵥ* M) k := lt_of_le_of_ne (hlM k) (Ne.symm hk)
    rw [hPQ] at hkpos
    simp only [Pi.sub_apply, sub_pos] at hkpos
    refine ⟨k, ?_⟩
    rw [heq]
    exact mul_lt_mul_of_pos_left hkpos (inv_pos.2 (heq ▸ hapos))

omit [Fintype κ] in
/-- Proof of Proposition 2.2: "Conversely, if `p` weakly dominates `q` in `M`, then
`λ = p - q` satisfies the second alternative with `Σᵢ λᵢ = 0`". -/
theorem second_of_mixedDominates {M : Matrix ι κ ℝ} {p q : ι → ℝ} (hp : p ∈ closedSimplex ι)
    (hq : q ∈ closedSimplex ι) (h : MixedDominates M p q) :
    ∃ l : ι → ℝ, (∀ k, 0 ≤ (l ᵥ* augNeg M) k) ∧ l ᵥ* augNeg M ≠ 0 := by
  obtain ⟨hle, k₀, hlt⟩ := h
  have hsum : ∑ i, (p - q) i = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  refine ⟨p - q, ?_, ?_⟩
  · rintro (k | u)
    · rw [vecMul_augNeg]; simp only [Sum.elim_inl, sub_vecMul, Pi.sub_apply, sub_nonneg]
      exact hle k
    · rw [vecMul_augNeg]; simp only [Sum.elim_inr, hsum, neg_zero, le_refl]
  · intro h0
    have := congrFun h0 (Sum.inl k₀)
    rw [vecMul_augNeg] at this
    simp only [Sum.elim_inl, sub_vecMul, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact absurd this (ne_of_gt hlt)

omit [Fintype ι] in
/-- Proof of Proposition 2.2, (i) ⇒ (ii), for `m ≥ 1`: "Such a `u` gives
`β = u/Σₖ uₖ`, with common value `(Mβ)ᵢ = 1/Σₖ uₖ`." -/
theorem conv_to_equalises [Nonempty κ] (A : Matrix ι κ ℝ) (h : ConvRepresentable A) :
    ∃ β ∈ openSimplex κ, Equalises (expMat A) β := by
  obtain ⟨u, hu, hMu⟩ := (convRepresentable_iff_exists_pos_solution A).1 h
  set S := ∑ k, u k with hS
  have hSpos : 0 < S := Finset.sum_pos (fun k _ => hu k) Finset.univ_nonempty
  refine ⟨S⁻¹ • u, ⟨fun k => ?_, ?_⟩, fun i j => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.2 hSpos) (hu k)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hS]
    exact inv_mul_cancel₀ hSpos.ne'
  · rw [mulVec_smul, hMu]
    rfl

omit [Fintype ι] in
/-- Proof of Proposition 2.2, (ii) ⇒ (i): "if `Mβ = t𝟏` with `β ∈ 𝓢°ₘ`, then `t > 0`
because `M` is entrywise positive, and `u = β/t` solves `Mu = 𝟏`." No hypothesis on `m`. -/
theorem equalises_to_conv (A : Matrix ι κ ℝ) (h : ∃ β ∈ openSimplex κ, Equalises (expMat A) β) :
    ConvRepresentable A := by
  obtain ⟨β, hβ, heq⟩ := h
  have hκ : Nonempty κ := by
    by_contra hc; rw [not_nonempty_iff] at hc; have := hβ.2; simp at this
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => (IsEmpty.false i).elim⟩
  set t := (expMat A *ᵥ β) i₀ with ht
  have htpos : 0 < t := mulVec_pos (expMat_pos A) hβ.1 i₀
  rw [convRepresentable_iff_exists_pos_solution]
  refine ⟨t⁻¹ • β, fun k => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.2 htpos) (hβ.1 k)
  · rw [mulVec_smul]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, heq i i₀, ← ht]
    exact inv_mul_cancel₀ htpos.ne'

end Representability

/-- **Proposition 2.2** (Conventional representability in `n × m` games), for `m ≥ 1`
(`[Nonempty κ]`), which the paper's statement presupposes. "Let `A ∈ ℝⁿˣᵐ` and `M = exp(A)`
entrywise. The following are equivalent:
(i) some gauge representative `A + 𝟏cᵀ`, `c ∈ ℝᵐ`, has every row equal to the entrywise
logarithm of a probability vector;
(ii) some completely mixed opponent strategy `β ∈ 𝓢°ₘ` equalises the exponentiated payoffs,
`(Mβ)ᵢ = (Mβ)ⱼ` for all `i, j`;
(iii) no mixed strategy of the agent weakly dominates another in `M`."

The proof follows the paper: (i) ⇔ (ii) through `Mu = 𝟏`, and (ii) ⇔ (iii) through Stiemke's
lemma (`stiemke_iff`) for `K = [M, -𝟏]`. In the formal setting the degenerate case `m = 0` (no
opponent actions, `𝓢₀ = ∅`, so there is no game) must be excluded: there the three conditions
are not equivalent (`prop_2_2_not_tfae_no_actions`). This is a convention of the formal
setting. -/
theorem prop_2_2_of_nonempty [Nonempty κ] (A : Matrix ι κ ℝ) :
    List.TFAE [ConvRepresentable A, ∃ β ∈ openSimplex κ, Equalises (expMat A) β,
      NoMixedDominance (expMat A)] := by
  tfae_have 1 ↔ 2 := ⟨conv_to_equalises A, equalises_to_conv A⟩
  tfae_have 2 ↔ 3 := by
    rw [equalises_iff_first (expMat_pos A), stiemke_iff]
    constructor
    · intro h p hp q hq hpq
      exact h (second_of_mixedDominates hp hq hpq)
    · intro h hsecond
      exact not_noMixedDominance_of_second (expMat_pos A) hsecond h
  tfae_finish

/-! DEVIATION (formal convention): Proposition 2.2 is stated with
`m ≥ 1` (`[Nonempty κ]`). The paper's statement presupposes `m ≥ 1`: with `m = 0` the opponent
has no actions, `𝓢₀ = ∅`, and there is no game. In the formal setting this degenerate case must
be excluded: for `m = 0` the open simplex `𝓢°₀` is empty, so (ii) fails, while (iii) holds
vacuously (a weak dominance needs a strict entry); (i) fails for `n ≥ 1` and holds for `n = 0`.
See `prop_2_2_no_actions`, `prop_2_2_not_tfae_no_actions`, `prop_2_2_holds_iff`. For `n = 0` and
`m ≥ 1` all three conditions hold (`prop_2_2_rows_empty`). -/

/-- Proposition 2.2 in the degenerate case `m = 0`. The paper's statement presupposes `m ≥ 1`:
with no opponent actions, `𝓢₀ = ∅` and there is no game. In the formal setting the case must be
excluded, because for every `n` condition (iii) holds, condition (ii) fails, and condition (i)
holds exactly when `n = 0`. -/
theorem prop_2_2_no_actions [IsEmpty κ] (A : Matrix ι κ ℝ) :
    NoMixedDominance (expMat A) ∧ ¬ (∃ β ∈ openSimplex κ, Equalises (expMat A) β) ∧
      (ConvRepresentable A ↔ IsEmpty ι) := by
  refine ⟨fun p _ q _ h => ?_, ?_, ?_⟩
  · obtain ⟨_, k, _⟩ := h
    exact IsEmpty.false k
  · rintro ⟨β, hβ, _⟩
    have := hβ.2
    simp at this
  · constructor
    · rintro ⟨c, hc⟩
      by_contra hι
      rw [not_isEmpty_iff] at hι
      obtain ⟨i⟩ := hι
      obtain ⟨p, hp, _⟩ := hc i
      have := hp.2
      simp at this
    · intro hι
      exact ⟨0, fun i => (IsEmpty.false i).elim⟩

/-- In the formal setting the degenerate case `m = 0` (no opponent actions, `𝓢₀ = ∅`) must be
excluded from Proposition 2.2, whose statement presupposes `m ≥ 1`: for `m = 0` the three
conditions are not equivalent. -/
theorem prop_2_2_not_tfae_no_actions [IsEmpty κ] (A : Matrix ι κ ℝ) :
    ¬ List.TFAE [ConvRepresentable A, ∃ β ∈ openSimplex κ, Equalises (expMat A) β,
      NoMixedDominance (expMat A)] := by
  intro h
  obtain ⟨h3, h2, _⟩ := prop_2_2_no_actions A
  exact h2 ((h.out 2 3).2 h3)

/-- A concrete instance of `prop_2_2_not_tfae_no_actions`: the `1 × 0` matrix (an agent with one
strategy and an opponent with no actions, so `𝓢₀ = ∅`; a degenerate case of the formal setting,
not a game of the paper). -/
theorem prop_2_2_no_actions_example :
    ¬ List.TFAE [ConvRepresentable (0 : Matrix (Fin 1) (Fin 0) ℝ),
      ∃ β ∈ openSimplex (Fin 0), Equalises (expMat (0 : Matrix (Fin 1) (Fin 0) ℝ)) β,
      NoMixedDominance (expMat (0 : Matrix (Fin 1) (Fin 0) ℝ))] :=
  prop_2_2_not_tfae_no_actions _

/-- The equivalence of Proposition 2.2 holds for every `n × m` matrix (with `n` rows indexed by
`ι`, any finite type, including the empty one) if and only if `m ≥ 1`. The paper's statement
presupposes `m ≥ 1`; in the formal setting the degenerate case `m = 0` (no opponent actions,
`𝓢₀ = ∅`) must be excluded. -/
theorem prop_2_2_holds_iff :
    (∀ A : Matrix ι κ ℝ, List.TFAE [ConvRepresentable A,
      ∃ β ∈ openSimplex κ, Equalises (expMat A) β, NoMixedDominance (expMat A)]) ↔
      Nonempty κ := by
  constructor
  · intro h
    by_contra hκ
    rw [not_nonempty_iff] at hκ
    exact prop_2_2_not_tfae_no_actions 0 (h 0)
  · intro _ A
    exact prop_2_2_of_nonempty A

/-- Proposition 2.2 for `n = 0` (an agent with no strategies) and `m ≥ 1`: all three
conditions hold. -/
theorem prop_2_2_rows_empty [IsEmpty ι] [Nonempty κ] (A : Matrix ι κ ℝ) :
    ConvRepresentable A ∧ (∃ β ∈ openSimplex κ, Equalises (expMat A) β) ∧
      NoMixedDominance (expMat A) := by
  have h1 : ConvRepresentable A := ⟨0, fun i => (IsEmpty.false i).elim⟩
  have h := prop_2_2_of_nonempty A
  exact ⟨h1, (h.out 1 2).1 h1, (h.out 1 3).1 h1⟩

/-! ## After Proposition 2.2: the pure case and Jensen's inequality -/

namespace Representability

omit [Fintype ι] [Fintype κ] in
/-- After Proposition 2.2: "the exponential is strictly increasing, so it preserves
entrywise dominance between two rows". -/
theorem rowDominates_expMat_iff (A : Matrix ι κ ℝ) (i j : ι) :
    RowDominates (expMat A) i j ↔ RowDominates A i j := by
  simp only [RowDominates, expMat, Real.exp_le_exp, Real.exp_lt_exp]

omit [Fintype κ] in
/-- After Proposition 2.2: row dominance is weak dominance between the pure
strategies `eᵢ` and `eⱼ`. -/
theorem rowDominates_iff_mixedDominates_single [DecidableEq ι] (M : Matrix ι κ ℝ) (i j : ι) :
    RowDominates M i j ↔ MixedDominates M (Pi.single i 1) (Pi.single j 1) := by
  simp only [RowDominates, MixedDominates, single_one_vecMul, row]

/-- After Proposition 2.2: "Proposition 2.1 is the case of pure `p` and `q`": Proposition
2.1 follows from Proposition 2.2 (a row dominance has a strict entry, so `m ≥ 1`). -/
theorem prop_2_1_of_prop_2_2 (A : Matrix ι κ ℝ) {i j : ι} (h : RowDominates A i j) :
    ¬ ConvRepresentable A := by
  classical
  have : Nonempty κ := ⟨h.2.choose⟩
  intro hA
  have h3 := ((prop_2_2_of_nonempty A).out 1 3).1 hA
  exact h3 _ (single_mem_closedSimplex i) _ (single_mem_closedSimplex j)
    ((rowDominates_iff_mixedDominates_single _ i j).1 ((rowDominates_expMat_iff A i j).2 h))

omit [Fintype κ] in
/-- After Proposition 2.2, Jensen's inequality: `pᵀM ≥ exp(pᵀA)` entrywise for `p` in
the simplex. -/
theorem exp_vecMul_le_vecMul_expMat (A : Matrix ι κ ℝ) {p : ι → ℝ} (hp : p ∈ closedSimplex ι)
    (k : κ) : Real.exp ((p ᵥ* A) k) ≤ (p ᵥ* expMat A) k := by
  simp only [vecMul, dotProduct, expMat]
  have := convexOn_exp.map_sum_le (t := Finset.univ) (w := p) (p := fun i => A i k)
    (fun i _ => hp.1 i) hp.2 (fun i _ => Set.mem_univ _)
  simpa [smul_eq_mul] using this

omit [Fintype κ] in
/-- After Proposition 2.2: "If `pᵀA ≥ Aⱼ.` entrywise with a strict entry, Jensen's
inequality gives `pᵀM ≥ exp(pᵀA) ≥ Mⱼ.` entrywise, with the strict entry preserved": `p`
weakly dominates the pure strategy `j` in `M`. -/
theorem mixedDominates_expMat_of_vecMul [DecidableEq ι] (A : Matrix ι κ ℝ) {p : ι → ℝ}
    (hp : p ∈ closedSimplex ι) {j : ι} (hle : ∀ k, A j k ≤ (p ᵥ* A) k)
    (hlt : ∃ k, A j k < (p ᵥ* A) k) : MixedDominates (expMat A) p (Pi.single j 1) := by
  simp only [MixedDominates, single_one_vecMul, row]
  refine ⟨fun k => ?_, ?_⟩
  · exact (Real.exp_le_exp.2 (hle k)).trans (exp_vecMul_le_vecMul_expMat A hp k)
  · obtain ⟨k, hk⟩ := hlt
    exact ⟨k, (Real.exp_lt_exp.2 hk).trans_le (exp_vecMul_le_vecMul_expMat A hp k)⟩

omit [Fintype κ] in
/-- After Proposition 2.2: "... so (iii) fails". -/
theorem not_noMixedDominance_of_vecMul (A : Matrix ι κ ℝ) {p : ι → ℝ}
    (hp : p ∈ closedSimplex ι) {j : ι} (hle : ∀ k, A j k ≤ (p ᵥ* A) k)
    (hlt : ∃ k, A j k < (p ᵥ* A) k) : ¬ NoMixedDominance (expMat A) := by
  classical
  intro h
  exact h p hp _ (single_mem_closedSimplex j) (mixedDominates_expMat_of_vecMul A hp hle hlt)

/-- After Proposition 2.2: "Its convexity extends the obstruction to a pure strategy `j`
dominated by a mixture in `A`": then no conventional representation exists. -/
theorem not_convRepresentable_of_vecMul (A : Matrix ι κ ℝ) {p : ι → ℝ}
    (hp : p ∈ closedSimplex ι) {j : ι} (hle : ∀ k, A j k ≤ (p ᵥ* A) k)
    (hlt : ∃ k, A j k < (p ᵥ* A) k) : ¬ ConvRepresentable A := by
  have : Nonempty κ := ⟨hlt.choose⟩
  intro hA
  exact not_noMixedDominance_of_vecMul A hp hle hlt (((prop_2_2_of_nonempty A).out 1 3).1 hA)

/-! ## Corollary 2.1 -/

omit [Fintype κ] in
/-- Proof of Corollary 2.1: "For `n = 2`, any `p ≠ q` in `𝓢₂` give
`p - q = (p₁ - q₁)(1, -1)` with `p₁ ≠ q₁`, so a mixed strategy weakly dominates another in `M`
if and only if one row of `M` weakly dominates the other." -/
theorem noMixedDominance_two_iff (M : Matrix (Fin 2) κ ℝ) :
    NoMixedDominance M ↔ ¬ RowDominates M 0 1 ∧ ¬ RowDominates M 1 0 := by
  constructor
  · intro h
    refine ⟨fun h01 => ?_, fun h10 => ?_⟩
    · exact h _ (single_mem_closedSimplex 0) _ (single_mem_closedSimplex 1)
        ((rowDominates_iff_mixedDominates_single M 0 1).1 h01)
    · exact h _ (single_mem_closedSimplex 1) _ (single_mem_closedSimplex 0)
        ((rowDominates_iff_mixedDominates_single M 1 0).1 h10)
  · rintro ⟨h01, h10⟩ p hp q hq ⟨hle, k₀, hlt⟩
    have hp1 : p 1 = 1 - p 0 := by have := hp.2; rw [Fin.sum_univ_two] at this; linarith
    have hq1 : q 1 = 1 - q 0 := by have := hq.2; rw [Fin.sum_univ_two] at this; linarith
    have hdiff : ∀ k, (p ᵥ* M) k - (q ᵥ* M) k = (p 0 - q 0) * (M 0 k - M 1 k) := by
      intro k
      simp only [vecMul, dotProduct, Fin.sum_univ_two, hp1, hq1]
      ring
    have hle' : ∀ k, 0 ≤ (p 0 - q 0) * (M 0 k - M 1 k) := fun k => by
      rw [← hdiff]; linarith [hle k]
    have hlt' : 0 < (p 0 - q 0) * (M 0 k₀ - M 1 k₀) := by rw [← hdiff]; linarith
    rcases lt_trichotomy (p 0 - q 0) 0 with hneg | hzero | hpos
    · apply h10
      refine ⟨fun k => ?_, k₀, ?_⟩
      · have := hle' k
        have : M 0 k - M 1 k ≤ 0 := by
          by_contra hc; push Not at hc; nlinarith
        linarith
      · have : M 0 k₀ - M 1 k₀ < 0 := by
          by_contra hc; push Not at hc; nlinarith
        linarith
    · rw [hzero, zero_mul] at hlt'
      exact lt_irrefl _ hlt'
    · apply h01
      refine ⟨fun k => ?_, k₀, ?_⟩
      · have := hle' k
        have : 0 ≤ M 0 k - M 1 k := by
          by_contra hc; push Not at hc; nlinarith
        linarith
      · have : 0 < M 0 k₀ - M 1 k₀ := by
          by_contra hc; push Not at hc; nlinarith
        linarith

omit [Fintype κ] in
/-- Corollary 2.1, the second "that is": neither row of a two-row matrix weakly dominates the
other iff the row difference is zero or has entries of both strict signs. No hypothesis on
`m`. -/
theorem noRowDominance_two_iff (A : Matrix (Fin 2) κ ℝ) :
    (¬ RowDominates A 0 1 ∧ ¬ RowDominates A 1 0) ↔
      ((∀ k, A 0 k - A 1 k = 0) ∨ ((∃ k, 0 < A 0 k - A 1 k) ∧ ∃ k, A 0 k - A 1 k < 0)) := by
  simp only [RowDominates, not_and, not_exists, not_lt]
  constructor
  · rintro ⟨h01, h10⟩
    by_cases hz : ∀ k, A 0 k - A 1 k = 0
    · exact Or.inl hz
    · right
      push Not at hz
      obtain ⟨k, hk⟩ := hz
      rcases hk.lt_or_gt with hneg | hpos
      · refine ⟨?_, k, hneg⟩
        by_contra hc
        push Not at hc
        have hall : ∀ k, A 0 k ≤ A 1 k := fun k => by linarith [hc k]
        have := h10 hall k
        linarith
      · refine ⟨⟨k, hpos⟩, ?_⟩
        by_contra hc
        push Not at hc
        have hall : ∀ k, A 1 k ≤ A 0 k := fun k => by linarith [hc k]
        have := h01 hall k
        linarith
  · rintro (hz | ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩)
    · exact ⟨fun _ k => by linarith [hz k], fun _ k => by linarith [hz k]⟩
    · refine ⟨fun hall => ?_, fun hall => ?_⟩
      · have := hall k₂; linarith
      · have := hall k₁; linarith

end Representability

/-- **Corollary 2.1** (Two-action agents), for every `m ≥ 1`. "Let `n = 2` and `m ≥ 2`. The
conventional representation exists if and only if neither pure strategy weakly dominates the
other in `A`, that is, if and only if the row difference `A₁. - A₂.` is zero or has entries of
both strict signs."

Rows `A₁.`, `A₂.` of the paper are rows `0`, `1` here. "Weakly dominates" for pure strategies
is the paper's definition with `p`, `q` pure, which is `RowDominates`
(`rowDominates_iff_mixedDominates_single`). The proof is the paper's: Proposition 2.2 for
`n = 2`, and `exp` preserves row dominance. -/
theorem cor_2_1 [Nonempty κ] (A : Matrix (Fin 2) κ ℝ) :
    (ConvRepresentable A ↔ ¬ RowDominates A 0 1 ∧ ¬ RowDominates A 1 0) ∧
    ((¬ RowDominates A 0 1 ∧ ¬ RowDominates A 1 0) ↔
      ((∀ k, A 0 k - A 1 k = 0) ∨ ((∃ k, 0 < A 0 k - A 1 k) ∧ ∃ k, A 0 k - A 1 k < 0))) := by
  refine ⟨?_, noRowDominance_two_iff A⟩
  have h13 : ConvRepresentable A ↔ NoMixedDominance (expMat A) :=
    (prop_2_2_of_nonempty A).out 1 3
  rw [h13, noMixedDominance_two_iff, rowDominates_expMat_iff, rowDominates_expMat_iff]

/-! DEVIATION (weaker hypothesis): Corollary 2.1 has `m ≥ 2`; `cor_2_1` assumes only
`m ≥ 1` (`[Nonempty κ]`). In the formal setting the degenerate case `m = 0` (no opponent
actions, `𝓢₀ = ∅`), which lies outside the paper's hypothesis, must still be excluded: there
neither row dominates the other and the row difference is zero, but no representation exists
(`cor_2_1_no_actions`). -/

/-- Corollary 2.1 with the paper's hypothesis `m ≥ 2`. -/
theorem cor_2_1_printed (hm : 2 ≤ Fintype.card κ) (A : Matrix (Fin 2) κ ℝ) :
    (ConvRepresentable A ↔ ¬ RowDominates A 0 1 ∧ ¬ RowDominates A 1 0) ∧
    ((¬ RowDominates A 0 1 ∧ ¬ RowDominates A 1 0) ↔
      ((∀ k, A 0 k - A 1 k = 0) ∨ ((∃ k, 0 < A 0 k - A 1 k) ∧ ∃ k, A 0 k - A 1 k < 0))) := by
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  exact cor_2_1 A

/-- Corollary 2.1 for `m = 1`: a `2 × 1` matrix is representable iff its two entries are
equal (the row difference is zero). -/
theorem cor_2_1_one (A : Matrix (Fin 2) (Fin 1) ℝ) : ConvRepresentable A ↔ A 0 0 = A 1 0 := by
  rw [(cor_2_1 A).1, (cor_2_1 A).2]
  constructor
  · rintro (h | ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩)
    · linarith [h 0]
    · fin_cases k₁; fin_cases k₂; simp at h₁ h₂; linarith
  · intro h
    left
    intro k; fin_cases k; simp [h]

/-- Corollary 2.1 in the degenerate case `m = 0` (no opponent actions, `𝓢₀ = ∅`), which lies
outside the paper's hypothesis `m ≥ 2`; it shows that the
hypothesis `m ≥ 1` of `cor_2_1` cannot be dropped in the formal setting: neither row dominates the
other and the row difference is zero, but there is no conventional representation. -/
theorem cor_2_1_no_actions [IsEmpty κ] (A : Matrix (Fin 2) κ ℝ) :
    (¬ RowDominates A 0 1 ∧ ¬ RowDominates A 1 0) ∧ (∀ k, A 0 k - A 1 k = 0) ∧
      ¬ ConvRepresentable A := by
  refine ⟨⟨fun h => IsEmpty.false h.2.choose, fun h => IsEmpty.false h.2.choose⟩,
    fun k => (IsEmpty.false k).elim, ?_⟩
  rw [(prop_2_2_no_actions A).2.2]
  exact fun h => IsEmpty.false (0 : Fin 2)

/-! ## Remark 2.1 -/

namespace Representability

omit [Fintype ι] in
/-- Remark 2.1: "Representability puts `𝟏` in the column space of `M`". -/
theorem one_mem_range_of_convRepresentable {A : Matrix ι κ ℝ} (h : ConvRepresentable A) :
    (1 : ι → ℝ) ∈ LinearMap.range (expMat A).mulVecLin := by
  obtain ⟨u, _, hu⟩ := (convRepresentable_iff_exists_pos_solution A).1 h
  exact ⟨u, by rw [mulVecLin_apply, hu]⟩

/-- The column `𝟏` as an `n × 1` matrix. -/
def oneCol (ι : Type*) : Matrix ι Unit ℝ := Matrix.of fun _ _ => 1

omit [Fintype ι] in
/-- Remark 2.1: "Representability puts `𝟏` in the column space of `M`, so the
`n × (m + 1)` matrix `[M, 𝟏]` has rank at most `m`." -/
theorem rank_fromCols_one_le {A : Matrix ι κ ℝ} (h : ConvRepresentable A) :
    (fromCols (expMat A) (oneCol ι)).rank ≤ Fintype.card κ := by
  obtain ⟨u, hu⟩ := one_mem_range_of_convRepresentable h
  rw [mulVecLin_apply] at hu
  set N := fromCols (expMat A) (oneCol ι) with hN
  have hle : LinearMap.range N.mulVecLin ≤ LinearMap.range (expMat A).mulVecLin := by
    rintro v ⟨w, rfl⟩
    refine ⟨w ∘ Sum.inl + w (Sum.inr ()) • u, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, hN, fromCols_mulVec, mulVec_add, mulVec_smul, hu]
    funext i
    simp [mulVec, dotProduct, oneCol]
  calc N.rank = Module.finrank ℝ (LinearMap.range N.mulVecLin) := rfl
    _ ≤ Module.finrank ℝ (LinearMap.range (expMat A).mulVecLin) := Submodule.finrank_mono hle
    _ = (expMat A).rank := rfl
    _ ≤ Fintype.card κ := rank_le_card_width _

/-! ### Remark 2.1: the representable matrices are null for `n > m` -/

/-- Extension of a row indexed by `{k // k ≠ k₀}` by `0` at `k₀`. -/
noncomputable def extRow [DecidableEq κ] (k₀ : κ) (r : {k // k ≠ k₀} → ℝ) (k : κ) : ℝ :=
  if h : k = k₀ then 0 else r ⟨k, h⟩

/-- A parametrisation of the representable matrices by `m + n(m - 1)` real parameters: a gauge
vector `c` and, for each row, the log-odds of the predictive distribution against action
`k₀`. The matrix (flattened to `ι × κ → ℝ`) has entries
`r̃ᵢₖ - cₖ - ln Σₗ exp(r̃ᵢₗ)`, `r̃ᵢ` being `rᵢ` extended by `0` at `k₀`. -/
noncomputable def reprParam [DecidableEq κ] (k₀ : κ)
    (x : (κ → ℝ) × (ι → {k // k ≠ k₀} → ℝ)) : ι × κ → ℝ :=
  fun ik => extRow k₀ (x.2 ik.1) ik.2 - x.1 ik.2 -
    Real.log (∑ l, Real.exp (extRow k₀ (x.2 ik.1) l))

theorem differentiable_extRow [DecidableEq κ] (k₀ : κ) (i : ι) (k : κ) :
    Differentiable ℝ (fun x : (κ → ℝ) × (ι → {k // k ≠ k₀} → ℝ) => extRow k₀ (x.2 i) k) := by
  by_cases h : k = k₀
  · simp only [extRow, h, dite_true]
    exact differentiable_const _
  · simp only [extRow, h, dite_false]
    fun_prop

theorem differentiable_reprParam [DecidableEq κ] (k₀ : κ) :
    Differentiable ℝ (reprParam (ι := ι) k₀) := by
  rw [differentiable_pi]
  rintro ⟨i, k⟩
  simp only [reprParam]
  refine ((differentiable_extRow k₀ i k).sub
    ((differentiable_apply k).comp differentiable_fst)).sub ?_
  refine Differentiable.log ?_ fun x => (Finset.sum_pos (fun l _ => Real.exp_pos _)
    ⟨k₀, Finset.mem_univ _⟩).ne'
  exact Differentiable.fun_sum fun l _ => (differentiable_extRow k₀ i l).exp

omit [Fintype ι] in
/-- Every representable matrix is in the range of `reprParam k₀`. -/
theorem subset_range_reprParam [DecidableEq κ] (k₀ : κ) :
    {A : ι × κ → ℝ | ConvRepresentable (Matrix.of fun i k => A (i, k))} ⊆
      range (reprParam (ι := ι) k₀) := by
  rintro A ⟨c, hc⟩
  choose p hp hpr using hc
  refine ⟨(c, fun i k => Real.log (p i k) - Real.log (p i k₀)), ?_⟩
  have hext : ∀ i k, extRow k₀ (fun k : {k // k ≠ k₀} => Real.log (p i k) - Real.log (p i k₀)) k
      = Real.log (p i k) - Real.log (p i k₀) := by
    intro i k
    by_cases h : k = k₀
    · subst h; simp [extRow]
    · simp [extRow, h]
  have hsum : ∀ i, Real.log (∑ l, Real.exp (Real.log (p i l) - Real.log (p i k₀))) =
      -Real.log (p i k₀) := by
    intro i
    have hpos : 0 < p i k₀ := (hp i).1 k₀
    rw [Finset.sum_congr rfl fun l _ => by
      rw [Real.exp_sub, Real.exp_log ((hp i).1 l), Real.exp_log hpos]]
    rw [← Finset.sum_div, (hp i).2, one_div, Real.log_inv]
  funext ⟨i, k⟩
  simp only [reprParam, hext, hsum]
  have := hpr i k
  simp only [gauge, Matrix.of_apply] at this
  linarith

/-- The `3 × 3` example of Remark 2.1: `A = [[0, 2, 1], [2, 0, 1], [1, 1, 1]]`. -/
def exA : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 1; 2, 0, 1; 1, 1, 1]

/-- The uniform opponent strategy. -/
noncomputable def unif3 : Fin 3 → ℝ := fun _ => 1 / 3

omit [Fintype ι] in
/-- If a strictly positive `β` equalises `M`, no mixed strategy weakly dominates another in `M`:
averaging a dominance `pᵀM ≥ qᵀM` with a strict entry against `β` would give `t > t`
(the argument of Remark 2.1). -/
theorem noMixedDominance_of_pos_equalises [Fintype ι] {M : Matrix ι κ ℝ} {β : κ → ℝ}
    (hβ : ∀ k, 0 < β k) (h : Equalises M β) : NoMixedDominance M := by
  intro p hp q hq ⟨hle, k₀, hlt⟩
  obtain ⟨i₀⟩ := closedSimplex_nonempty_type hp
  have hval : ∀ r ∈ closedSimplex ι, (r ᵥ* M) ⬝ᵥ β = (M *ᵥ β) i₀ := by
    intro r hr
    rw [← dotProduct_mulVec]
    simp only [dotProduct]
    rw [Finset.sum_congr rfl fun i _ => by rw [h i i₀], ← Finset.sum_mul, hr.2, one_mul]
  have hpos : 0 < ((p ᵥ* M) - (q ᵥ* M)) ⬝ᵥ β := by
    simp only [dotProduct, Pi.sub_apply]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (sub_nonneg.2 (hle k)) (hβ k).le)
      ⟨k₀, Finset.mem_univ _, mul_pos (sub_pos.2 hlt) (hβ k₀)⟩
  rw [sub_dotProduct, hval p hp, hval q hq, sub_self] at hpos
  exact lt_irrefl _ hpos

end Representability

/-- Remark 2.1: "For `n > m` this is a non-trivial polynomial condition on the entries
of `M`, so it holds only on a set of Lebesgue measure zero (a set that randomly drawn payoffs
fall in with probability zero), and `A ↦ exp(A)` is a diffeomorphism (a smooth one-to-one map
whose inverse is also smooth) onto the entrywise positive matrices. Almost every game in which
the agent has more strategies than its opponent is therefore non-representable, whether or not
it has a dominated strategy."

The set of representable `n × m` matrices, as a subset of `ℝ^{n×m}` (flattened to
`ι × κ → ℝ`) with Lebesgue measure, is null when `n > m`. The proof differs from the paper's
sketch: the representable matrices are the range of the differentiable map `reprParam` on a
space of dimension `m + n(m - 1) < nm`, whose range has Hausdorff dimension at most
`m + n(m - 1)` (`Differentiable.dimH_range_le`), hence `nm`-dimensional Hausdorff measure,
which is Lebesgue measure, zero. For `m = 0` and `n ≥ 1` the set is empty. -/
theorem remark_2_1_null (h : Fintype.card κ < Fintype.card ι) :
    volume {A : ι × κ → ℝ | ConvRepresentable (Matrix.of fun i k => A (i, k))} = 0 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · have hι : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨i⟩ := hι
    convert measure_empty (μ := (volume : Measure (ι × κ → ℝ)))
    ext A
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨c, hc⟩
    obtain ⟨p, hp, _⟩ := hc i
    have := hp.2
    simp at this
  · set E := (κ → ℝ) × (ι → {k // k ≠ k₀} → ℝ)
    have hfin : Module.finrank ℝ E = Fintype.card κ + Fintype.card ι * (Fintype.card κ - 1) := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype]
      simp only [Module.finrank_fintype_fun_eq_card, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
      congr 2
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hlt : Module.finrank ℝ E < Fintype.card (ι × κ) := by
      rw [hfin, Fintype.card_prod]
      have hk : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.2 ⟨k₀⟩
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card κ = m + 1 := ⟨Fintype.card κ - 1, by omega⟩
      rw [hm] at h ⊢
      simp only [Nat.add_sub_cancel]
      nlinarith
    have hdim : dimH (range (reprParam (ι := ι) k₀)) < ((Fintype.card (ι × κ) : ℝ≥0) : ℝ≥0∞) := by
      refine (differentiable_reprParam k₀).dimH_range_le.trans_lt ?_
      rw [ENNReal.coe_natCast]
      exact_mod_cast hlt
    have h0 := hausdorffMeasure_of_dimH_lt hdim
    rw [NNReal.coe_natCast, hausdorffMeasure_pi_real] at h0
    exact measure_mono_null (subset_range_reprParam k₀) h0

/-- Remark 2.1: "Against the uniform opponent strategy every row of `A` earns expected
payoff 1." -/
theorem remark_2_1_uniform : exA *ᵥ unif3 = 1 := by
  funext i
  fin_cases i <;> simp [exA, unif3, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- After Proposition 3.2: "In the `3 × 3` game of Remark 2.1, the uniform opponent
strategy gives all three of the agent's pure strategies the same expected payoff". -/
theorem remark_2_1_equalises : Equalises exA unif3 := by
  intro i j
  rw [remark_2_1_uniform]
  rfl

/-- After Proposition 3.2: equal expected payoffs against `y` are "the agent's condition
for an interior rest point of the linear flow": with `y` uniform, the agent's linear replicator
field vanishes at every `x` with `Σ xᵢ = 1`. -/
theorem remark_2_1_rest_point_lin {x : Fin 3 → ℝ} (hx : ∑ i, x i = 1) :
    replicatorField (linFit exA unif3) x = 0 := by
  funext i
  simp only [replicatorField, linFit, remark_2_1_uniform, Pi.one_apply, mul_one, hx, sub_self,
    mul_zero, Pi.zero_apply]

/-- Remark 2.1: "No mixed strategy therefore weakly dominates another in `A`". -/
theorem remark_2_1_noMixedDominance : NoMixedDominance exA :=
  noMixedDominance_of_pos_equalises (fun _ => by norm_num [unif3]) remark_2_1_equalises

/-- Remark 2.1: "In `M = exp(A)`, however, the even mixture of the first two rows earns
`((1 + e²)/2, (1 + e²)/2, e)`". -/
theorem remark_2_1_even_mixture :
    ![1 / 2, 1 / 2, 0] ᵥ* expMat exA =
      ![(1 + Real.exp 1 ^ 2) / 2, (1 + Real.exp 1 ^ 2) / 2, Real.exp 1] := by
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [Real.exp_one_pow]; norm_num
  funext k
  fin_cases k <;> simp [exA, expMat, vecMul, dotProduct, Fin.sum_univ_three] <;>
    (try rw [h2]) <;> ring

/-- Remark 2.1: the even mixture "exceeds the third row `(e, e, e)` by `(e - 1)²/2` in
the first two entries and equals it in the third". -/
theorem remark_2_1_excess :
    expMat exA 2 = ![Real.exp 1, Real.exp 1, Real.exp 1] ∧
    ![1 / 2, 1 / 2, 0] ᵥ* expMat exA - expMat exA 2 =
      ![(Real.exp 1 - 1) ^ 2 / 2, (Real.exp 1 - 1) ^ 2 / 2, 0] := by
  have h3 : expMat exA 2 = ![Real.exp 1, Real.exp 1, Real.exp 1] := by
    funext k; fin_cases k <;> simp [exA, expMat]
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [Real.exp_one_pow]; norm_num
  refine ⟨h3, ?_⟩
  rw [remark_2_1_even_mixture, h3]
  funext k
  fin_cases k <;> simp <;> (try rw [h2]) <;> ring

/-- Remark 2.1: the even mixture of the first two rows weakly dominates the third row in
`M = exp(A)` (so condition (iii) of Proposition 2.2 fails). -/
theorem remark_2_1_mixedDominates : MixedDominates (expMat exA) ![1 / 2, 1 / 2, 0] ![0, 0, 1] := by
  have hrow : ![0, 0, 1] ᵥ* expMat exA = expMat exA 2 := by
    funext k; simp [vecMul, dotProduct, Fin.sum_univ_three]
  have E1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hgap : 0 < (Real.exp 1 - 1) * (Real.exp 1 - 1) := mul_pos (by linarith) (by linarith)
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [MixedDominates, hrow, remark_2_1_even_mixture, (remark_2_1_excess).1]
  refine ⟨fun k => ?_, 0, ?_⟩
  · fin_cases k <;> simp <;> linarith
  · simp
    linarith

/-- Remark 2.1: "`(e - 1)²/2 ≈ 1.48`". The value lies in `(1.4762, 1.4763)`, so `1.48`
is its correct rounding to two decimals. -/
theorem remark_2_1_excess_bounds :
    1.4762 < (Real.exp 1 - 1) ^ 2 / 2 ∧ (Real.exp 1 - 1) ^ 2 / 2 < 1.4763 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor <;> nlinarith

/-- Remark 2.1: "`Mu = 𝟏` forces `u₁ = u₂` and then `u₁(e - 1)² = 0`, so the unique
solution `u = (0, 0, e⁻¹)` puts all of its weight on one opponent action". -/
theorem remark_2_1_unique_solution (u : Fin 3 → ℝ) :
    expMat exA *ᵥ u = 1 ↔ u = ![0, 0, (Real.exp 1)⁻¹] := by
  set E := Real.exp 1 with hE
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 one_pos
  have h2 : Real.exp 2 = E ^ 2 := by rw [hE, Real.exp_one_pow]; norm_num
  have hrows : ∀ v : Fin 3 → ℝ, expMat exA *ᵥ v =
      ![v 0 + E ^ 2 * v 1 + E * v 2, E ^ 2 * v 0 + v 1 + E * v 2, E * v 0 + E * v 1 + E * v 2] := by
    intro v
    funext i
    fin_cases i <;> simp [exA, expMat, mulVec, dotProduct, Fin.sum_univ_three, h2, ← hE]
  rw [hrows]
  constructor
  · intro h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp at e0 e1 e2
    have hd : (1 - E ^ 2) * (u 0 - u 1) = 0 := by linear_combination e0 - e1
    have hne : 1 - E ^ 2 ≠ 0 := by nlinarith
    have h01 : u 0 = u 1 := by
      have := (mul_eq_zero.1 hd).resolve_left hne; linarith
    have hsq : (E - 1) ^ 2 * u 0 = 0 := by linear_combination e0 - e2 + (E ^ 2 - E) * h01
    have hne2 : (E - 1) ^ 2 ≠ 0 := by positivity
    have hu0 : u 0 = 0 := (mul_eq_zero.1 hsq).resolve_left hne2
    have hu1 : u 1 = 0 := by rw [← h01, hu0]
    have hu2 : u 2 = E⁻¹ := by
      rw [hu0, hu1] at e2
      field_simp
      linarith
    funext i
    fin_cases i <;> simp [hu0, hu1, hu2]
  · intro h
    rw [h]
    have hEpos : E ≠ 0 := by positivity
    funext i
    fin_cases i <;> simp [hEpos]

/-- Remark 2.1: "By Proposition 2.2, no conventional representation exists." -/
theorem remark_2_1_not_convRepresentable : ¬ ConvRepresentable exA := by
  intro h
  have h3 := ((prop_2_2_of_nonempty exA).out 1 3).1 h
  exact h3 _ ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩ _
    ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩
    remark_2_1_mixedDominates

/-- Remark 2.1: "For `n ≥ 3` an agent can have no dominated strategy of any kind and
still lack a conventional representation." "Square games are not exempt": the `3 × 3` example
has no weak dominance between mixed strategies in `A` and no conventional representation. -/
theorem remark_2_1_example : NoMixedDominance exA ∧ ¬ ConvRepresentable exA :=
  ⟨remark_2_1_noMixedDominance, remark_2_1_not_convRepresentable⟩

/-- Remark 2.1: "The direct computation agrees": the unique solution of `Mu = 𝟏` has
zero entries, "which no finite gauge vector `c` attains". -/
theorem remark_2_1_not_convRepresentable_direct : ¬ ConvRepresentable exA := by
  rw [convRepresentable_iff_exists_pos_solution]
  rintro ⟨u, hu, hMu⟩
  rw [remark_2_1_unique_solution] at hMu
  have := hu 0
  rw [hMu] at this
  simp at this

/-! ## Proposition 3.2 -/

namespace Representability

/-- After Proposition 3.2: "the difference of the two payoff rows is
`(R - T, S - P) = (-Δ₀, -Δ₁)`". -/
theorem toMatrix_row_sub (a : Payoffs) :
    (fun k => a.toMatrix 0 k - a.toMatrix 1 k) = ![-a.Δ₀, -a.Δ₁] := by
  funext k
  fin_cases k <;> simp [Payoffs.toMatrix, Payoffs.Δ₀, Payoffs.Δ₁]

/-- Proposition 3.2: the agent "fails Condition `𝒫ᵢ`: either `Δ₀Δ₁ < 0`, or
`Δ₀ = Δ₁ = 0`" (eq. (8)). -/
theorem not_condP_iff (a : Payoffs) :
    ¬ a.CondP ↔ (a.Δ₀ * a.Δ₁ < 0 ∨ (a.Δ₀ = 0 ∧ a.Δ₁ = 0)) := by
  simp only [Payoffs.CondP, not_or, not_and, not_lt, ne_eq, not_not]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · right
      have he := h2 heq
      rw [he] at heq
      have : a.Δ₁ = 0 := by nlinarith
      exact ⟨he.trans this, this⟩
  · rintro (h | ⟨h0, h1⟩)
    · exact ⟨h.le, fun h' => absurd h' h.ne⟩
    · exact ⟨by rw [h0, zero_mul], fun _ => by rw [h0, h1]⟩

/-- The row-difference form of Corollary 2.1 for `d = (-Δ₀, -Δ₁)`. -/
theorem rowDiff_iff (a : Payoffs) :
    ((∀ k, a.toMatrix 0 k - a.toMatrix 1 k = 0) ∨
      ((∃ k, 0 < a.toMatrix 0 k - a.toMatrix 1 k) ∧ ∃ k, a.toMatrix 0 k - a.toMatrix 1 k < 0)) ↔
      (a.Δ₀ * a.Δ₁ < 0 ∨ (a.Δ₀ = 0 ∧ a.Δ₁ = 0)) := by
  have hd := toMatrix_row_sub a
  have hk : ∀ k, a.toMatrix 0 k - a.toMatrix 1 k = ![-a.Δ₀, -a.Δ₁] k := fun k => congrFun hd k
  simp only [hk, Fin.forall_fin_two, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_eq_zero, Left.neg_pos_iff, Left.neg_neg_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inr h
    · left
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · linarith
      · nlinarith
      · nlinarith
      · linarith
  · rintro (h | h)
    · right
      rcases mul_neg_iff.1 h with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨Or.inr h1, Or.inl h0⟩
      · exact ⟨Or.inl h0, Or.inr h1⟩
    · exact Or.inl h

end Representability

/-- **Proposition 3.2** (Conventional representability is the complement of `𝒫ᵢ`). "For a
two-action agent with payoffs `(R, S, T, P)`, there exists `c ∈ ℝ²` such that both rows of
`A + 𝟏cᵀ` are entrywise logarithms of probability vectors, rendering the linear fitness, modulo
the gauge, an expected log-likelihood over opponent actions, if and only if the agent fails
Condition `𝒫ᵢ`: either `Δ₀Δ₁ < 0`, or `Δ₀ = Δ₁ = 0`."

Derived, as in the sentence after the proof, from Corollary 2.1 with `m = 2`
("since the difference of the two payoff rows is `(R - T, S - P) = (-Δ₀, -Δ₁)`"). The
consequence for `𝒟` and `ℰ` is `prop_3_2_consequence`; the paper's own proof is checked step by
step below and assembled in `prop_3_2_direct`. -/
theorem prop_3_2 (a : Payoffs) :
    (ConvRepresentable a.toMatrix ↔ ¬ a.CondP) ∧
      (¬ a.CondP ↔ (a.Δ₀ * a.Δ₁ < 0 ∨ (a.Δ₀ = 0 ∧ a.Δ₁ = 0))) := by
  refine ⟨?_, not_condP_iff a⟩
  rw [(cor_2_1 a.toMatrix).1, (cor_2_1 a.toMatrix).2, rowDiff_iff, not_condP_iff]

/-- Proposition 3.2: "Consequently `𝒟` is exactly the set of games in which some agent's
linear fitness [has] no conventional Bayesian representation, and on `ℰ` every agent's
does." (One word replaced in brackets.) -/
theorem prop_3_2_consequence (G : Game) :
    (G.InD ↔ ¬ ConvRepresentable G.A.toMatrix ∨ ¬ ConvRepresentable G.B.toMatrix) ∧
      (¬ G.InD ↔ ConvRepresentable G.A.toMatrix ∧ ConvRepresentable G.B.toMatrix) := by
  have hA := (prop_3_2 G.A).1
  have hB := (prop_3_2 G.B).1
  have hA' : ¬ ConvRepresentable G.A.toMatrix ↔ G.A.CondP := by rw [hA, not_not]
  have hB' : ¬ ConvRepresentable G.B.toMatrix ↔ G.B.CondP := by rw [hB, not_not]
  refine ⟨by rw [Game.InD, hA', hB'], by rw [Game.InD, hA, hB, not_or]⟩

namespace Representability

/-- Consistency of "weakly dominant pure strategy" (Section 2.4: "the conventional
representation exists if and only if the agent has no weakly dominant pure strategy
(Proposition 3.2)") with eq. (8): `𝒫ᵢ` holds iff one pure strategy weakly dominates the other in
the sense of Section 2.4 (entrywise `≥` with a strict entry), which is also the sense of
Appendix A, Part III. In particular the fully indifferent agent (`Δ₀ = Δ₁ = 0`) has no weakly
dominant pure strategy ("a fully indifferent agent has none", Appendix A, Part III). -/
theorem condP_iff_rowDominates (a : Payoffs) :
    a.CondP ↔ RowDominates a.toMatrix 0 1 ∨ RowDominates a.toMatrix 1 0 := by
  have h := (cor_2_1 a.toMatrix).1
  have h2 := (prop_3_2 a).1
  have : ¬ a.CondP ↔ ¬ (RowDominates a.toMatrix 0 1 ∨ RowDominates a.toMatrix 1 0) := by
    rw [← h2, h, not_or]
  exact not_iff_not.1 this

/-- Why weak dominance needs a strict entry. Section 2.4 and Appendix A, Part III define weak
dominance as entrywise `≥` "with at least one strict inequality", and under that definition
`condP_iff_rowDominates` holds. Without the strict entry, a fully indifferent agent
(`Δ₀ = Δ₁ = 0`) would have a weakly dominant pure strategy (each row is entrywise `≥` the
other) and is nevertheless representable, so the sentence of Section 2.4 "the conventional
representation exists if and only if the agent has no weakly dominant pure strategy
(Proposition 3.2)" uses the strict entry. -/
theorem indifferent_nonstrict_dominant (a : Payoffs) (h0 : a.Δ₀ = 0) (h1 : a.Δ₁ = 0) :
    ConvRepresentable a.toMatrix ∧ (∀ k, a.toMatrix 1 k ≤ a.toMatrix 0 k) ∧
      (∀ k, a.toMatrix 0 k ≤ a.toMatrix 1 k) ∧ ¬ a.CondP := by
  have hT : a.T = a.R := by simp only [Payoffs.Δ₀] at h0; linarith
  have hP : a.P = a.S := by simp only [Payoffs.Δ₁] at h1; linarith
  have hnot : ¬ a.CondP := (not_condP_iff a).2 (Or.inr ⟨h0, h1⟩)
  refine ⟨(prop_3_2 a).1.2 hnot, fun k => ?_, fun k => ?_, hnot⟩ <;>
    fin_cases k <;> simp [Payoffs.toMatrix, hT, hP]

/-! ### The steps of the paper's proof of Proposition 3.2 -/

/-- Proof of Proposition 3.2: "`det M = e^{R+P} - e^{S+T}`". -/
theorem det_expMat_toMatrix (a : Payoffs) :
    (expMat a.toMatrix).det = Real.exp (a.R + a.P) - Real.exp (a.S + a.T) := by
  rw [det_fin_two]
  simp [expMat, Payoffs.toMatrix, Real.exp_add]

/-- Proof of Proposition 3.2: "`det M` ... carries the sign of `Δ₁ - Δ₀`". -/
theorem sign_det_expMat_toMatrix (a : Payoffs) :
    SignType.sign (expMat a.toMatrix).det = SignType.sign (a.Δ₁ - a.Δ₀) := by
  rw [det_expMat_toMatrix]
  have key : a.Δ₁ - a.Δ₀ = (a.R + a.P) - (a.S + a.T) := by
    simp only [Payoffs.Δ₀, Payoffs.Δ₁]; ring
  rw [key]
  rcases lt_trichotomy (a.S + a.T) (a.R + a.P) with h | h | h
  · rw [sign_pos (sub_pos.2 (Real.exp_lt_exp.2 h)), sign_pos (sub_pos.2 h)]
  · rw [h, sub_self, sub_self]
  · rw [sign_neg (sub_neg.2 (Real.exp_lt_exp.2 h)), sign_neg (sub_neg.2 h)]

/-- Proof of Proposition 3.2: "If `Δ₀ ≠ Δ₁`, then `det M` ... is non-zero". -/
theorem det_ne_zero_of_ne (a : Payoffs) (h : a.Δ₀ ≠ a.Δ₁) : (expMat a.toMatrix).det ≠ 0 := by
  intro h0
  have := sign_det_expMat_toMatrix a
  rw [h0, sign_zero] at this
  have h' : a.Δ₁ - a.Δ₀ = 0 := sign_eq_zero_iff.1 this.symm
  exact h (by linarith)

/-- Proof of Proposition 3.2: "Cramer's rule gives `u₁ = (e^P - e^S)/det M` and
`u₂ = (e^R - e^T)/det M`" (when `Δ₀ ≠ Δ₁`): these are the unique solution of `Mu = 𝟏`. -/
theorem cramer_toMatrix (a : Payoffs) (h : a.Δ₀ ≠ a.Δ₁) (u : Fin 2 → ℝ) :
    expMat a.toMatrix *ᵥ u = 1 ↔
      u = ![(Real.exp a.P - Real.exp a.S) / (expMat a.toMatrix).det,
        (Real.exp a.R - Real.exp a.T) / (expMat a.toMatrix).det] := by
  have hdet := det_ne_zero_of_ne a h
  have hdet' : Real.exp a.R * Real.exp a.P - Real.exp a.S * Real.exp a.T ≠ 0 := by
    rw [det_expMat_toMatrix, Real.exp_add, Real.exp_add] at hdet
    exact hdet
  rw [det_expMat_toMatrix, Real.exp_add, Real.exp_add]
  have hmv : expMat a.toMatrix *ᵥ u =
      ![Real.exp a.R * u 0 + Real.exp a.S * u 1, Real.exp a.T * u 0 + Real.exp a.P * u 1] := by
    funext i
    fin_cases i <;> simp [expMat, Payoffs.toMatrix, mulVec, dotProduct, Fin.sum_univ_two]
  rw [hmv]
  constructor
  · intro hu
    have e0 := congrFun hu 0
    have e1 := congrFun hu 1
    simp at e0 e1
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [eq_div_iff hdet']
      linear_combination Real.exp a.P * e0 - Real.exp a.S * e1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [eq_div_iff hdet']
      linear_combination Real.exp a.R * e1 - Real.exp a.T * e0
  · intro hu
    rw [hu]
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.one_apply]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hdet']
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.one_apply]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hdet']
      ring

/-- Proof of Proposition 3.2: the numerators have "signs `sign(Δ₁)` and `sign(-Δ₀)`". -/
theorem sign_cramer_numerators (a : Payoffs) :
    SignType.sign (Real.exp a.P - Real.exp a.S) = SignType.sign a.Δ₁ ∧
      SignType.sign (Real.exp a.R - Real.exp a.T) = SignType.sign (-a.Δ₀) := by
  have key : ∀ x y : ℝ, SignType.sign (Real.exp x - Real.exp y) = SignType.sign (x - y) := by
    intro x y
    rcases lt_trichotomy y x with h | h | h
    · rw [sign_pos (sub_pos.2 (Real.exp_lt_exp.2 h)), sign_pos (sub_pos.2 h)]
    · rw [h, sub_self, sub_self]
    · rw [sign_neg (sub_neg.2 (Real.exp_lt_exp.2 h)), sign_neg (sub_neg.2 h)]
  refine ⟨?_, ?_⟩
  · rw [key]; rfl
  · rw [key]; simp [Payoffs.Δ₀]

/-- Proof of Proposition 3.2: "If `Δ₀ = Δ₁ = 0` the two rows of `M` coincide and the
single constraint `e^R u₁ + e^S u₂ = 1` [has] strictly positive solutions." (One word replaced
in brackets.) -/
theorem case_both_zero (a : Payoffs) (h0 : a.Δ₀ = 0) (h1 : a.Δ₁ = 0) :
    expMat a.toMatrix 0 = expMat a.toMatrix 1 ∧
      ∃ u : Fin 2 → ℝ, (∀ k, 0 < u k) ∧ expMat a.toMatrix *ᵥ u = 1 := by
  have hT : a.T = a.R := by simp only [Payoffs.Δ₀] at h0; linarith
  have hP : a.P = a.S := by simp only [Payoffs.Δ₁] at h1; linarith
  refine ⟨?_, ⟨fun _ => (Real.exp a.R + Real.exp a.S)⁻¹, fun _ => by positivity, ?_⟩⟩
  · funext k; fin_cases k <;> simp [expMat, Payoffs.toMatrix, hT, hP]
  · have hpos : Real.exp a.R + Real.exp a.S ≠ 0 := by positivity
    funext i
    fin_cases i <;> simp [expMat, Payoffs.toMatrix, mulVec, dotProduct, Fin.sum_univ_two, hT,
      hP] <;> field_simp

/-- Proof of Proposition 3.2: "If `Δ₀ = Δ₁ ≠ 0` the second row of `M` is `e^{Δ₀}` times
the first, so `Mu = 𝟏` would force `1 = e^{Δ₀}`: the system is inconsistent and no solution
exists, positive or otherwise." -/
theorem case_equal_nonzero (a : Payoffs) (h : a.Δ₀ = a.Δ₁) (h0 : a.Δ₀ ≠ 0) :
    expMat a.toMatrix 1 = Real.exp a.Δ₀ • expMat a.toMatrix 0 ∧
      ¬ ∃ u : Fin 2 → ℝ, expMat a.toMatrix *ᵥ u = 1 := by
  have hT : a.T = a.R + a.Δ₀ := by simp only [Payoffs.Δ₀]; ring
  have hP : a.P = a.S + a.Δ₀ := by rw [h]; simp only [Payoffs.Δ₁]; ring
  have hrow : expMat a.toMatrix 1 = Real.exp a.Δ₀ • expMat a.toMatrix 0 := by
    funext k
    fin_cases k <;> simp [expMat, Payoffs.toMatrix, hT, hP, Real.exp_add, mul_comm]
  refine ⟨hrow, ?_⟩
  rintro ⟨u, hu⟩
  have e0 := congrFun hu 0
  have e1 := congrFun hu 1
  have : (expMat a.toMatrix *ᵥ u) 1 = Real.exp a.Δ₀ * (expMat a.toMatrix *ᵥ u) 0 := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [show expMat a.toMatrix 1 k = Real.exp a.Δ₀ * expMat a.toMatrix 0 k from
        congrFun hrow k]
      ring
  rw [e0, e1] at this
  simp only [Pi.one_apply, mul_one] at this
  exact h0 (Real.exp_eq_one_iff _ |>.1 this.symm)

/-- Proof of Proposition 3.2: "If `Δ₀Δ₁ < 0`, the three signs `sign(Δ₁)`, `sign(-Δ₀)`,
`sign(Δ₁ - Δ₀)` coincide and `u > 0`." -/
theorem case_opposite (a : Payoffs) (h : a.Δ₀ * a.Δ₁ < 0) :
    ∃ u : Fin 2 → ℝ, (∀ k, 0 < u k) ∧ expMat a.toMatrix *ᵥ u = 1 := by
  have hne : a.Δ₀ ≠ a.Δ₁ := by intro he; rw [he] at h; nlinarith
  have hdet := det_expMat_toMatrix a
  obtain ⟨hn1, hn2⟩ := sign_cramer_numerators a
  have hsd := sign_det_expMat_toMatrix a
  refine ⟨_, ?_, (cramer_toMatrix a hne _).2 rfl⟩
  intro k
  rcases mul_neg_iff.1 h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · -- `Δ₀ > 0 > Δ₁`: all three signs negative
    have hd : (expMat a.toMatrix).det < 0 := by
      rw [← sign_eq_neg_one_iff, hsd, sign_eq_neg_one_iff]; linarith
    have n1 : Real.exp a.P - Real.exp a.S < 0 := by
      rw [← sign_eq_neg_one_iff, hn1, sign_eq_neg_one_iff]; exact h1
    have n2 : Real.exp a.R - Real.exp a.T < 0 := by
      rw [← sign_eq_neg_one_iff, hn2, sign_eq_neg_one_iff]; linarith
    fin_cases k
    · exact div_pos_of_neg_of_neg n1 hd
    · exact div_pos_of_neg_of_neg n2 hd
  · -- `Δ₀ < 0 < Δ₁`: all three signs positive
    have hd : 0 < (expMat a.toMatrix).det := by
      rw [← sign_eq_one_iff, hsd, sign_eq_one_iff]; linarith
    have n1 : 0 < Real.exp a.P - Real.exp a.S := by
      rw [← sign_eq_one_iff, hn1, sign_eq_one_iff]; exact h1
    have n2 : 0 < Real.exp a.R - Real.exp a.T := by
      rw [← sign_eq_one_iff, hn2, sign_eq_one_iff]; linarith
    fin_cases k
    · exact div_pos n1 hd
    · exact div_pos n2 hd

/-- Proof of Proposition 3.2: "If `Δ₀Δ₁ > 0`, the two numerators have opposite signs,
so no positive solution exists for either sign of the determinant." -/
theorem case_same_sign (a : Payoffs) (h : 0 < a.Δ₀ * a.Δ₁) :
    (Real.exp a.P - Real.exp a.S) * (Real.exp a.R - Real.exp a.T) < 0 ∧
      ¬ ∃ u : Fin 2 → ℝ, (∀ k, 0 < u k) ∧ expMat a.toMatrix *ᵥ u = 1 := by
  obtain ⟨hn1, hn2⟩ := sign_cramer_numerators a
  have hopp : (Real.exp a.P - Real.exp a.S) * (Real.exp a.R - Real.exp a.T) < 0 := by
    rcases mul_pos_iff.1 h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have n1 : 0 < Real.exp a.P - Real.exp a.S := by
        rw [← sign_eq_one_iff, hn1, sign_eq_one_iff]; exact h1
      have n2 : Real.exp a.R - Real.exp a.T < 0 := by
        rw [← sign_eq_neg_one_iff, hn2, sign_eq_neg_one_iff]; linarith
      exact mul_neg_of_pos_of_neg n1 n2
    · have n1 : Real.exp a.P - Real.exp a.S < 0 := by
        rw [← sign_eq_neg_one_iff, hn1, sign_eq_neg_one_iff]; exact h1
      have n2 : 0 < Real.exp a.R - Real.exp a.T := by
        rw [← sign_eq_one_iff, hn2, sign_eq_one_iff]; linarith
      exact mul_neg_of_neg_of_pos n1 n2
  refine ⟨hopp, ?_⟩
  rintro ⟨u, hu, hMu⟩
  rcases eq_or_ne a.Δ₀ a.Δ₁ with he | hne
  · exact (case_equal_nonzero a he (by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h)).2
      ⟨u, hMu⟩
  · have hu' := (cramer_toMatrix a hne u).1 hMu
    have p0 := hu 0
    have p1 := hu 1
    rw [hu'] at p0 p1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at p0 p1
    have := mul_pos p0 p1
    rw [div_mul_div_comm] at this
    have hsq : 0 < (expMat a.toMatrix).det * (expMat a.toMatrix).det :=
      mul_self_pos.2 (det_ne_zero_of_ne a hne)
    have := (div_pos_iff_of_pos_right hsq).1 this
    linarith

/-- Proof of Proposition 3.2: "If exactly one differential vanishes, `M` is invertible
and the unique solution has a zero component, a point mass excluded by the logarithm." -/
theorem case_one_zero (a : Payoffs) (h : (a.Δ₀ = 0 ∧ a.Δ₁ ≠ 0) ∨ (a.Δ₀ ≠ 0 ∧ a.Δ₁ = 0)) :
    (expMat a.toMatrix).det ≠ 0 ∧ (∃! u : Fin 2 → ℝ, expMat a.toMatrix *ᵥ u = 1) ∧
      ∀ u : Fin 2 → ℝ, expMat a.toMatrix *ᵥ u = 1 → u 0 = 0 ∨ u 1 = 0 := by
  have hne : a.Δ₀ ≠ a.Δ₁ := by
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0]; exact Ne.symm h1
    · rw [h1]; exact h0
  refine ⟨det_ne_zero_of_ne a hne, ⟨_, (cramer_toMatrix a hne _).2 rfl,
    fun v hv => (cramer_toMatrix a hne v).1 hv⟩, fun u hu => ?_⟩
  rw [cramer_toMatrix a hne] at hu
  rw [hu]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases h with ⟨h0, _⟩ | ⟨_, h1⟩
  · right
    have : a.T = a.R := by simp only [Payoffs.Δ₀] at h0; linarith
    simp [this]
  · left
    have : a.P = a.S := by simp only [Payoffs.Δ₁] at h1; linarith
    simp [this]

end Representability

/-- Proposition 3.2 assembled from the steps of the paper's proof (rather than from
Corollary 2.1): the case analysis on `(Δ₀, Δ₁)` of its proof. -/
theorem prop_3_2_direct (a : Payoffs) : ConvRepresentable a.toMatrix ↔ ¬ a.CondP := by
  rw [convRepresentable_iff_exists_pos_solution, not_condP_iff]
  constructor
  · intro hu
    by_contra hc
    rw [not_or] at hc
    obtain ⟨hc1, hc2⟩ := hc
    rcases lt_trichotomy (a.Δ₀ * a.Δ₁) 0 with hlt | heq | hgt
    · exact hc1 hlt
    · -- exactly one differential vanishes
      have hone : (a.Δ₀ = 0 ∧ a.Δ₁ ≠ 0) ∨ (a.Δ₀ ≠ 0 ∧ a.Δ₁ = 0) := by
        rcases mul_eq_zero.1 heq with h0 | h1
        · exact Or.inl ⟨h0, fun h1 => hc2 ⟨h0, h1⟩⟩
        · exact Or.inr ⟨fun h0 => hc2 ⟨h0, h1⟩, h1⟩
      obtain ⟨u, hpos, hMu⟩ := hu
      rcases (case_one_zero a hone).2.2 u hMu with h | h
      · exact (hpos 0).ne' h
      · exact (hpos 1).ne' h
    · exact (case_same_sign a hgt).2 hu
  · rintro (h | ⟨h0, h1⟩)
    · exact case_opposite a h
    · exact (case_both_zero a h0 h1).2

end DominanceInversion

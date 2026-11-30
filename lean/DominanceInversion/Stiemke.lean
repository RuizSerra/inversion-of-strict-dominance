import DominanceInversion.Defs

/-!
# Stiemke's lemma

The proof of Proposition 2.2 (Section 2.4) cites Stiemke's lemma (reference [23] of the
paper): "for any real matrix `K` exactly one of two alternatives holds: `Kz = 0` for some `z`
with every entry strictly positive, or `λᵀK` is entrywise non-negative and non-zero for some
vector `λ`". Mathlib does not contain it. This file proves it for a real matrix with arbitrary
finite row and column index types, from the separation theorem
`geometric_hahn_banach_open` (an open convex set and a disjoint convex set are separated by a
continuous linear functional) and the identification of the annihilator of `ker K` with the
row space of `K` (`LinearMap.range_dualMap_eq_dualAnnihilator_ker`).

Contents:
* `Stiemke.not_both`: the two alternatives exclude each other.
* `Stiemke.first_or_second`: at least one alternative holds.
* `stiemke`: exactly one holds (`Xor`).
* `stiemke_iff`: the first alternative holds iff the second fails.

Conventions: `K : Matrix ι κ ℝ`, `z : κ → ℝ` (a column vector), `l : ι → ℝ` (the paper's `λ`),
`K *ᵥ z` is `Kz` and `l ᵥ* K` is `λᵀK`.
-/

open Set Matrix

namespace DominanceInversion

namespace Stiemke

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The two alternatives of Stiemke's lemma exclude each other: if `Kz = 0` with `z > 0`
entrywise and `λᵀK ≥ 0` entrywise, then `λᵀK = 0`, because
`0 = λ ⬝ (Kz) = (λᵀK) ⬝ z` and every summand of the last sum is non-negative. -/
theorem not_both (K : Matrix ι κ ℝ) :
    (∃ z : κ → ℝ, (∀ k, 0 < z k) ∧ K *ᵥ z = 0) →
      ¬ ∃ l : ι → ℝ, (∀ k, 0 ≤ (l ᵥ* K) k) ∧ l ᵥ* K ≠ 0 := by
  rintro ⟨z, hz, hKz⟩ ⟨l, hl, hne⟩
  apply hne
  have hdot : (l ᵥ* K) ⬝ᵥ z = 0 := by
    rw [← Matrix.dotProduct_mulVec, hKz, dotProduct_zero]
  have hterm : ∀ k ∈ Finset.univ, 0 ≤ (l ᵥ* K) k * z k :=
    fun k _ => mul_nonneg (hl k) (hz k).le
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hdot
  funext k
  have hk := hzero k (Finset.mem_univ k)
  rcases mul_eq_zero.1 hk with h | h
  · exact h
  · exact absurd h (hz k).ne'

/-- A linear functional on `ι → ℝ` is a dot product with the vector of its values on the
standard basis. -/
theorem dual_apply_eq_dotProduct [DecidableEq ι] (φ : Module.Dual ℝ (ι → ℝ)) (v : ι → ℝ) :
    φ v = v ⬝ᵥ (fun i => φ (fun j => if i = j then 1 else 0)) := by
  rw [LinearMap.pi_apply_eq_sum_univ φ v]
  simp [dotProduct, smul_eq_mul]

/-- At least one alternative of Stiemke's lemma holds. If no strictly positive vector lies in
`ker K`, the open positive orthant and the subspace `ker K` are disjoint convex sets, the first
open; a separating functional vanishes on `ker K` and is strictly positive on the orthant. A
functional vanishing on `ker K` is `z ↦ (λᵀK) ⬝ z` for some `λ`, and positivity on the
orthant makes `λᵀK` entrywise non-negative and non-zero. -/
theorem first_or_second (K : Matrix ι κ ℝ) :
    (∃ z : κ → ℝ, (∀ k, 0 < z k) ∧ K *ᵥ z = 0) ∨
      ∃ l : ι → ℝ, (∀ k, 0 ≤ (l ᵥ* K) k) ∧ l ᵥ* K ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hfirst, hsecond⟩ := hcon
  -- the open positive orthant and the kernel
  set s : Set (κ → ℝ) := Set.pi univ (fun _ => Ioi (0 : ℝ)) with hs_def
  set t : Set (κ → ℝ) := (LinearMap.ker K.mulVecLin : Set (κ → ℝ)) with ht_def
  have hs_open : IsOpen s := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioi)
  have hs_conv : Convex ℝ s := convex_pi (fun _ _ => convex_Ioi 0)
  have ht_conv : Convex ℝ t := (LinearMap.ker K.mulVecLin).convex
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    intro z hzs hzt
    have hz : ∀ k, 0 < z k := fun k => hzs k (mem_univ k)
    have hKz : K *ᵥ z = 0 := by
      simpa [ht_def, Matrix.mulVecLin_apply] using hzt
    exact hfirst z hz hKz
  obtain ⟨f, u, hfs, hft⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
  -- `u ≤ 0` since `0 ∈ ker K`
  have hu : u ≤ 0 := by
    have := hft 0 (by simp [ht_def])
    simpa using this
  -- `f` vanishes on `ker K`
  have hfker : ∀ b ∈ t, f b = 0 := by
    intro b hb
    by_contra hne
    have hmem : ((u - 1) / f b) • b ∈ t := by
      simpa [ht_def] using (LinearMap.ker K.mulVecLin).smul_mem ((u - 1) / f b) hb
    have := hft _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  -- the functional `g = -f`, as an element of the algebraic dual
  set g : Module.Dual ℝ (κ → ℝ) := -(f : (κ → ℝ) →ₗ[ℝ] ℝ) with hg_def
  have hg_ann : g ∈ (LinearMap.ker K.mulVecLin).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro b hb
    simp [hg_def, hfker b hb]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hg_ann
  obtain ⟨φ, hφ⟩ := hg_ann
  set l : ι → ℝ := fun i => φ (fun j => if i = j then 1 else 0) with hl_def
  have hgz : ∀ z, g z = (l ᵥ* K) ⬝ᵥ z := by
    intro z
    rw [← hφ, LinearMap.dualMap_apply, dual_apply_eq_dotProduct φ, Matrix.mulVecLin_apply,
      dotProduct_comm, Matrix.dotProduct_mulVec]
  -- `g` is strictly positive on the orthant
  have hgpos : ∀ z : κ → ℝ, (∀ k, 0 < z k) → 0 < (l ᵥ* K) ⬝ᵥ z := by
    intro z hz
    have hzs : z ∈ s := fun k _ => hz k
    have h1 := hfs z hzs
    have h2 : g z = -f z := by simp [hg_def]
    rw [← hgz, h2]
    linarith
  set w := l ᵥ* K with hw_def
  have hsum : 0 < w ⬝ᵥ (fun _ => (1 : ℝ)) := hgpos _ (fun _ => one_pos)
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hsum
    exact lt_irrefl _ hsum
  have hw_nonneg : ∀ k, 0 ≤ w k := by
    intro k
    by_contra hneg
    push Not at hneg
    set S := w ⬝ᵥ (fun _ => (1 : ℝ)) with hS
    set ε : ℝ := -w k / (2 * S) with hε
    have hεpos : 0 < ε := div_pos (by linarith) (by linarith)
    have hz : ∀ j, 0 < (Pi.single k 1 + ε • (fun _ => (1 : ℝ)) : κ → ℝ) j := by
      intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      have : 0 ≤ (Pi.single k (1 : ℝ) : κ → ℝ) j := by
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      linarith
    have hpos := hgpos _ hz
    rw [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, ← hS] at hpos
    have : ε * S = -w k / 2 := by
      rw [hε]; field_simp
    linarith
  exact hw_ne (hsecond l hw_nonneg)

end Stiemke

/-- **Stiemke's lemma**, as quoted in the proof of Proposition 2.2 (Section 2.4): "for
any real matrix `K` exactly one of two alternatives holds: `Kz = 0` for some `z` with every
entry strictly positive, or `λᵀK` is entrywise non-negative and non-zero for some vector `λ`."

Proved for every real matrix with finite row and column index types (including empty ones). -/
theorem stiemke {ι κ : Type*} [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) :
    Xor (∃ z : κ → ℝ, (∀ k, 0 < z k) ∧ K *ᵥ z = 0)
      (∃ l : ι → ℝ, (∀ k, 0 ≤ (l ᵥ* K) k) ∧ l ᵥ* K ≠ 0) := by
  rcases Stiemke.first_or_second K with h | h
  · exact Or.inl ⟨h, Stiemke.not_both K h⟩
  · exact Or.inr ⟨h, fun h' => Stiemke.not_both K h' h⟩

/-- Stiemke's lemma in the form used in the proof of Proposition 2.2: the first alternative
holds if and only if the second fails. -/
theorem stiemke_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) :
    (∃ z : κ → ℝ, (∀ k, 0 < z k) ∧ K *ᵥ z = 0) ↔
      ¬ ∃ l : ι → ℝ, (∀ k, 0 ≤ (l ᵥ* K) k) ∧ l ᵥ* K ≠ 0 :=
  ⟨Stiemke.not_both K, fun h => (Stiemke.first_or_second K).resolve_right h⟩

end DominanceInversion

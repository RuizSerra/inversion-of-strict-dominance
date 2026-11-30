import DominanceInversion.Softplus

/-!
# Log-odds coordinates (Section 3.1, Proposition 3.1)

The scalar log-odds map `ℓ(x) = ln(x₁/x₂)` of Section 3.1 and its extension `ℓ̄` to the closed
simplex `𝓢₂` (Proposition 3.1). Strategy 1 of the paper is index `0` of `Fin 2`.

* `LogOdds.lodds`, `LogOdds.sig`: the formula `ln(x₁/x₂)` on `ℝ²` and its inverse
  `v ↦ (σ(v), 1 - σ(v))` ("the inverse is the sigmoid", Section 3.1).
* `LogOdds.ell`, `LogOdds.ellHomeo`: `ℓ : 𝓢°₂ → ℝ` is a homeomorphism onto `ℝ` ("the open simplex
  `𝓢°₂` maps onto the whole real line", Section 3.1).
* `LogOdds.ellBar`: the map `ℓ̄ : 𝓢₂ → [-∞, ∞]` of Proposition 3.1, by its printed formula;
  `LogOdds.ellBarHomeo`, `LogOdds.ellBarHomeo_apply`: it is a homeomorphism;
  `LogOdds.ellBar_incl`: it extends `ℓ`; `LogOdds.ellBar_bijective`.
* `LogOdds.eq_ellBar_of_continuous`, `LogOdds.existsUnique_continuous_extension`: `ℓ̄` is the
  unique continuous extension of `ℓ` to `𝓢₂`.
* `prop_3_1`: Proposition 3.1, "extends to a unique continuous map `ℓ̄` ... which is a
  homeomorphism".
* `LogOdds.ellBarSwap`, `prop_3_1_not_unique`: why the uniqueness in Proposition 3.1 is among
  continuous maps: exchanging the two boundary values of `ℓ̄` gives a second bijective, but not
  continuous, extension.
* `LogOdds.tendsto_ell_atTop_iff`, `LogOdds.tendsto_ell_atBot_iff`,
  `LogOdds.tendsto_incl_iff_atTop`, `LogOdds.tendsto_incl_iff_atBot`: the last sentence of the
  proof of Proposition 3.1, "Any trajectory that diverges to infinity in these coordinates
  therefore maps to a boundary equilibrium": `v → +∞` iff `x₁ → 1`, `v → -∞` iff `x₁ → 0`.
-/

open Set Filter Topology

namespace DominanceInversion

namespace LogOdds

/-! ### The formula and its inverse on `ℝ²` -/

/-- The formula `ln(x₁/x₂)` of Proposition 3.1, as a function on all of `ℝ²`. It is only used
at points of the open simplex, where both coordinates are positive. -/
noncomputable def lodds (x : Fin 2 → ℝ) : ℝ := Real.log (x 0 / x 1)

/-- The inverse of the log-odds map (Section 3.1): `v ↦ (σ(v), 1 - σ(v))`. -/
noncomputable def sig (v : ℝ) : Fin 2 → ℝ := ![Real.sigmoid v, 1 - Real.sigmoid v]

@[simp] lemma sig_apply_zero (v : ℝ) : sig v 0 = Real.sigmoid v := rfl

@[simp] lemma sig_apply_one (v : ℝ) : sig v 1 = 1 - Real.sigmoid v := rfl

lemma mem_openSimplex_iff {x : Fin 2 → ℝ} :
    x ∈ openSimplex (Fin 2) ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 = 1 := by
  simp [openSimplex, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

lemma mem_closedSimplex_iff {x : Fin 2 → ℝ} :
    x ∈ closedSimplex (Fin 2) ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 := by
  simp [closedSimplex, Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

lemma sig_mem (v : ℝ) : sig v ∈ openSimplex (Fin 2) :=
  mem_openSimplex_iff.2 ⟨Real.sigmoid_pos v, by simp [Real.sigmoid_lt_one v], by simp⟩

lemma lodds_eq_log_sub {x : Fin 2 → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) :
    lodds x = Real.log (x 0) - Real.log (x 1) :=
  Real.log_div h0.ne' h1.ne'

@[simp] lemma lodds_sig (v : ℝ) : lodds (sig v) = v := by
  have h1 : 0 < 1 - Real.sigmoid v := by linarith [Real.sigmoid_lt_one v]
  rw [lodds_eq_log_sub (Real.sigmoid_pos v) h1]
  exact log_sigmoid_sub_log_one_sub v

/-- `σ(ln(x₁/x₂)) = x₁` on the open simplex. -/
lemma sigmoid_lodds {x : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2)) :
    Real.sigmoid (lodds x) = x 0 := by
  obtain ⟨h0, h1, hs⟩ := mem_openSimplex_iff.1 hx
  have he : 1 + (x 0 / x 1)⁻¹ = (x 0)⁻¹ := by
    field_simp
    linarith
  rw [Real.sigmoid_def, lodds, Real.exp_neg, Real.exp_log (div_pos h0 h1), he, inv_inv]

lemma sig_lodds {x : Fin 2 → ℝ} (hx : x ∈ openSimplex (Fin 2)) : sig (lodds x) = x := by
  have h := sigmoid_lodds hx
  obtain ⟨-, -, hs⟩ := mem_openSimplex_iff.1 hx
  funext i
  fin_cases i
  · simpa using h
  · simp only [Fin.mk_one, sig_apply_one, h]
    linarith

lemma continuous_sig : Continuous sig := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_sigmoid
  · exact continuous_const.sub continuous_sigmoid

/-! ### The open simplex: `ℓ : 𝓢°₂ → ℝ` -/

/-- The scalar log-odds map `ℓ : 𝓢°₂ → ℝ`, `ℓ(x) = ln(x₁/x₂)` (Section 3.1, Proposition 3.1). -/
noncomputable def ell (x : openSimplex (Fin 2)) : ℝ := Real.log (x.1 0 / x.1 1)

lemma ell_eq_lodds (x : openSimplex (Fin 2)) : ell x = lodds x.1 := rfl

lemma continuous_ell : Continuous ell := by
  have hc : Continuous fun x : openSimplex (Fin 2) => x.1 0 / x.1 1 :=
    ((continuous_apply 0).comp continuous_subtype_val).div
      ((continuous_apply 1).comp continuous_subtype_val) fun x => (x.2.1 1).ne'
  exact hc.log fun x => (div_pos (x.2.1 0) (x.2.1 1)).ne'

/-- Section 3.1: "the open simplex `𝓢°₂` maps onto the whole real line `ℝ`": `ℓ` is a
homeomorphism `𝓢°₂ ≃ ℝ` whose inverse is `v ↦ (σ(v), 1 - σ(v))`. -/
noncomputable def ellHomeo : openSimplex (Fin 2) ≃ₜ ℝ where
  toFun := ell
  invFun v := ⟨sig v, sig_mem v⟩
  left_inv x := Subtype.ext (sig_lodds x.2)
  right_inv v := lodds_sig v
  continuous_toFun := continuous_ell
  continuous_invFun := continuous_sig.subtype_mk _

@[simp] lemma ellHomeo_apply (x : openSimplex (Fin 2)) : ellHomeo x = ell x := rfl

@[simp] lemma ellHomeo_symm_apply (v : ℝ) : (ellHomeo.symm v : Fin 2 → ℝ) = sig v := rfl

/-! ### The closed simplex: `ℓ̄ : 𝓢₂ → [-∞, ∞]` -/

/-- The inclusion `𝓢°₂ ⊆ 𝓢₂`. -/
def incl (x : openSimplex (Fin 2)) : closedSimplex (Fin 2) :=
  ⟨x.1, fun i => (x.2.1 i).le, x.2.2⟩

@[simp] lemma incl_val (x : openSimplex (Fin 2)) : (incl x : Fin 2 → ℝ) = x.1 := rfl

lemma closed_le_one (x : closedSimplex (Fin 2)) : x.1 0 ≤ 1 := by
  obtain ⟨-, h1, hs⟩ := mem_closedSimplex_iff.1 x.2
  linarith

/-- The closed simplex `𝓢₂` is the segment `[0, 1]`, by `x ↦ x₁`. -/
noncomputable def firstCoord : closedSimplex (Fin 2) ≃ₜ Icc (0 : ℝ) 1 where
  toFun x := ⟨x.1 0, (mem_closedSimplex_iff.1 x.2).1, closed_le_one x⟩
  invFun t := ⟨![t.1, 1 - t.1], mem_closedSimplex_iff.2 ⟨t.2.1, by simp [t.2.2], by simp⟩⟩
  left_inv x := by
    obtain ⟨-, -, hs⟩ := mem_closedSimplex_iff.1 x.2
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  right_inv t := rfl
  continuous_toFun := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_subtype_val
    · exact continuous_const.sub continuous_subtype_val

@[simp] lemma firstCoord_apply (x : closedSimplex (Fin 2)) : (firstCoord x : ℝ) = x.1 0 := rfl

/-- The sigmoid extended to `[-∞, ∞]` by its limits: `σ̄(-∞) = 0`, `σ̄(v) = σ(v)`,
`σ̄(+∞) = 1`. -/
noncomputable def sigBar (v : EReal) : ℝ :=
  if v = ⊥ then 0 else if v = ⊤ then 1 else Real.sigmoid v.toReal

@[simp] lemma sigBar_bot : sigBar ⊥ = 0 := by simp [sigBar]

@[simp] lemma sigBar_top : sigBar ⊤ = 1 := by simp [sigBar]

@[simp] lemma sigBar_coe (v : ℝ) : sigBar v = Real.sigmoid v := by simp [sigBar]

lemma sigBar_mem (v : EReal) : sigBar v ∈ Icc (0 : ℝ) 1 := by
  induction v using EReal.rec with
  | bot => simp
  | coe v => simp [Real.sigmoid_nonneg, Real.sigmoid_le_one]
  | top => simp

lemma sigBar_strictMono : StrictMono sigBar := by
  intro a b hab
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => exact absurd hab (lt_irrefl _)
    | coe b => simp [Real.sigmoid_pos]
    | top => simp
  | coe a =>
    induction b using EReal.rec with
    | bot => exact absurd hab not_lt_bot
    | coe b => simpa [Real.sigmoid_lt_iff] using hab
    | top => simp [Real.sigmoid_lt_one]
  | top => exact absurd hab not_top_lt

/-- `σ̄` as a map into `[0, 1]`. -/
noncomputable def sigBarIcc (v : EReal) : Icc (0 : ℝ) 1 := ⟨sigBar v, sigBar_mem v⟩

lemma sigBarIcc_strictMono : StrictMono sigBarIcc := fun _ _ h => sigBar_strictMono h

lemma sigBarIcc_surjective : Function.Surjective sigBarIcc := by
  rintro ⟨t, h0, h1⟩
  rcases h0.eq_or_lt with rfl | h0
  · exact ⟨⊥, Subtype.ext (by simp [sigBarIcc])⟩
  rcases h1.eq_or_lt with rfl | h1
  · exact ⟨⊤, Subtype.ext (by simp [sigBarIcc])⟩
  have hm : ![t, 1 - t] ∈ openSimplex (Fin 2) :=
    mem_openSimplex_iff.2 ⟨h0, by simp [h1], by simp⟩
  refine ⟨(lodds ![t, 1 - t] : EReal), Subtype.ext ?_⟩
  simp only [sigBarIcc, sigBar_coe]
  exact sigmoid_lodds hm

/-- `[-∞, ∞] ≅ [0, 1]` as ordered sets, by `σ̄`. -/
noncomputable def sigBarIso : EReal ≃o Icc (0 : ℝ) 1 :=
  StrictMono.orderIsoOfSurjective sigBarIcc sigBarIcc_strictMono sigBarIcc_surjective

/-- The map `ℓ̄ : 𝓢₂ → [-∞, ∞]` of Proposition 3.1, by its printed formula:
`ℓ̄(x) = -∞` if `x₁ = 0`, `ln(x₁/x₂)` if `x₁ ∈ (0, 1)`, `+∞` if `x₁ = 1`. On `𝓢₂` the first
coordinate lies in `[0, 1]`, so the three cases are exhaustive. -/
noncomputable def ellBar (x : closedSimplex (Fin 2)) : EReal :=
  if x.1 0 = 0 then ⊥ else if x.1 0 = 1 then ⊤ else ((Real.log (x.1 0 / x.1 1) : ℝ) : EReal)

/-- The printed formula, first case: `ℓ̄(x) = -∞` if `x₁ = 0`. -/
lemma ellBar_of_eq_zero {x : closedSimplex (Fin 2)} (h : x.1 0 = 0) : ellBar x = ⊥ := by
  simp [ellBar, h]

/-- The printed formula, second case: `ℓ̄(x) = ln(x₁/x₂)` if `x₁ ∈ (0, 1)`. -/
lemma ellBar_of_mem_Ioo {x : closedSimplex (Fin 2)} (h : x.1 0 ∈ Ioo (0 : ℝ) 1) :
    ellBar x = ((Real.log (x.1 0 / x.1 1) : ℝ) : EReal) := by
  simp [ellBar, h.1.ne', h.2.ne]

/-- The printed formula, third case: `ℓ̄(x) = +∞` if `x₁ = 1`. -/
lemma ellBar_of_eq_one {x : closedSimplex (Fin 2)} (h : x.1 0 = 1) : ellBar x = ⊤ := by
  simp [ellBar, h]

/-- In the interior case of the formula the point lies in the open simplex. -/
lemma mem_openSimplex_of_ne {x : closedSimplex (Fin 2)} (h0 : x.1 0 ≠ 0) (h1 : x.1 0 ≠ 1) :
    x.1 ∈ openSimplex (Fin 2) := by
  obtain ⟨hx0, hx1, hs⟩ := mem_closedSimplex_iff.1 x.2
  refine mem_openSimplex_iff.2 ⟨lt_of_le_of_ne hx0 (Ne.symm h0), ?_, hs⟩
  have : x.1 0 < 1 := lt_of_le_of_ne (closed_le_one x) h1
  linarith

lemma sigBar_ellBar (x : closedSimplex (Fin 2)) : sigBar (ellBar x) = x.1 0 := by
  unfold ellBar
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · rw [sigBar_coe]
    exact sigmoid_lodds (mem_openSimplex_of_ne h0 h1)

/-- `ℓ̄` as a homeomorphism `𝓢₂ ≃ [-∞, ∞]`, built as `𝓢₂ ≅ [0, 1] ≅ [-∞, ∞]`; it agrees with
the printed formula (`ellBarHomeo_apply`). -/
noncomputable def ellBarHomeo : closedSimplex (Fin 2) ≃ₜ EReal :=
  firstCoord.trans sigBarIso.symm.toHomeomorph

/-- The homeomorphism `ellBarHomeo` is the map `ℓ̄` of the printed formula. -/
theorem ellBarHomeo_apply (x : closedSimplex (Fin 2)) : ellBarHomeo x = ellBar x := by
  show sigBarIso.symm (firstCoord x) = ellBar x
  rw [OrderIso.symm_apply_eq]
  apply Subtype.ext
  show x.1 0 = sigBar (ellBar x)
  rw [sigBar_ellBar]

lemma coe_ellBarHomeo : ⇑ellBarHomeo = ellBar := funext ellBarHomeo_apply

lemma ellBar_bijective : Function.Bijective ellBar :=
  coe_ellBarHomeo ▸ ellBarHomeo.bijective

lemma continuous_ellBar : Continuous ellBar :=
  coe_ellBarHomeo ▸ ellBarHomeo.continuous

/-- `ℓ̄` extends `ℓ`. -/
theorem ellBar_incl (x : openSimplex (Fin 2)) : ellBar (incl x) = (ell x : EReal) := by
  obtain ⟨h0, h1, hs⟩ := mem_openSimplex_iff.1 x.2
  have h0' : x.1 0 ≠ 0 := h0.ne'
  have h1' : x.1 0 ≠ 1 := by intro h; linarith
  simp [ellBar, incl, h0', h1', ell]

lemma ellBarHomeo_symm_coe (v : ℝ) : ellBarHomeo.symm (v : EReal) = incl (ellHomeo.symm v) := by
  apply ellBarHomeo.injective
  rw [ellBarHomeo.apply_symm_apply, ellBarHomeo_apply, ellBar_incl]
  simp [ell_eq_lodds]

/-- The boundary values of `ℓ̄`: `ℓ̄(x) = +∞` exactly at `x₁ = 1`. -/
theorem ellBar_eq_top_iff (x : closedSimplex (Fin 2)) : ellBar x = ⊤ ↔ x.1 0 = 1 := by
  unfold ellBar
  split_ifs with h0 h1 <;> simp_all

/-- The boundary values of `ℓ̄`: `ℓ̄(x) = -∞` exactly at `x₁ = 0`. -/
theorem ellBar_eq_bot_iff (x : closedSimplex (Fin 2)) : ellBar x = ⊥ ↔ x.1 0 = 0 := by
  unfold ellBar
  split_ifs with h0 h1 <;> simp_all

/-- On `𝓢₂`, `x₁ = 1` iff `x` is the vertex `e₁ = (1, 0)` (pure Strategy 1). -/
lemma eq_single_zero_iff (x : closedSimplex (Fin 2)) :
    x.1 = Pi.single 0 1 ↔ x.1 0 = 1 := by
  obtain ⟨-, -, hs⟩ := mem_closedSimplex_iff.1 x.2
  constructor
  · intro h; rw [h]; simp
  · intro h
    funext i
    fin_cases i
    · simpa using h
    · simp only [Fin.mk_one]
      rw [Pi.single_eq_of_ne (by decide)]
      linarith

/-- On `𝓢₂`, `x₁ = 0` iff `x` is the vertex `e₂ = (0, 1)` (pure Strategy 2). -/
lemma eq_single_one_iff (x : closedSimplex (Fin 2)) :
    x.1 = Pi.single 1 1 ↔ x.1 0 = 0 := by
  obtain ⟨-, -, hs⟩ := mem_closedSimplex_iff.1 x.2
  constructor
  · intro h; rw [h]; simp
  · intro h
    funext i
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [Pi.single_eq_of_ne (by decide)]
      exact h
    · simp only [Fin.mk_one, Pi.single_eq_same]
      linarith

/-! ### Uniqueness: continuous extensions -/

/-- `ℝ` is dense in `[-∞, ∞]`. -/
lemma denseRange_coe_ereal : DenseRange ((↑) : ℝ → EReal) := by
  rw [DenseRange, dense_iff_closure_eq, eq_univ_iff_forall]
  intro p
  induction p using EReal.rec with
  | bot =>
    exact mem_closure_of_tendsto EReal.tendsto_coe_atBot
      (Eventually.of_forall fun v => mem_range_self v)
  | coe v => exact subset_closure (mem_range_self v)
  | top =>
    exact mem_closure_of_tendsto EReal.tendsto_coe_atTop
      (Eventually.of_forall fun v => mem_range_self v)

/-- Any continuous map `𝓢₂ → [-∞, ∞]` that agrees with `ℓ` on the open simplex is `ℓ̄`. -/
theorem eq_ellBar_of_continuous (L : closedSimplex (Fin 2) → EReal) (hL : Continuous L)
    (hext : ∀ x : openSimplex (Fin 2), L (incl x) = (ell x : EReal)) : L = ellBar := by
  have key : L ∘ ellBarHomeo.symm = id := by
    refine Continuous.ext_on denseRange_coe_ereal (hL.comp ellBarHomeo.symm.continuous)
      continuous_id ?_
    rintro p ⟨v, rfl⟩
    simp only [Function.comp_apply, id, ellBarHomeo_symm_coe, hext]
    simp [ell_eq_lodds]
  funext x
  have := congrFun key (ellBarHomeo x)
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply, id] at this
  rw [this, ellBarHomeo_apply]

/-- `ℓ̄` is the unique continuous extension of `ℓ` to the closed simplex. -/
theorem existsUnique_continuous_extension :
    ∃! L : closedSimplex (Fin 2) → EReal,
      Continuous L ∧ ∀ x : openSimplex (Fin 2), L (incl x) = (ell x : EReal) :=
  ⟨ellBar, ⟨continuous_ellBar, ellBar_incl⟩, fun L hL => eq_ellBar_of_continuous L hL.1 hL.2⟩

/-! ### Uniqueness among bijective maps fails -/

/-- The involution of `[-∞, ∞]` that exchanges `+∞` and `-∞` and fixes `ℝ`. -/
noncomputable def swapEnds (v : EReal) : EReal := if v = ⊤ then ⊥ else if v = ⊥ then ⊤ else v

lemma swapEnds_involutive : Function.Involutive swapEnds := by
  intro v
  induction v using EReal.rec with
  | bot => simp [swapEnds]
  | coe v => simp [swapEnds]
  | top => simp [swapEnds]

/-- `ℓ̄` with its two boundary values exchanged: `-∞ ↔ +∞`. -/
noncomputable def ellBarSwap (x : closedSimplex (Fin 2)) : EReal :=
  if x.1 0 = 0 then ⊤ else if x.1 0 = 1 then ⊥ else ((Real.log (x.1 0 / x.1 1) : ℝ) : EReal)

lemma ellBarSwap_eq : ellBarSwap = swapEnds ∘ ellBar := by
  funext x
  simp only [ellBarSwap, Function.comp_apply, ellBar]
  split_ifs <;> simp_all [swapEnds]

lemma ellBarSwap_bijective : Function.Bijective ellBarSwap :=
  ellBarSwap_eq ▸ swapEnds_involutive.bijective.comp ellBar_bijective

lemma ellBarSwap_incl (x : openSimplex (Fin 2)) : ellBarSwap (incl x) = (ell x : EReal) := by
  rw [ellBarSwap_eq, Function.comp_apply, ellBar_incl]
  simp [swapEnds]

/-- The vertex `e₁ = (1, 0)` of `𝓢₂`. -/
def vertexOne : closedSimplex (Fin 2) :=
  ⟨Pi.single 0 1, mem_closedSimplex_iff.2 ⟨by simp, by simp, by simp⟩⟩

lemma ellBarSwap_ne_ellBar : ellBarSwap ≠ ellBar := by
  intro h
  have := congrFun h vertexOne
  simp [ellBarSwap, ellBar, vertexOne] at this

/-- The second bijective extension is not continuous. -/
lemma not_continuous_ellBarSwap : ¬ Continuous ellBarSwap := fun h =>
  ellBarSwap_ne_ellBar (eq_ellBar_of_continuous _ h ellBarSwap_incl)

/-! ### Divergence of the log-odds and convergence to a vertex -/

lemma val_zero_eq_sigmoid_ell (x : openSimplex (Fin 2)) : x.1 0 = Real.sigmoid (ell x) :=
  (sigmoid_lodds x.2).symm

/-- Proof of Proposition 3.1, last sentence: `v = ℓ(x) → +∞` iff `x₁ → 1`, along any filter. -/
theorem tendsto_ell_atTop_iff {α : Type*} {l : Filter α} (x : α → openSimplex (Fin 2)) :
    Tendsto (fun a => ell (x a)) l atTop ↔ Tendsto (fun a => (x a).1 0) l (𝓝 1) := by
  constructor
  · intro h
    simp only [val_zero_eq_sigmoid_ell]
    exact Real.tendsto_sigmoid_atTop.comp h
  · intro h
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [(tendsto_order.1 h).1 _ (Real.sigmoid_lt_one M)] with a ha
    rw [val_zero_eq_sigmoid_ell] at ha
    exact (Real.sigmoid_lt_iff.1 ha).le

/-- Proof of Proposition 3.1, last sentence: `v = ℓ(x) → -∞` iff `x₁ → 0`, along any filter. -/
theorem tendsto_ell_atBot_iff {α : Type*} {l : Filter α} (x : α → openSimplex (Fin 2)) :
    Tendsto (fun a => ell (x a)) l atBot ↔ Tendsto (fun a => (x a).1 0) l (𝓝 0) := by
  constructor
  · intro h
    simp only [val_zero_eq_sigmoid_ell]
    exact Real.tendsto_sigmoid_atBot.comp h
  · intro h
    refine tendsto_atBot.2 fun M => ?_
    filter_upwards [(tendsto_order.1 h).2 _ (Real.sigmoid_pos M)] with a ha
    rw [val_zero_eq_sigmoid_ell] at ha
    exact (Real.sigmoid_lt_iff.1 ha).le

/-- `ℓ̄` carries convergence in `𝓢₂` to convergence in `[-∞, ∞]` and back. -/
lemma tendsto_iff_tendsto_ellBar {α : Type*} {l : Filter α} (x : α → closedSimplex (Fin 2))
    (p : closedSimplex (Fin 2)) :
    Tendsto x l (𝓝 p) ↔ Tendsto (fun a => ellBar (x a)) l (𝓝 (ellBar p)) := by
  rw [ellBarHomeo.isInducing.tendsto_nhds_iff, coe_ellBarHomeo]
  rfl

/-- A curve in `𝓢°₂` converges to the vertex `e₁ = (1, 0)` of `𝓢₂` iff its log-odds tend to
`+∞`. -/
theorem tendsto_incl_iff_atTop {α : Type*} {l : Filter α} (x : α → openSimplex (Fin 2)) :
    Tendsto (fun a => incl (x a)) l (𝓝 vertexOne) ↔ Tendsto (fun a => ell (x a)) l atTop := by
  have hv : ellBar vertexOne = ⊤ := (ellBar_eq_top_iff _).2 (by simp [vertexOne])
  rw [tendsto_iff_tendsto_ellBar, hv]
  simp only [ellBar_incl]
  exact EReal.tendsto_coe_nhds_top_iff

/-- The vertex `e₂ = (0, 1)` of `𝓢₂`. -/
def vertexTwo : closedSimplex (Fin 2) :=
  ⟨Pi.single 1 1, mem_closedSimplex_iff.2 ⟨by simp, by simp, by simp⟩⟩

/-- A curve in `𝓢°₂` converges to the vertex `e₂ = (0, 1)` of `𝓢₂` iff its log-odds tend to
`-∞`. -/
theorem tendsto_incl_iff_atBot {α : Type*} {l : Filter α} (x : α → openSimplex (Fin 2)) :
    Tendsto (fun a => incl (x a)) l (𝓝 vertexTwo) ↔ Tendsto (fun a => ell (x a)) l atBot := by
  have hv : ellBar vertexTwo = ⊥ := (ellBar_eq_bot_iff _).2 (by simp [vertexTwo])
  rw [tendsto_iff_tendsto_ellBar, hv]
  simp only [ellBar_incl]
  exact EReal.tendsto_coe_nhds_bot_iff

end LogOdds

open LogOdds

/-- The word "continuous" in Proposition 3.1 ("extends to a unique continuous map `ℓ̄`") cannot
be weakened to "bijective": there is more than one bijective map `𝓢₂ → [-∞, ∞]` extending `ℓ`,
namely `ℓ̄` and `ℓ̄` with its two boundary values exchanged (`LogOdds.ellBarSwap`). The
extension is unique among continuous maps (`prop_3_1`). -/
theorem prop_3_1_not_unique :
    ¬ ∃! L : closedSimplex (Fin 2) → EReal,
        Function.Bijective L ∧ ∀ x : openSimplex (Fin 2), L (incl x) = (ell x : EReal) := by
  rintro ⟨L, -, huniq⟩
  have h1 := huniq ellBar ⟨ellBar_bijective, ellBar_incl⟩
  have h2 := huniq ellBarSwap ⟨ellBarSwap_bijective, ellBarSwap_incl⟩
  exact ellBarSwap_ne_ellBar (h2.trans h1.symm)

/-- **Proposition 3.1** (Log-Odds Map Extended to Boundary Equilibria). "The scalar log-odds map
`ℓ : 𝓢°₂ → ℝ`, such that `v = ℓ(x) = ln(x₁/x₂)`, extends to a unique continuous map
`ℓ̄ : 𝓢₂ → ℝ̄` on the closed simplex, which is a homeomorphism, `ℓ̄(x) = -∞` if `x₁ = 0`,
`ln(x₁/x₂)` if `x₁ ∈ (0,1)`, `+∞` if `x₁ = 1`."

Proved here (uniqueness among continuous maps, without assuming bijectivity):
1. `ℓ` is a homeomorphism `𝓢°₂ ≃ ℝ` with inverse `v ↦ (σ(v), 1 - σ(v))` (Section 3.1);
2. `ℓ̄`, defined by the printed formula, extends `ℓ`;
3. `ℓ̄` is bijective;
4. `ℓ̄` is a homeomorphism `𝓢₂ ≃ [-∞, ∞]` (the proof in the paper);
5. there is exactly one continuous map `𝓢₂ → [-∞, ∞]` extending `ℓ`, and it is `ℓ̄`. -/
theorem prop_3_1 :
    (∃ e : openSimplex (Fin 2) ≃ₜ ℝ, ⇑e = ell ∧
        ∀ v, (e.symm v : Fin 2 → ℝ) = ![Real.sigmoid v, 1 - Real.sigmoid v]) ∧
    (∀ x : openSimplex (Fin 2), ellBar (incl x) = (ell x : EReal)) ∧
    Function.Bijective ellBar ∧
    (∃ e : closedSimplex (Fin 2) ≃ₜ EReal, ⇑e = ellBar) ∧
    (∃! L : closedSimplex (Fin 2) → EReal,
      Continuous L ∧ ∀ x : openSimplex (Fin 2), L (incl x) = (ell x : EReal)) ∧
    ∀ L : closedSimplex (Fin 2) → EReal, Continuous L →
      (∀ x : openSimplex (Fin 2), L (incl x) = (ell x : EReal)) → L = ellBar :=
  ⟨⟨ellHomeo, rfl, fun _ => rfl⟩, ellBar_incl, ellBar_bijective, ⟨ellBarHomeo, coe_ellBarHomeo⟩,
    existsUnique_continuous_extension, eq_ellBar_of_continuous⟩

end DominanceInversion

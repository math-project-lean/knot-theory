import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactDomination

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002L4Domination

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩

variable {P X U : Type*} [MeasurableSpace P] (μ : Measure P)
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

omit [NormedSpace ℝ U] in
private theorem normLp_four_eq (f : Lp U 4 μ) :
    ‖f‖ = (∫ q, ‖f q‖ ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) := by
  have hnonneg : 0 ≤ ∫ q, ‖f q‖ ^ (4 : ℝ) ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) (Lp.memLp f)]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)]
  rw [one_div]

omit [NormedSpace ℝ U] in
private theorem memLp_cut (f : P → U) {p : ℝ≥0∞} (hf : MemLp f p μ)
    {A : Set P} (hA : NullMeasurableSet A μ) : MemLp (A.indicator f) p μ :=
  hf.mono (hf.aestronglyMeasurable.indicator₀ hA) (.of_forall fun q => by
    by_cases h : q ∈ A <;> simp [h])

omit [NormedSpace ℝ U] in
private theorem fourCutTendsto (f : P → U) (hf : MemLp f 4 μ)
    (F : ℕ → Set P) (hF : ∀ n, NullMeasurableSet (F n) μ)
    (hexhaust : ∀ q, ∀ᶠ n in atTop, q ∈ F n) :
    Tendsto (fun n => (memLp_cut μ f hf (hF n)).toLp ((F n).indicator f)) atTop
      (𝓝 (hf.toLp f)) := by
  let d (n : ℕ) := (memLp_cut μ f hf (hF n)).toLp ((F n).indicator f) - hf.toLp f
  have hd (n : ℕ) : (fun q => ‖d n q‖ ^ (4 : ℝ)) =ᵐ[μ]
      fun q => (F n)ᶜ.indicator (fun p => ‖f p‖ ^ (4 : ℝ)) q := by
    filter_upwards [Lp.coeFn_sub ((memLp_cut μ f hf (hF n)).toLp ((F n).indicator f)) (hf.toLp f),
      (memLp_cut μ f hf (hF n)).coeFn_toLp, hf.coeFn_toLp] with q hd ht hf'
    dsimp only [d]
    rw [hd, Pi.sub_apply, ht, hf']
    by_cases hq : q ∈ F n <;> simp [hq, Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0)]
  have hDom : Integrable (fun q => ‖f q‖ ^ (4 : ℝ)) μ := by
    simpa only [ENNReal.toReal_ofNat] using hf.integrable_norm_rpow (by norm_num) (by simp)
  have hPos (q : P) : 0 ≤ ‖f q‖ ^ (4 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hInt := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n q => ‖d n q‖ ^ (4 : ℝ)) (f := fun _ : P => (0 : ℝ))
      (fun q => ‖f q‖ ^ (4 : ℝ))
      (fun n => ((Lp.aestronglyMeasurable (d n)).norm.aemeasurable.pow_const 4).aestronglyMeasurable)
      hDom (fun n => by
        filter_upwards [hd n] with q hq
        rw [hq]
        by_cases h : q ∈ F n <;> simp [h]) (by
      filter_upwards [ae_all_iff.mpr hd] with q hq
      apply tendsto_const_nhds.congr'
      filter_upwards [hexhaust q] with n hn
      simp [hq n, hn])
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  rw [integral_zero] at hInt
  have hc := (Real.continuousAt_rpow_const 0 (1/4 : ℝ)
    (Or.inr (by norm_num))).tendsto.comp hInt
  rw [Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0)] at hc
  exact hc.congr' (Eventually.of_forall fun n => (normLp_four_eq μ (d n)).symm)

/-- Scalar L4 multiplication of the same H1 read is compact. Only the scalar
majorant is measurable; no geometric matrix frame is selected or modified. -/
theorem same_read_has_compact_scalar_L4_multiplier
    [CompleteSpace U]
    (c : P → ℝ) (hc : MemLp c 4 μ)
    (J : X →L[ℝ] Lp U 2 μ) (J4 : X →L[ℝ] Lp U 4 μ)
    (hJ4 : ∀ x, (fun q => J4 x q) =ᵐ[μ] (fun q => J x q))
    (B : ℕ → Set P) (hB : ∀ n, MeasurableSet (B n))
    (hBex : ∀ q, ∀ᶠ n in atTop, q ∈ B n)
    (jK : ℕ → X →L[ℝ] Lp U 2 μ)
    (hjK : ∀ n, IsCompactOperator (jK n : X → Lp U 2 μ))
    (hjKread : ∀ n x, (fun q => jK n x q) =ᵐ[μ] (B n).indicator (fun q => J x q)) :
    ∃ out : X →L[ℝ] Lp U 2 μ,
      IsCompactOperator (out : X → Lp U 2 μ) ∧
      ∀ x, (fun q => out x q) =ᵐ[μ] (fun q => c q • J x q) := by
  classical
  let SM : ℝ →L[ℝ] U →L[ℝ] U := ContinuousLinearMap.lsmul ℝ ℝ
  let G (n : ℕ) : Set P := {q | ‖c q‖ ≤ (n : ℝ) + 1}
  have hG (n : ℕ) : NullMeasurableSet (G n) μ :=
    nullMeasurableSet_le hc.aestronglyMeasurable.norm.aemeasurable aemeasurable_const
  have hGex (q : P) : ∀ᶠ n in atTop, q ∈ G n := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖c q‖
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  let cG (n : ℕ) := (G n).indicator c
  have hcG (n : ℕ) : MemLp (cG n) ∞ μ := by
    apply memLp_top_of_bound (hc.aestronglyMeasurable.indicator₀ (hG n)) ((n : ℝ) + 1)
    filter_upwards with q
    by_cases hq : q ∈ G n
    · change ‖(G n).indicator c q‖ ≤ _
      rw [Set.indicator_of_mem hq]
      exact hq
    · have hn : 0 ≤ (n : ℝ) + 1 := by positivity
      simpa only [cG, Set.indicator_of_notMem hq, norm_zero] using hn
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let M (n : ℕ) : Lp U 2 μ →L[ℝ] Lp U 2 μ :=
    SM.holderL μ ∞ 2 2 ((hcG n).toLp (cG n))
  let F (n : ℕ) := G n ∩ B n
  have hF (n : ℕ) : NullMeasurableSet (F n) μ := (hG n).inter (hB n).nullMeasurableSet
  have hFex (q : P) : ∀ᶠ n in atTop, q ∈ F n := (hGex q).and (hBex q)
  let f (n : ℕ) := (memLp_cut μ c hc (hF n)).toLp ((F n).indicator c)
  let T : Lp ℝ 4 μ →L[ℝ] X →L[ℝ] Lp U 2 μ :=
    (SM.holderL μ 4 4 2).flip.precompL X J4
  let out := T (hc.toLp c)
  have hT (u : Lp ℝ 4 μ) (x : X) :
      (fun q => T u x q) =ᵐ[μ] (fun q => u q • J x q) := by
    filter_upwards [SM.coeFn_holder (r := 2) u (J4 x), hJ4 x] with q hr hj
    change (SM.holder 2 u (J4 x)) q = _
    rw [hr, hj]
    rfl
  have heq (n : ℕ) : (M n).comp (jK n) = T (f n) := by
    ext x : 1
    apply Lp.ext
    filter_upwards [SM.coeFn_holder (r := 2) ((hcG n).toLp (cG n)) (jK n x),
      (hcG n).coeFn_toLp, hjKread n x, hT (f n) x,
      (memLp_cut μ c hc (hF n)).coeFn_toLp] with q hm hg hj ht hf
    change (SM.holder 2 ((hcG n).toLp (cG n)) (jK n x)) q = T (f n) x q
    rw [hm, hg, hj, ht, hf]
    change (G n).indicator c q • (B n).indicator (fun p => J x p) q =
      (F n).indicator c q • J x q
    by_cases hgg : q ∈ G n <;> by_cases hbb : q ∈ B n <;> simp [F, hgg, hbb]
  have hlim : Tendsto (fun n => (M n).comp (jK n)) atTop (𝓝 out) := by
    simp_rw [heq]
    exact T.continuous.continuousAt.tendsto.comp (fourCutTendsto μ c hc F hF hFex)
  refine ⟨out, isCompactOperator_of_tendsto hlim (.of_forall fun n => (hjK n).clm_comp (M n)), ?_⟩
  intro x
  exact (hT (hc.toLp c) x).trans
    (hc.coeFn_toLp.mono fun q hq => congrArg (fun z : ℝ => z • J x q) hq)

/-- An already existing physical L2 operator with this pointwise scalar L4
majorant is compact. Its coefficient matrix need not be measurable. -/
theorem same_L2_operator_is_compact_of_pointwise_L4_domination
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [CompleteSpace U]
    (D : X →L[ℝ] Lp V 2 μ)
    (c : P → ℝ) (hc : MemLp c 4 μ)
    (J : X →L[ℝ] Lp U 2 μ) (J4 : X →L[ℝ] Lp U 4 μ)
    (hJ4 : ∀ x, (fun q => J4 x q) =ᵐ[μ] (fun q => J x q))
    (B : ℕ → Set P) (hB : ∀ n, MeasurableSet (B n))
    (hBex : ∀ q, ∀ᶠ n in atTop, q ∈ B n)
    (jK : ℕ → X →L[ℝ] Lp U 2 μ)
    (hjK : ∀ n, IsCompactOperator (jK n : X → Lp U 2 μ))
    (hjKread : ∀ n x, (fun q => jK n x q) =ᵐ[μ] (B n).indicator (fun q => J x q))
    (hD : ∀ x, ∀ᵐ q ∂μ, ‖D x q‖ ≤ ‖c q‖ * ‖J x q‖) :
    IsCompactOperator (D : X → Lp V 2 μ) := by
  obtain ⟨out, hout, hread⟩ :=
    same_read_has_compact_scalar_L4_multiplier μ c hc J J4 hJ4 B hB hBex jK hjK hjKread
  have hbound (x : X) : ‖D x‖ ≤ ‖out x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hD x, hread x] with q hd hr
    rw [hr, norm_smul]
    exact hd
  apply OriginalASDRegularSourcePRO002CompactDomination.compact_of_arbitrarily_small_remainder
    (H := Lp U 2 μ) D
  intro ε hε
  refine ⟨out, 1, hout, zero_le_one, fun x => ?_⟩
  calc
    ‖D x‖ ≤ ‖out x‖ := hbound x
    _ ≤ 1 * ‖out x‖ + ε * ‖x‖ := by
      simpa only [one_mul] using
        (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg x)) :
          ‖out x‖ ≤ ‖out x‖ + ε * ‖x‖)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002L4Domination


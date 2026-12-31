import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeSobolevLocalization

import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndPlateauLocalization
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalH1L4
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientDeletedAxisH1L4

import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientRegionalH1L4Slabs

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 100000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

universe u v

section OriginalTranslatedNativeSlabMultiplicityCover

attribute [local instance] Classical.propDecidable

theorem original_outer_translated_time_intervals_have_finite_multiplicity
    (t : ℝ) (s : Finset ℕ) :
    (s.filter (fun n : ℕ => (7/4 : ℝ)+(n : ℝ)/8 < t ∧ t < (9/4 : ℝ)+(n : ℝ)/8)).card ≤ 5 := by
  classical
  let A := s.filter (fun n : ℕ => (7/4 : ℝ)+(n : ℝ)/8 < t ∧ t < (9/4 : ℝ)+(n : ℝ)/8)
  by_cases hA : A.Nonempty
  · let m := A.min' hA
    have hm : m ∈ A := Finset.min'_mem A hA
    have hgap (n : ℕ) (hn : n ∈ A) : n ≤ m+4 := by
      have hnR := (Finset.mem_filter.mp hn).2.1
      have hmR := (Finset.mem_filter.mp hm).2.2
      have hr : (n : ℝ) ≤ (m : ℝ)+4 := by linarith
      exact_mod_cast hr
    have hsub : A ⊆ Finset.Icc m (m+4) := by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le A n hn,hgap n hn⟩
    have hc : (Finset.Icc m (m+4)).card = 5 := by
      rw [Nat.card_Icc]
      omega
    exact (Finset.card_le_card hsub).trans_eq hc
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    change A.card ≤ 5
    rw [he]
    decide

theorem original_actual_outer_translated_native_slabs_have_finite_multiplicity
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (q : ASDGeometry.Complement G) (s : Finset ℕ) :
    (s.filter (fun n : ℕ => q ∈ originalNativeEndOpenSlab G side
      ((7/4)+(n : ℝ)/8) ((9/4)+(n : ℝ)/8))).card ≤ 5 := by
  classical
  let A := s.filter (fun n : ℕ => q ∈ originalNativeEndOpenSlab G side
    ((7/4)+(n : ℝ)/8) ((9/4)+(n : ℝ)/8))
  by_cases hA : A.Nonempty
  · obtain ⟨n0,hn0⟩ := hA
    obtain ⟨z,hz,hzq⟩ := (Finset.mem_filter.mp hn0).2
    have hEmb : IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) side) := by
      cases side
      · exact G.innerOpenEnd_openEmbedding
      · exact G.outerOpenEnd_openEmbedding
    have hsub : A ⊆ s.filter (fun n : ℕ => (7/4 : ℝ)+(n : ℝ)/8 < z.2.val ∧
        z.2.val < (9/4 : ℝ)+(n : ℝ)/8) := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      obtain ⟨w,hw,hwq⟩ := hn'.2
      have hwz : w = z := hEmb.injective (hwq.trans hzq.symm)
      refine Finset.mem_filter.mpr ⟨hn'.1,?_⟩
      exact hwz ▸ hw
    exact (Finset.card_le_card hsub).trans
      (original_outer_translated_time_intervals_have_finite_multiplicity z.2.val s)
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    change A.card ≤ 5
    rw [he]
    decide

theorem original_actual_native_end_time_at_least_two_has_translated_inner_open_slab
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (z : UnitS3 × Completion.PositiveTime) (ht : 2 ≤ z.2.val)
    (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)) :
    ∃ n : ℕ, ASDGeometry.endPoint G side z hz ∈ originalNativeEndOpenSlab G side
      ((15/8)+(n : ℝ)/8) ((17/8)+(n : ℝ)/8) := by
  let n := ⌊8*(z.2.val-2)⌋₊
  have hx : 0 ≤ 8*(z.2.val-2) := mul_nonneg (by norm_num) (sub_nonneg.mpr ht)
  have hlo : (n : ℝ) ≤ 8*(z.2.val-2) := Nat.floor_le hx
  have hhi : 8*(z.2.val-2) < (n : ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n,z,⟨?_,?_⟩,rfl⟩
  · linarith
  · linarith

#print axioms original_outer_translated_time_intervals_have_finite_multiplicity
#print axioms original_actual_outer_translated_native_slabs_have_finite_multiplicity
#print axioms original_actual_native_end_time_at_least_two_has_translated_inner_open_slab
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_NATIVE_END_OUTER_OPEN_SLABS_SHIFTED_BY_N_OVER8_HAVE_POINTWISE_FINITE_MULTIPLICITY_AT_MOST_FIVE_AND_INNER_OPEN_SLABS_COVER_EVERY_ACTUAL_END_TIME_AT_LEAST_TWO_SAME_AXIS_COMPLEMENT_AND_END_EMBEDDING_NO_REFERENCE_MEASURE_CHANGE_NOT_LINTEGRAL_ENERGY_TSUM_OR_GLOBAL_H1_L4_NOT_PASS"
end OriginalTranslatedNativeSlabMultiplicityCover


section OriginalBoundedMultiplicityRegionalEnergy
universe w
attribute [local instance] Classical.propDecidable

theorem original_lintegral_tsum_restrict_le_finite_multiplicity
    {P : Type u} [MeasurableSpace P] (μ : Measure P) (Ω : ℕ → Set P)
    (hΩ : ∀ n, MeasurableSet (Ω n)) (M : ℕ)
    (hM : ∀ (x : P) (s : Finset ℕ), (s.filter (fun n : ℕ => x ∈ Ω n)).card ≤ M)
    (F : P → ℝ≥0∞) (hF : AEMeasurable F μ) :
    (∑' n : ℕ, ∫⁻ x in Ω n, F x ∂μ) ≤ (M : ℝ≥0∞)*(∫⁻ x, F x ∂μ) := by
  classical
  have hpoint (x : P) : (∑' n : ℕ, (Ω n).indicator F x) ≤ (M : ℝ≥0∞)*F x := by
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    calc
      _ = ∑ n ∈ s.filter (fun n : ℕ => x ∈ Ω n), F x := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hx : x ∈ Ω n <;> simp [hx]
      _ = ((s.filter (fun n : ℕ => x ∈ Ω n)).card : ℝ≥0∞)*F x := by
        simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        exact_mod_cast hM x s
  calc
    _ = ∑' n : ℕ, ∫⁻ x, (Ω n).indicator F x ∂μ := by
      apply tsum_congr
      intro n
      exact (lintegral_indicator (hΩ n) F).symm
    _ = ∫⁻ x, ∑' n : ℕ, (Ω n).indicator F x ∂μ :=
      (lintegral_tsum (fun n => hF.indicator (hΩ n))).symm
    _ ≤ ∫⁻ x, (M : ℝ≥0∞)*F x ∂μ := lintegral_mono hpoint
    _ = _ := lintegral_const_mul' _ _ (by simp)

theorem original_regional_L2_fourth_power_tsum_le_finite_multiplicity
    {P : Type u} [MeasurableSpace P] (μ : Measure P) (Ω : ℕ → Set P)
    (hΩ : ∀ n, MeasurableSet (Ω n)) (M : ℕ)
    (hM : ∀ (x : P) (s : Finset ℕ), (s.filter (fun n : ℕ => x ∈ Ω n)).card ≤ M)
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → F) (hf : AEStronglyMeasurable f μ) :
    (∑' n : ℕ, eLpNorm f 2 (μ.restrict (Ω n))^4) ≤ (M : ℝ≥0∞)*eLpNorm f 2 μ^4 := by
  have hFn : AEMeasurable (fun x => ENNReal.ofReal (‖f x‖^2)) μ :=
    (hf.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hEnergy : (∑' n : ℕ, eLpNorm f 2 (μ.restrict (Ω n))^2) ≤
      (M : ℝ≥0∞)*eLpNorm f 2 μ^2 := by
    calc
      _ = ∑' n : ℕ, ∫⁻ x in Ω n, ENNReal.ofReal (‖f x‖^2) ∂μ := by
        apply tsum_congr
        intro n
        exact (original_lintegral_ofReal_norm_sq_eq_eLpNorm_sq (μ.restrict (Ω n)) f hf.restrict).symm
      _ ≤ (M : ℝ≥0∞)*(∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ) :=
        original_lintegral_tsum_restrict_le_finite_multiplicity μ Ω hΩ M hM _ hFn
      _ = _ := by rw [original_lintegral_ofReal_norm_sq_eq_eLpNorm_sq μ f hf]
  have hle (n : ℕ) : eLpNorm f 2 (μ.restrict (Ω n)) ≤ eLpNorm f 2 μ :=
    eLpNorm_mono_measure f Measure.restrict_le_self
  have hpow (n : ℕ) : eLpNorm f 2 (μ.restrict (Ω n))^4 ≤
      eLpNorm f 2 μ^2 * eLpNorm f 2 (μ.restrict (Ω n))^2 := by
    calc
      _ = eLpNorm f 2 (μ.restrict (Ω n))^2 * eLpNorm f 2 (μ.restrict (Ω n))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left' (hle n) 2) zero_le
  calc
    _ ≤ ∑' n : ℕ, eLpNorm f 2 μ^2 * eLpNorm f 2 (μ.restrict (Ω n))^2 := ENNReal.tsum_le_tsum hpow
    _ = eLpNorm f 2 μ^2 * ∑' n : ℕ, eLpNorm f 2 (μ.restrict (Ω n))^2 := ENNReal.tsum_mul_left
    _ ≤ eLpNorm f 2 μ^2 * ((M : ℝ≥0∞)*eLpNorm f 2 μ^2) := by gcongr
    _ = _ := by ring

#print axioms original_lintegral_tsum_restrict_le_finite_multiplicity
#print axioms original_regional_L2_fourth_power_tsum_le_finite_multiplicity
end OriginalBoundedMultiplicityRegionalEnergy

section OriginalActualTranslatedNativeSlabEnergy

set_option maxHeartbeats 1400000 in
theorem original_actual_translated_native_outer_slabs_lintegral_sum_bound
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (side : Bool) (μ : ASDGeometry.VolumeMeasure G) (F : ASDGeometry.Complement G → ℝ≥0∞),
      AEMeasurable F μ →
      (∑' n : ℕ, ∫⁻ q in originalNativeEndOpenSlab G side ((7/4)+(n : ℝ)/8) ((9/4)+(n : ℝ)/8), F q ∂μ) ≤
        5*(∫⁻ q, F q ∂μ) := by
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro side μ F hF
  exact original_lintegral_tsum_restrict_le_finite_multiplicity μ
    (fun n : ℕ => originalNativeEndOpenSlab G side ((7/4)+(n : ℝ)/8) ((9/4)+(n : ℝ)/8))
      (fun n => (original_native_end_open_slab_isOpen G side _ _).measurableSet) 5
        (fun q s => original_actual_outer_translated_native_slabs_have_finite_multiplicity G side q s) F hF

#print axioms original_actual_translated_native_outer_slabs_lintegral_sum_bound
run_cmd Lean.logInfo "AGY30:POINTWISE_FINITE_MULTIPLICITY_CONTROLS_EXACT_ORIGINAL_MEASURE_ENERGY_TSUM_AND_REGIONAL_L2_FOURTH_POWERS_AND_ACTUAL_OUTER_NATIVE_END_SLAB_ENERGY_SUM_BY_FIVE_TIMES_GLOBAL_ENERGY_NO_REFERENCE_MEASURE_CHANGE_NOT_YET_INNER_FOURTH_MOMENT_TAIL_L4_OR_COMPLETION_NOT_PASS"
end OriginalActualTranslatedNativeSlabEnergy


section OriginalCountableRegionalL4Gluing
universe w z
attribute [local instance] Classical.propDecidable

theorem original_ennreal_fourth_power_add_le_sixteen (x y : ℝ≥0∞) :
    (x+y)^4 ≤ 16*(x^4+y^4) := by
  rcases le_total x y with h | h
  · calc
      (x+y)^4 ≤ (y+y)^4 := by gcongr
      _ = 16*y^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_left le_rfl) zero_le
  · calc
      (x+y)^4 ≤ (x+x)^4 := by gcongr
      _ = 16*x^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_right le_rfl) zero_le

set_option maxHeartbeats 1800000 in
theorem original_countable_regional_H1_L4_bound_by_finite_outer_multiplicity
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (Ω0 Ω1 : ℕ → Set P) (B : Set P) (hcover : B ⊆ ⋃ n : ℕ, Ω0 n)
    (hΩ1 : ∀ n, MeasurableSet (Ω1 n)) (M : ℕ)
    (hM : ∀ (x : P) (s : Finset ℕ), (s.filter (fun n : ℕ => x ∈ Ω1 n)).card ≤ M)
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P → F) (g : P → E) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (C : ℝ≥0∞)
    (hLocal : ∀ n : ℕ, eLpNorm f 4 (μ.restrict (Ω0 n)) ≤
      C*(eLpNorm f 2 (μ.restrict (Ω1 n))+eLpNorm g 2 (μ.restrict (Ω1 n)))) :
    eLpNorm f 4 (μ.restrict B) ≤
      (32*(M : ℝ≥0∞)*C ^ 4)^(1/4 : ℝ)*(eLpNorm f 2 μ+eLpNorm g 2 μ) := by
  have hsumF := original_regional_L2_fourth_power_tsum_le_finite_multiplicity μ Ω1 hΩ1 M hM f hf
  have hsumG := original_regional_L2_fourth_power_tsum_le_finite_multiplicity μ Ω1 hΩ1 M hM g hg
  have hLocalPow (n : ℕ) : eLpNorm f 4 (μ.restrict (Ω0 n))^4 ≤
      (16*C ^ 4)*(eLpNorm f 2 (μ.restrict (Ω1 n))^4+eLpNorm g 2 (μ.restrict (Ω1 n))^4) := by
    calc
      _ ≤ (C*(eLpNorm f 2 (μ.restrict (Ω1 n))+eLpNorm g 2 (μ.restrict (Ω1 n))))^4 :=
        pow_le_pow_left' (hLocal n) 4
      _ = C ^ 4*(eLpNorm f 2 (μ.restrict (Ω1 n))+eLpNorm g 2 (μ.restrict (Ω1 n)))^4 := mul_pow _ _ _
      _ ≤ C ^ 4*(16*(eLpNorm f 2 (μ.restrict (Ω1 n))^4+eLpNorm g 2 (μ.restrict (Ω1 n))^4)) :=
        mul_le_mul_of_nonneg_left (original_ennreal_fourth_power_add_le_sixteen _ _) zero_le
      _ = _ := by ring
  have hpair : eLpNorm f 2 μ^4+eLpNorm g 2 μ^4 ≤ 2*(eLpNorm f 2 μ+eLpNorm g 2 μ)^4 := by
    calc
      _ ≤ (eLpNorm f 2 μ+eLpNorm g 2 μ)^4+(eLpNorm f 2 μ+eLpNorm g 2 μ)^4 :=
        add_le_add (pow_le_pow_left' (le_add_right le_rfl) 4) (pow_le_pow_left' (le_add_left le_rfl) 4)
      _ = _ := by ring
  apply original_fourth_moment_bound_controls_same_L4_norm (μ.restrict B) f hf.restrict
  calc
    _ ≤ ∫⁻ x in ⋃ n : ℕ, Ω0 n, ENNReal.ofReal (‖f x‖^4) ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' n : ℕ, ∫⁻ x in Ω0 n, ENNReal.ofReal (‖f x‖^4) ∂μ := lintegral_iUnion_le _ _
    _ = ∑' n : ℕ, eLpNorm f 4 (μ.restrict (Ω0 n))^4 := by
      apply tsum_congr
      intro n
      exact original_lintegral_norm_fourth_eq_eLpNorm_fourth _ f hf.restrict
    _ ≤ ∑' n : ℕ, (16*C ^ 4)*(eLpNorm f 2 (μ.restrict (Ω1 n))^4+eLpNorm g 2 (μ.restrict (Ω1 n))^4) :=
      ENNReal.tsum_le_tsum hLocalPow
    _ = (16*C ^ 4)*((∑' n : ℕ, eLpNorm f 2 (μ.restrict (Ω1 n))^4)+
        (∑' n : ℕ, eLpNorm g 2 (μ.restrict (Ω1 n))^4)) := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_add]
    _ ≤ (16*C ^ 4)*((M : ℝ≥0∞)*eLpNorm f 2 μ^4+(M : ℝ≥0∞)*eLpNorm g 2 μ^4) :=
      mul_le_mul_of_nonneg_left (add_le_add hsumF hsumG) zero_le
    _ = (16*(M : ℝ≥0∞)*C ^ 4)*(eLpNorm f 2 μ^4+eLpNorm g 2 μ^4) := by ring
    _ ≤ (16*(M : ℝ≥0∞)*C ^ 4)*(2*(eLpNorm f 2 μ+eLpNorm g 2 μ)^4) :=
      mul_le_mul_of_nonneg_left hpair zero_le
    _ = _ := by ring

#print axioms original_countable_regional_H1_L4_bound_by_finite_outer_multiplicity
run_cmd Lean.logInfo "AGY30:COUNTABLE_INNER_L4_ESTIMATES_GLUE_BY_ACTUAL_OUTER_FINITE_MULTIPLICITY_AND_SAME_GLOBAL_L2_ENERGY_OF_THE_SAME_TWO_READOUTS_NO_MEASURE_OR_NORM_CHANGE_NOT_YET_ORIGINAL_END_CORE_INSTANTIATION_NOT_PASS"
end OriginalCountableRegionalL4Gluing


section SameOriginalActualEndTailCoreH1L4
attribute [local instance] Classical.propDecidable

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3400000 in
theorem same_original_raw_actual_end_tail_core_H1_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ)
      (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 1 ≤ k →
    ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k,
      eLpNorm (fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (c.val.val q)) 4
            (S.measure.restrict {q | ∃ (z : UnitS3 × Completion.PositiveTime)
              (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
                2 ≤ z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q}) ≤
        C*ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro q0 degree side region hregion hread
  let B : Set (ASDGeometry.Complement S.completion) := {q | ∃ (z : UnitS3 × Completion.PositiveTime)
    (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
      2 ≤ z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q}
  by_cases hex : ∃ p0 : UnitS3 × Completion.PositiveTime,
      ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk)
  · obtain ⟨p0,hp0⟩ := hex
    obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_translated_open_slab_core_H1_L4
      S hS q0 degree side region hregion hread p0 hp0
    let D : ℝ≥0∞ := (32*(5 : ℝ≥0∞)*C ^ 4)^(1/4 : ℝ)
    have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hC))
    refine ⟨D*2,ENNReal.mul_ne_top hD (by norm_num),?_⟩
    intro k hk c
    let R := fun (j : Fin 2) q => ‖CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 j.val q)‖
    have hJ (j : Fin 2) : eLpNorm (R j) 2 S.measure ≤
        ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
      let j' : Fin (k+1) := ⟨j.val,Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.isLt) hk)⟩
      have hb := original_core_native_jet_L2_le_actual_full_jet_norm S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint degree k c j'
      have hm : MemLp (fun q => CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 j.val q)) 2 S.measure :=
        hb.trans_lt ENNReal.ofReal_lt_top
      exact (eLpNorm_norm _ hm.aestronglyMeasurable).trans_le hb
    have hAES (j : Fin 2) : AEStronglyMeasurable (R j) S.measure :=
      (show MemLp (R j) 2 S.measure from (hJ j).trans_lt ENNReal.ofReal_lt_top).aestronglyMeasurable
    let Ω0 := fun n : ℕ => originalNativeEndOpenSlab S.completion side ((15/8)+(n : ℝ)/8) ((17/8)+(n : ℝ)/8)
    let Ω1 := fun n : ℕ => originalNativeEndOpenSlab S.completion side ((7/4)+(n : ℝ)/8) ((9/4)+(n : ℝ)/8)
    have hcover : B ⊆ ⋃ n : ℕ, Ω0 n := by
      rintro q ⟨z,hz,ht,rfl⟩
      obtain ⟨n,hn⟩ := original_actual_native_end_time_at_least_two_has_translated_inner_open_slab
        S.completion side z ht hz
      exact Set.mem_iUnion.mpr ⟨n,hn⟩
    have hlocal (n : ℕ) : eLpNorm (R 0) 4 (S.measure.restrict (Ω0 n)) ≤
        C*(eLpNorm (R 0) 2 (S.measure.restrict (Ω1 n))+eLpNorm (R 1) 2 (S.measure.restrict (Ω1 n))) := by
      have hb := hCb ((n : ℝ)/8) (by positivity) k hk c
      change eLpNorm (R 0) 4 (S.measure.restrict (Ω0 n)) ≤ C*∑ j : Fin 2,
        eLpNorm (R j) 2 (S.measure.restrict (Ω1 n)) at hb
      rw [Fin.sum_univ_two] at hb
      exact hb
    have ht := original_countable_regional_H1_L4_bound_by_finite_outer_multiplicity
      S.measure Ω0 Ω1 B hcover
        (fun n => (original_native_end_open_slab_isOpen S.completion side _ _).measurableSet) 5
          (fun q s => original_actual_outer_translated_native_slabs_have_finite_multiplicity S.completion side q s)
            (R 0) (R 1) (hAES 0) (hAES 1) C hlocal
    have h0 : MemLp (fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (c.val.val q)) 2 S.measure := by
      have hv := original_core_native_jet_L2_le_actual_full_jet_norm S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint degree k c (0 : Fin (k+1))
      exact hv.trans_lt ENNReal.ofReal_lt_top
    calc
      _ = eLpNorm (R 0) 4 (S.measure.restrict B) := (eLpNorm_norm _ h0.aestronglyMeasurable.restrict).symm
      _ ≤ D*(eLpNorm (R 0) 2 S.measure+eLpNorm (R 1) 2 S.measure) := ht
      _ ≤ D*(ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint degree k c‖+
          ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint degree k c‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hJ 0) (hJ 1)) zero_le
      _ = _ := by ring
  · have hB : B = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro q ⟨z,hz,_,_⟩
      exact hex ⟨z,hz⟩
    refine ⟨0,by norm_num,?_⟩
    intro k hk c
    change eLpNorm _ 4 (S.measure.restrict B) ≤ _
    simp [hB]

#print axioms same_original_raw_actual_end_tail_core_H1_L4
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_SUPPLIES_ACTUAL_INFINITE_END_TAIL_L4_CORE_BOUND_FROM_SAME_FULL_JET_NORM_FOR_ALL_K_AT_LEAST_ONE_CONSTANT_BEFORE_K_CORES_NO_EXTRA_NONEMPTY_END_ASSUMPTION_ACTUAL_INNER_COVER_AND_OUTER_MULTIPLICITY_FIVE_NO_CHANGED_MEASURE_NOT_BODY_PLUS_BOTH_ENDS_OR_COMPLETION_YET_NOT_PASS"
end SameOriginalActualEndTailCoreH1L4


section SameOriginalActualGlobalCoreH1L4

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3500000 in
theorem same_original_raw_actual_global_core_H1_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 1 ≤ k →
    ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k,
      eLpNorm (fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (c.val.val q)) 4 S.measure ≤
        C*ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree
  classical
  let region : Bool → Set (ASDGeometry.Complement S.completion) := fun side =>
    Subtype.val ⁻¹' (ASDGeometry.openEndMap (d := disk) side ''
      {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val})
  have hregion (side : Bool) : IsOpen (region side) := by
    have hE : IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) side) := by
      cases side
      · exact S.completion.innerOpenEnd_openEmbedding
      · exact S.completion.outerOpenEnd_openEmbedding
    have ht : IsOpen {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    exact (hE.isOpenMap _ ht).preimage continuous_subtype_val
  have hread (side : Bool) (q : ASDGeometry.Complement S.completion) :
      q ∈ region side ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q := by
    constructor
    · rintro ⟨z,hz,hzq⟩
      have hOff : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
        rw [hzq]
        exact q.property
      exact ⟨z,hOff,hz,Subtype.ext hzq⟩
    · rintro ⟨z,hz,ht,rfl⟩
      exact ⟨z,ht,rfl⟩
  let tail : Bool → Set (ASDGeometry.Complement S.completion) := fun side =>
    {q | ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        2 ≤ z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q}
  have hEnds : ∀ side : Bool, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k,
        eLpNorm (fun q => CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
            ASDDomains.coefficientBasis (c.val.val q)) 4 (S.measure.restrict (tail side)) ≤
          C*ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
    intro side
    exact same_original_raw_actual_end_tail_core_H1_L4 S hS q0 degree side (region side) (hregion side) (hread side)
  choose C hC hBound using hEnds
  obtain ⟨A,hA,hAb⟩ := same_original_raw_actual_compact_ambient_core_L4_bound S hS q0 degree
    (originalCompletionCompactBody disk 2) (original_completion_compact_body_isCompact disk 2)
  let V : Option Bool → Set (ASDGeometry.Complement S.completion) := fun i =>
    match i with
    | none => {q | q.val ∈ originalCompletionCompactBody disk 2}
    | some side => tail side
  let coeff : Option Bool → ℝ≥0∞ := fun i =>
    match i with
    | none => A
    | some side => C side
  have hCoeff (i : Option Bool) : coeff i ≠ ⊤ := by
    cases i with
    | none => exact hA
    | some side => exact hC side
  have hcover : (Set.univ : Set (ASDGeometry.Complement S.completion)) ⊆
      ⋃ i ∈ (Finset.univ : Finset (Option Bool)), V i := by
    intro q _
    by_cases hbody : q.val ∈ originalCompletionCompactBody disk 2
    · exact Set.mem_iUnion.mpr ⟨none,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,hbody⟩⟩
    · obtain ⟨side,p,ht,hpq⟩ := original_completion_outside_compact_body_on_original_open_end
        S.completion 2 (by norm_num) q hbody
      have hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk) := by
        rw [hpq]
        exact q.property
      exact Set.mem_iUnion.mpr ⟨some side,Set.mem_iUnion.mpr
        ⟨Finset.mem_univ _,p,hp,ht.le,Subtype.ext hpq⟩⟩
  refine ⟨(∑ i : Option Bool, coeff i^4)^(1/4 : ℝ),
    ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.sum_ne_top.mpr (fun i _ => ENNReal.pow_ne_top (hCoeff i))),?_⟩
  intro k hk c
  let R := fun q => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
      ASDDomains.coefficientBasis (c.val.val q)
  have h0 : MemLp R 2 S.measure := by
    have h := original_core_native_jet_L2_le_actual_full_jet_norm S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint degree k c (0 : Fin (k+1))
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hb (i : Option Bool) (_ : i ∈ (Finset.univ : Finset (Option Bool))) :
      eLpNorm R 4 (S.measure.restrict (V i)) ≤ coeff i*
        ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
    cases i with
    | none => exact hAb k hk c
    | some side => exact hBound side k hk c
  have h := original_finite_regional_L4_bound_by_same_norm S.measure R h0.aestronglyMeasurable
    Finset.univ V Set.univ hcover coeff
      (ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint degree k c‖) hb
  simpa only [Measure.restrict_univ] using h

#print axioms same_original_raw_actual_global_core_H1_L4
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_GLOBAL_H1_L4_CORE_BOUND_FROM_SAME_ORIGINAL_RAW_BODY_AND_BOTH_INFINITE_ENDS_AT_ALL_TENSOR_RANKS_ALL_K_AT_LEAST_ONE_CONSTANT_BEFORE_K_AND_CORES_SAME_MEASURE_AND_FULL_JET_NORM_NO_FULL_AXIS_SMOOTH_TIME_PULLBACK_OR_EXTRA_NONEMPTY_END_ASSUMPTION_NOT_COMPLETION_OR_INVERSE_COULOMB_QUOTIENT_NOT_PASS"
end SameOriginalActualGlobalCoreH1L4


section SameOriginalSobolevGlobalNativeL4

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_actual_Sobolev_global_zeroJet_L4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k,
        eLpNorm (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k a) 4
            S.measure ≤ C*ENNReal.ofReal ‖a.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_global_core_H1_L4 S hS q0 degree
  refine ⟨C,hC,?_⟩
  intro k hk a
  let μB := S.measure
  let R := Set.range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint degree k)
  let proj0 : ASDDomains.JetSpace S.measure degree k →
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree 0) 2 S.measure :=
    fun x => x (0 : Fin (k+1))
  have hproj0 : Continuous proj0 := PiLp.continuous_apply 2 _ (0 : Fin (k+1))
  have hCore : ∀ x ∈ R, eLpNorm (proj0 x) 4 μB ≤ C*ENNReal.ofReal ‖x‖ := by
    rintro x ⟨c,rfl⟩
    have hFn : (fun q => (proj0 (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k c)) q) =ᵐ[S.measure]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) c.val.val 0 :=
      (c.val.property.2 (0 : Fin (k+1))).coeFn_toLp
    have he := original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 0
    simp only [AdjointHigherCovariantJets.smoothJetTensor_zero] at he
    rw [← he] at hFn
    rw [eLpNorm_congr_ae hFn]
    exact hCb k hk c
  have hb := original_full_jet_closure_retains_exact_regional_Lp_bound S.measure μB le_rfl
    R proj0 hproj0 4 C hC hCore a.val a.property
  exact hb

#print axioms same_original_raw_actual_Sobolev_global_zeroJet_L4_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_SOBOLEV_COMPLETION_ALL_K_AT_LEAST_ONE_RETAINS_EXACT_UNIFORM_GLOBAL_NATIVE_ZERO_JET_L4_BOUND_BY_SAME_FULL_JET_NORM_VIA_L2_IN_MEASURE_SUBSEQUENCE_FATOU_NO_PREFERRED_POINT_EVALUATIONS_ACTUAL_ORIGINAL_BOTH_ENDS_AND_BODY_GLOBALLY_NO_HIGHER_ORDER_ASSUMPTIONS_NOT_FINAL_INVERSE_COULOMB_QUOTIENT_NOT_PASS"
end SameOriginalSobolevGlobalNativeL4


section SameOriginalPhysicalGlobalNativeL4

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 2200000 in
theorem same_original_raw_actual_weighted_physical_global_L4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k) (T : ASDAdjoint.CovariantTensor S.bundle degree),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k S.weight a T →
        eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)) 4
            S.measure ≤ C*ENNReal.ofReal ‖a.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro q0 degree
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_Sobolev_global_zeroJet_L4_bound S hS q0 degree
  refine ⟨C,hC,?_⟩
  intro k hk a T hPhys
  let μB := S.measure
  let z := ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint degree k a
  let f := fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)
  have hRead (q : ASDGeometry.Complement S.completion) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) T q = f q := by
    simp [CovariantWeakSobolev.weightedTensor,f,CFCMetricReadout.originalTensorReadout]
  have hEq : f =ᵐ[S.measure] fun q => S.weight q • z q := by
    filter_upwards [hPhys] with q hq
    exact (hRead q).symm.trans hq
  have hEqB : f =ᵐ[μB] fun q => S.weight q • z q :=
    hEq
  have hProd : AEStronglyMeasurable (fun q => S.weight q • z q) μB :=
    hW.1.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z)
  have hBound : ∀ᵐ q ∂μB, ‖S.weight q • z q‖ ≤ ‖z q‖ :=
    Filter.Eventually.of_forall fun q => by
      have hφ : ‖S.weight q‖ ≤ 1 := by
        simpa only [Real.norm_eq_abs,abs_of_pos (hW.1.2.1 q).1] using (hW.1.2.1 q).2
      calc
        ‖S.weight q • z q‖ = ‖S.weight q‖*‖z q‖ := norm_smul _ _
        _ ≤ 1*‖z q‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
        _ = _ := one_mul _
  calc
    _ = eLpNorm (fun q => S.weight q • z q) 4 μB := eLpNorm_congr_ae hEqB
    _ ≤ eLpNorm z 4 μB := eLpNorm_mono_ae hProd hBound
    _ ≤ _ := hCb k hk a

#print axioms same_original_raw_actual_weighted_physical_global_L4_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_WEIGHTED_PHYSICAL_REPRESENTATIVE_ALL_K_AT_LEAST_ONE_HAS_EXACT_UNIFORM_ACTUAL_GLOBAL_NATIVE_CFC_L4_BOUND_FROM_SAME_SOURCE_FULL_JET_CLOSURE_AND_ORIGINAL_POSITIVE_WEIGHT_LE_ONE_NO_POINTWISE_EVALUATION_OF_SOBOLEV_CLASS_ACTUAL_ORIGINAL_BOTH_ENDS_AND_BODY_GLOBALLY_NO_HIGHER_ORDER_ASSUMPTIONS_NOT_FINAL_INVERSE_COULOMB_QUOTIENT_NOT_PASS"
end SameOriginalPhysicalGlobalNativeL4



section SameOriginalGlobalH1L4WithoutChosenPoint

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3000000 in
theorem same_original_raw_global_core_H1_L4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree : ℕ),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 1 ≤ k →
    ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k,
      eLpNorm (fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (c.val.val q)) 4 S.measure ≤
        C*ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree
  classical
  by_cases h : Nonempty (ASDGeometry.Complement S.completion)
  · exact same_original_raw_actual_global_core_H1_L4 S hS (Classical.choice h) degree
  · letI : IsEmpty (ASDGeometry.Complement S.completion) := not_nonempty_iff.mp h
    refine ⟨0,by simp,?_⟩
    intro k hk c
    simp

#print axioms same_original_raw_global_core_H1_L4_bound

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3000000 in
theorem same_original_raw_global_Sobolev_zeroJet_L4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree : ℕ),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k,
        eLpNorm (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k a) 4
            S.measure ≤ C*ENNReal.ofReal ‖a.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree
  classical
  by_cases h : Nonempty (ASDGeometry.Complement S.completion)
  · exact same_original_raw_actual_Sobolev_global_zeroJet_L4_bound S hS (Classical.choice h) degree
  · letI : IsEmpty (ASDGeometry.Complement S.completion) := not_nonempty_iff.mp h
    refine ⟨0,by simp,?_⟩
    intro k hk a
    simp

#print axioms same_original_raw_global_Sobolev_zeroJet_L4_bound

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3000000 in
theorem same_original_raw_global_weighted_physical_L4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree : ℕ),
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k) (T : ASDAdjoint.CovariantTensor S.bundle degree),
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k S.weight a T →
        eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)) 4
            S.measure ≤ C*ENNReal.ofReal ‖a.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree
  classical
  by_cases h : Nonempty (ASDGeometry.Complement S.completion)
  · exact same_original_raw_actual_weighted_physical_global_L4_bound S hS hW (Classical.choice h) degree
  · letI : IsEmpty (ASDGeometry.Complement S.completion) := not_nonempty_iff.mp h
    refine ⟨0,by simp,?_⟩
    intro k hk a T hPhys
    simp

#print axioms same_original_raw_global_weighted_physical_L4_bound

end SameOriginalGlobalH1L4WithoutChosenPoint

end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

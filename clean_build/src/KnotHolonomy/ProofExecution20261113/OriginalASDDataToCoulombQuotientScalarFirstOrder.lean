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

section OriginalActualPerturbedAdjointDerivativeValue

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem original_actual_perturbed_adjoint_derivative_on_smooth_test_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (s : ASDAdjoint.OriginalSection E), ASDAdjoint.SmoothOriginalSection E s →
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      ASDAdjoint.AdjointFiber.toEnd _ (DA.val T q v) (s q) =
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (s q) +
          ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v))
            (ASDAdjoint.AdjointFiber.toEnd _ (T q) (s q)) -
          ASDAdjoint.AdjointFiber.toEnd _ (T q)
            (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) (s q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro Aref Dref a DA T hT s hs q v
  rw [DA.property.2 T s hT hs q v,Dref.property.2 T s hT hs q v]
  simp only [ASDAdjoint.derivativeAction,ASDAdjoint.addToConnection_apply,map_add]
  abel

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
theorem original_actual_perturbed_adjoint_derivative_literal_fiber_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (DA.val T q v) w =
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) w +
          ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v))
            (ASDAdjoint.AdjointFiber.toEnd _ (T q) w) -
          ASDAdjoint.AdjointFiber.toEnd _ (T q)
            (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro Aref Dref a DA T hT q v w
  obtain ⟨s,hs,hsw⟩ := original_global_smooth_rank_two_section_with_value E q w
  have hh := original_actual_perturbed_adjoint_derivative_on_smooth_test_section
    E J Aref Dref a DA T hT s hs q v
  simpa only [hsw] using hh

#print axioms original_actual_perturbed_adjoint_derivative_on_smooth_test_section
#print axioms original_actual_perturbed_adjoint_derivative_literal_fiber_value
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_ADJOINT_CONNECTION_AT_AREF_PLUS_ORIGINAL_PHYSICAL_ONEFORM_HAS_LITERAL_REFERENCE_DERIVATIVE_PLUS_ORIGINAL_ENDOMORPHISM_COMMUTATOR_VALUE_ON_EVERY_ACTUAL_FIBER_VECTOR_GENUINE_GLOBAL_SMOOTH_TEST_SECTIONS_NO_ASSUMED_CONNECTION_COMPARISON_NOT_BOUNDED_DA_OR_FINAL_INVERSE_NOT_PASS"
end OriginalActualPerturbedAdjointDerivativeValue


section OriginalModelFrobeniusCommutatorBound

set_option maxHeartbeats 1600000 in
theorem original_model_actual_frobenius_commutator_uniform_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ A B : ASDAdjoint.AdjointModel,
      ‖(ASDAdjoint.FrobeniusEnd.operatorEquiv ASDSectors.SU2Model).symm
        ((ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A).comp
          (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B) -
         (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B).comp
          (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A))‖ ≤ K * ‖A‖ * ‖B‖ := by
  let e := ASDAdjoint.FrobeniusEnd.operatorEquiv ASDSectors.SU2Model
  let M := 2 * ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖^2
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M+1,by linarith,?_⟩
  intro A B
  have hA : ‖ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A‖ ≤
      ‖e.toContinuousLinearMap‖ * ‖A‖ := e.toContinuousLinearMap.le_opNorm A.val
  have hB : ‖ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B‖ ≤
      ‖e.toContinuousLinearMap‖ * ‖B‖ := e.toContinuousLinearMap.le_opNorm B.val
  have hcomp : ‖(ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B) -
      (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A)‖ ≤
      ‖ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A‖ *
        ‖ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B‖ +
      ‖ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B‖ *
        ‖ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A‖ :=
    (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _))
  calc
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖_ - _‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ *
        (‖ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A‖ *
          ‖ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B‖ +
         ‖ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B‖ *
          ‖ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A‖) := by gcongr
    _ ≤ ‖e.symm.toContinuousLinearMap‖ *
        ((‖e.toContinuousLinearMap‖*‖A‖) * (‖e.toContinuousLinearMap‖*‖B‖) +
         (‖e.toContinuousLinearMap‖*‖B‖) * (‖e.toContinuousLinearMap‖*‖A‖)) := by gcongr
    _ = M * ‖A‖ * ‖B‖ := by dsimp only [M]; ring
    _ ≤ (M+1) * ‖A‖ * ‖B‖ := by gcongr; linarith

#print axioms original_model_actual_frobenius_commutator_uniform_bound
run_cmd Lean.logInfo "AGY30:LITERAL_RANK_TWO_MODEL_ENDOMORPHISM_COMMUTATOR_HAS_FINITE_BILINEAR_BOUND_IN_SAME_ORIGINAL_NORMALIZED_FROBENIUS_NORM_OPERATOR_EQUIV_USED_ONLY_TO_PROVE_ESTIMATE_NO_REPLACEMENT_NORM_NOT_ACTUAL_NATIVE_DA_BOUND_OR_FINAL_INVERSE_NOT_PASS"
end OriginalModelFrobeniusCommutatorBound


section OriginalActualNativeAdjointDerivativeUniformBound

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
theorem original_actual_perturbed_adjoint_derivative_pointwise_uniform_bound :
    ∃ B : ℝ, 0 < B ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      ‖DA.val T q v - Dref.val T q v‖ ≤ B * ‖a q (fun _ => v)‖ * ‖T q‖ := by
  obtain ⟨B,hB,hBb⟩ := original_model_actual_frobenius_commutator_uniform_bound
  refine ⟨B,hB,?_⟩
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro Aref Dref a DA T hT q v
  let U := J.unitaryFrame q q
    (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q)
  let C := AdjointUnitaryConjugation.adjointConjugation E q U
  let e := ASDAdjoint.FrobeniusEnd.operatorEquiv ASDSectors.SU2Model
  let D := DA.val T q v - Dref.val T q v
  have hDiff : ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) D =
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (a q (fun _ => v))).comp
        (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (T q)) -
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (T q)).comp
        (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (a q (fun _ => v))) := by
    apply ContinuousLinearMap.ext
    intro w
    have hh := original_actual_perturbed_adjoint_derivative_literal_fiber_value
      E J Aref Dref a DA T hT q v w
    change ASDAdjoint.AdjointFiber.toEnd _ (DA.val T q v) w -
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) w = _
    rw [hh]
    change _ = ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v))
      (ASDAdjoint.AdjointFiber.toEnd _ (T q) w) -
      ASDAdjoint.AdjointFiber.toEnd _ (T q) (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) w)
    abel
  have hconj (S : ASDAdjoint.Fiber E q) :
      ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (C S) =
        U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) S) := by rfl
  have hFrob : (C D).val = e.symm
      ((ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (C (a q (fun _ => v)))).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (C (T q))) -
       (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (C (T q))).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (C (a q (fun _ => v))))) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (C D) = _
    simp only [hconj,hDiff,← ContinuousLinearMap.mul_def,map_sub,map_mul]
  calc
    ‖D‖ = ‖C D‖ := (C.norm_map D).symm
    _ = ‖(C D).val‖ := rfl
    _ = _ := congrArg norm hFrob
    _ ≤ B * ‖C (a q (fun _ => v))‖ * ‖C (T q)‖ := hBb _ _
    _ = _ := by rw [C.norm_map,C.norm_map]

#print axioms original_actual_perturbed_adjoint_derivative_pointwise_uniform_bound
run_cmd Lean.logInfo "AGY30:ONE_ORIGINAL_RANK_TWO_FROBENIUS_CONSTANT_CONTROLS_ACTUAL_NATIVE_ADJOINT_CONNECTION_DIFFERENCE_ON_EVERY_GENUINE_PHYSICAL_FIBER_BY_ORIGINAL_ONEFORM_SLOT_TIMES_SECTION_NORM_VIA_ACTUAL_UNITARY_CONJUGATION_NOT_YET_GLOBAL_DA_CLM_OR_SCALAR_INVERSE_NOT_PASS"
end OriginalActualNativeAdjointDerivativeUniformBound


section OriginalNativeCFCSlotNormBound

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1500000 in
theorem original_native_CFC_one_form_bound_of_every_slot_bound
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)
      (a d : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q))
      (C : ℝ), 0 ≤ C →
      (∀ v : TangentSpace (𝓡 4) q, ‖d (fun _ => v)‖ ≤ C * ‖a (fun _ => v)‖) →
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis d‖ ≤
        C * ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis a‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g q a d C hC hSlot
  let bE := CFCMetricReadout.originalMetricONB g q
  have hD := CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis bE d
  have hA := CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis bE a
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [hD,mul_pow,hA,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro idx hidx
  simp only [PhysicalTangentMetric.PhysicalTangent.physicalTensor_apply]
  have hv : (fun i : Fin 1 => (bE (idx i)).val) = fun _ => (bE (idx 0)).val := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [hv]
  have h2 := (sq_le_sq₀ (norm_nonneg (d (fun _ => (bE (idx 0)).val)))
    (mul_nonneg hC (norm_nonneg (a (fun _ => (bE (idx 0)).val))))).mpr
      (hSlot (bE (idx 0)).val)
  simpa only [mul_pow] using h2

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)),
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis T‖ = ‖T 0‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g q T
  have hNorm := CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (CFCMetricReadout.originalMetricONB g q) T
  have hval (idx : Fin 0 → Fin 4) : PhysicalTangentMetric.PhysicalTangent.physicalTensor g q T
      (fun i => CFCMetricReadout.originalMetricONB g q (idx i)) = T 0 := by
    rw [PhysicalTangentMetric.PhysicalTangent.physicalTensor_apply]
    congr 1
    exact Subsingleton.elim _ _
  simp only [hval] at hNorm
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul] at hNorm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hNorm

#print axioms original_native_CFC_one_form_bound_of_every_slot_bound
#print axioms original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_CFC_ONEFORM_HILBERT_SCHMIDT_NORM_IS_CONTROLLED_BY_ALL_ACTUAL_NATIVE_SLOT_BOUNDS_AND_SCALAR_CFC_NORM_IS_LITERAL_FIBER_NORM_NO_CHANGED_METRIC_OR_COEFFICIENT_NORM_NOT_GLOBAL_PERTURBED_DA_OPERATOR_NOT_PASS"
end OriginalNativeCFCSlotNormBound


section OriginalQuantitativeZeroJetLinftyClosure
universe w

set_option maxHeartbeats 1400000 in
theorem original_jet_closure_bounded_linear_projection_has_quantitative_Linfty
    {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type w} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : Set H) (proj0 : H →L[ℝ] Lp F 2 μ) (C : ℝ≥0∞)
    (hCore : ∀ a ∈ R, eLpNorm (proj0 a) ∞ μ ≤ C * ENNReal.ofReal ‖a‖)
    (a : H) (ha : a ∈ closure R) :
    eLpNorm (proj0 a) ∞ μ ≤ (2*C) * ENNReal.ofReal ‖a‖ := by
  by_cases ha0 : a = 0
  · subst a
    rw [map_zero]
    calc
      eLpNorm ((0 : Lp F 2 μ) : X → F) ∞ μ = eLpNorm (0 : X → F) ∞ μ :=
        eLpNorm_congr_ae (Lp.coeFn_zero F 2 μ)
      _ = 0 := eLpNorm_zero
      _ ≤ _ := by simp
  · have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    obtain ⟨seq,hseq,hseq_tendsto⟩ := mem_closure_iff_seq_limit.mp ha
    have hsmall : ∀ᶠ n in atTop, ‖seq n‖ ≤ ‖a‖+‖a‖ :=
      (((continuous_norm.tendsto a).comp hseq_tendsto).eventually
        (Iio_mem_nhds (lt_add_of_pos_right ‖a‖ hapos))).mono (fun _ hn => hn.le)
    apply original_L2_limit_retains_eventual_Linfty_bound μ
      (fun n => proj0 (seq n)) (proj0 a) ((2*C)*ENNReal.ofReal ‖a‖)
        ((proj0.continuous.tendsto a).comp hseq_tendsto)
    filter_upwards [hsmall] with n hn
    calc
      _ ≤ C * ENNReal.ofReal ‖seq n‖ := hCore (seq n) (hseq n)
      _ ≤ C * ENNReal.ofReal (‖a‖+‖a‖) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        ring

#print axioms original_jet_closure_bounded_linear_projection_has_quantitative_Linfty
run_cmd Lean.logInfo "AGY30:ACTUAL_CORE_LINFTY_BOUND_EXTENDS_QUANTITATIVELY_TO_JET_CLOSURE_FOR_BOUNDED_LINEAR_ZERO_PROJECTION_WITH_UNIFORM_TWICE_CORE_CONSTANT_NO_PREFERRED_POINT_EVALUATION_NOT_YET_ACTUAL_ORIGINAL_CARRIER_LINFTY_CLM_OR_FINAL_INVERSE_NOT_PASS"
end OriginalQuantitativeZeroJetLinftyClosure


section OriginalScalarFirstNativeJetValue

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem original_smooth_scalar_tensor_has_smooth_native_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ T : ASDAdjoint.CovariantTensor E 0, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.SmoothSection E J (fun q => T q 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT
  exact contMDiffOn_univ.mp (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT
    Set.univ isOpen_univ (fun _ : Fin 0 => 0) (fun i => Fin.elim0 i))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem original_adjoint_scalar_first_native_jet_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      (T : ASDAdjoint.CovariantTensor E 0) (q : ASDGeometry.Complement G)
      (v : TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D T 1 q (fun _ => v) =
        D (fun x => T x 0) q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D T q v
  simp [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.covariantStep,CovariantSobolev.tensorRank,FiberBundle.extend_apply_self]
  apply congrArg (fun σ : ASDAdjoint.Section E => D σ q v)
  funext x
  exact congrArg (T x) (Subsingleton.elim _ _)

#print axioms original_smooth_scalar_tensor_has_smooth_native_section
#print axioms original_adjoint_scalar_first_native_jet_value
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_SCALAR_FIRST_NATIVE_JET_IS_LITERAL_NATIVE_CONNECTION_ON_SAME_SCALAR_SECTION_AND_ORIGINAL_SMOOTH_SCALAR_TENSOR_SUPPLIES_GENUINE_GLOBAL_SMOOTH_ADJOINT_SECTION_NO_ASSUMED_JET_VALUE_NOT_BOUNDED_DA_OPERATOR_NOT_PASS"
end OriginalScalarFirstNativeJetValue


section SameOriginalRawQuantitativeZeroJetLinfty

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2800000 in
theorem same_original_raw_actual_zeroJet_has_uniform_Linfty_jet_norm_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree k : ℕ), 4 ≤ k →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k,
      eLpNorm (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k a) ∞ S.measure ≤
        C * ENNReal.ofReal ‖a.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree k hk
  classical
  by_cases hP : Nonempty (ASDGeometry.Complement S.completion)
  · obtain ⟨C,hC,hCb⟩ := same_original_raw_has_global_uniform_original_core_H4_bound
      S hS (Classical.choice hP) degree k hk
    refine ⟨2*C,ENNReal.mul_ne_top (by norm_num) hC,?_⟩
    intro a
    let R := Set.range (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k)
    let proj0 : ASDDomains.JetSpace S.measure degree k →L[ℝ]
        Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree 0) 2 S.measure :=
      PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (k+1))
    have hCore : ∀ x ∈ R, eLpNorm (proj0 x) ∞ S.measure ≤ C * ENNReal.ofReal ‖x‖ := by
      rintro x ⟨c,rfl⟩
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (proj0 _))]
      apply eLpNormEssSup_le_of_ae_enorm_bound
      have hFn : (fun q => (proj0 (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k c)) q) =ᵐ[S.measure]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
            ASDDomains.coefficientBasis (fun _ => 1) c.val.val 0 :=
        (c.val.property.2 (0 : Fin (k+1))).coeFn_toLp
      filter_upwards [hFn] with q hq
      have hW := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet
        S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint
          c.val.val c.val.property.1 0) q
      simp only [AdjointHigherCovariantJets.smoothJetTensor_zero] at hW
      rw [hq,← hW]
      exact hCb c q
    exact original_jet_closure_bounded_linear_projection_has_quantitative_Linfty
      S.measure R proj0 C hCore a.val a.property
  · letI : IsEmpty (ASDGeometry.Complement S.completion) := not_nonempty_iff.mp hP
    refine ⟨0,by simp,?_⟩
    intro a
    have hzero : (fun q => (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k a) q) = 0 := Subsingleton.elim _ _
    change eLpNorm (fun q => (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k a) q) ∞ S.measure ≤ _
    rw [hzero]
    simp

#print axioms same_original_raw_actual_zeroJet_has_uniform_Linfty_jet_norm_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_ZERO_JET_HAS_A_UNIFORM_FINITE_LINFTY_BOUND_BY_THE_ACTUAL_FULL_JET_CLOSURE_NORM_FOR_ALL_ORIGINAL_SOBOLEV_ELEMENTS_ORDER_AT_LEAST_FOUR_NO_EXTRA_BASEPOINT_NOT_YET_CARRIER_LINFTY_CLM_NOT_PASS"
end SameOriginalRawQuantitativeZeroJetLinfty


section SameOriginalRawQuantitativePhysicalLinfty

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2000000 in
theorem same_original_raw_actual_weighted_physical_has_uniform_Linfty_jet_norm_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree k : ℕ), 4 ≤ k →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (a : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint degree k) (T : ASDAdjoint.CovariantTensor S.bundle degree),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k S.weight a T →
      eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)) ∞ S.measure ≤
        C * ENNReal.ofReal ‖a.val‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro degree k hk
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_zeroJet_has_uniform_Linfty_jet_norm_bound S hS degree k hk
  refine ⟨C,hC,?_⟩
  intro a T hPhys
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
  have hProd : AEStronglyMeasurable (fun q => S.weight q • z q) S.measure :=
    hW.1.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z)
  have hBound : ∀ᵐ q ∂S.measure, ‖S.weight q • z q‖ ≤ ‖z q‖ :=
    Filter.Eventually.of_forall fun q => by
      have hφ : ‖S.weight q‖ ≤ 1 := by
        simpa only [Real.norm_eq_abs,abs_of_pos (hW.1.2.1 q).1] using (hW.1.2.1 q).2
      calc
        ‖S.weight q • z q‖ = ‖S.weight q‖ * ‖z q‖ := norm_smul _ _
        _ ≤ 1 * ‖z q‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
        _ = _ := one_mul _
  calc
    _ = eLpNorm (fun q => S.weight q • z q) ∞ S.measure := eLpNorm_congr_ae hEq
    _ ≤ eLpNorm z ∞ S.measure := eLpNorm_mono_ae hProd hBound
    _ ≤ _ := hCb a

#print axioms same_original_raw_actual_weighted_physical_has_uniform_Linfty_jet_norm_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_PHYSICAL_WEIGHTED_TENSOR_READOUT_HAS_UNIFORM_LINFTY_BOUND_BY_SAME_ACTUAL_SOURCE_FULL_JET_NORM_WITH_ORIGINAL_WEIGHT_LE_ONE_AND_LITERAL_AE_REALIZATION_NO_EXTRA_BASEPOINT_NOT_YET_CARRIER_CLM_NOT_PASS"
end SameOriginalRawQuantitativePhysicalLinfty


section SameOriginalRawPhysicalCarrierLinftyCLM

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3200000 in
theorem same_original_raw_physical_higher_carrier_has_Linfty_clm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree k : ℕ), 4 ≤ k →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k)
      (read : X → ASDAdjoint.CovariantTensor S.bundle degree),
      (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree k S.weight (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ Z : X →L[ℝ] Lp (CovariantSobolev.JetValue
        (n := 4) (r := ASDDomains.coefficientDimension) degree 0) ∞ S.measure,
      ∀ x, (fun q => Z x q) =ᵐ[S.measure] fun q =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (read x q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro degree k hk X _ _ enc read hPhys hlin
  obtain ⟨J,hJi,hJval,hJrange,hJclosed⟩ := original_carrier_full_jet_clm S.bundle S.adjoint
    S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
      degree k S.weight (fun q => (hW.1.2.1 q).1.ne') X enc read hPhys hlin
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_weighted_physical_has_uniform_Linfty_jet_norm_bound
    S hS hW degree k hk
  let F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree 0
  let f : X → ASDGeometry.Complement S.completion → F := fun x q =>
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (read x q)
  have hf (x : X) : MemLp (f x) ∞ S.measure :=
    same_original_raw_actual_weighted_physical_representative_is_essentially_bounded
      S hS hW degree k hk (enc x) (read x) (hPhys x)
  have hread0 : read (0 : X) = 0 := by
    have h0 : read (0 : X) = read 0+read 0 := by
      simpa only [one_smul ℝ (0 : X),zero_add,one_smul ℝ (read (0 : X))] using hlin 0 0 1
    exact add_left_cancel (h0.symm.trans (add_zero (read 0)).symm)
  have hreadAdd (x y : X) : read (x+y) = read x+read y := by
    simpa only [one_smul ℝ y,one_smul ℝ (read y)] using hlin x y 1
  have hreadSmul (c : ℝ) (x : X) : read (c•x) = c•read x := by
    simpa only [zero_add,hread0] using hlin 0 x c
  have hfAdd (x y : X) : f (x+y) = f x+f y := by
    funext q
    dsimp only [f]
    rw [hreadAdd]
    simp only [Pi.add_apply,map_add]
  have hfSmul (c : ℝ) (x : X) : f (c•x) = c•f x := by
    funext q
    dsimp only [f]
    rw [hreadSmul]
    simp only [Pi.smul_apply,map_smul]
  let L : X →ₗ[ℝ] Lp F ∞ S.measure := {
    toFun := fun x => (hf x).toLp (f x)
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [(hf (x+y)).coeFn_toLp,(hf x).coeFn_toLp,(hf y).coeFn_toLp,
        Lp.coeFn_add ((hf x).toLp (f x)) ((hf y).toLp (f y))] with q hxy hx hy hadd
      rw [hxy,hadd]
      simp only [Pi.add_apply]
      rw [hx,hy]
      exact congrFun (hfAdd x y) q
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [(hf (c•x)).coeFn_toLp,(hf x).coeFn_toLp,
        Lp.coeFn_smul c ((hf x).toLp (f x))] with q hcx hx hsmul
      change ((hf (c•x)).toLp (f (c•x))) q = (c • (hf x).toLp (f x)) q
      rw [hcx,hsmul]
      simp only [Pi.smul_apply]
      rw [hx]
      exact congrFun (hfSmul c x) q }
  have hNorm (x : X) : ‖L x‖ ≤ (C.toReal*‖J‖)*‖x‖ := by
    have hb := hCb (enc x) (read x) (hPhys x)
    rw [← hJval x] at hb
    calc
      ‖L x‖ = (eLpNorm (f x) ∞ S.measure).toReal := Lp.norm_toLp (f x) (hf x)
      _ ≤ (C*ENNReal.ofReal ‖J x‖).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hb
      _ = C.toReal*‖J x‖ := by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)]
      _ ≤ C.toReal*(‖J‖*‖x‖) := by gcongr; exact J.le_opNorm x
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨L.mkContinuous (C.toReal*‖J‖) hNorm,?_⟩
  intro x
  exact (hf x).coeFn_toLp

#print axioms same_original_raw_physical_higher_carrier_has_Linfty_clm
run_cmd Lean.logInfo "AGY30:ACTUAL_HIGHER_ORIGINAL_PHYSICAL_CARRIER_HAS_A_GENUINE_BOUNDED_LINEAR_LINFTY_READOUT_WITH_LITERAL_ORIGINAL_PHYSICAL_AE_CFC_VALUES_FROM_SAME_JET_CLOSURE_NO_ADDED_NORM_OR_TOPOLOGY_NOT_FINAL_SCALAR_INVERSE_COULOMB_QUOTIENT_NOT_PASS"
end SameOriginalRawPhysicalCarrierLinftyCLM


section OriginalActualScalarFirstCFCJetDifferenceBound

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2600000 in
theorem original_actual_scalar_first_CFC_jet_connection_difference_bound :
    ∃ B : ℝ, 0 < B ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (Aref : E.NativeConnection)
      (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (T : ASDAdjoint.CovariantTensor E 0) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G),
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor E J g (ASDAdjoint.addToConnection E Aref a) DA T hT 1 q) -
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 1 q)‖ ≤
        B * ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (a q)‖ *
          ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)‖ := by
  obtain ⟨B,hB,hBb⟩ := original_actual_perturbed_adjoint_derivative_pointwise_uniform_bound
  refine ⟨B,hB,?_⟩
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g Aref Dref a DA T hT q
  let Tsec : ASDAdjoint.Section E := fun x => T x 0
  have hTsec : ASDAdjoint.SmoothSection E J Tsec :=
    original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  let jA := AdjointHigherCovariantJets.smoothJetTensor E J g
    (ASDAdjoint.addToConnection E Aref a) DA T hT 1 q
  let j0 := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 1 q
  have hDA (v : TangentSpace (𝓡 4) q) : jA (fun _ => v) = DA.val Tsec q v :=
    (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g
      (ASDAdjoint.addToConnection E Aref a) DA T hT 1 q) (fun _ => v)).trans
        (original_adjoint_scalar_first_native_jet_value E J g DA.val T q v)
  have hD0 (v : TangentSpace (𝓡 4) q) : j0 (fun _ => v) = Dref.val Tsec q v :=
    (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g
      Aref Dref T hT 1 q) (fun _ => v)).trans
        (original_adjoint_scalar_first_native_jet_value E J g Dref.val T q v)
  have hSlot (v : TangentSpace (𝓡 4) q) :
      ‖(jA-j0) (fun _ => v)‖ ≤ (B*‖T q 0‖) * ‖a q (fun _ => v)‖ := by
    change ‖jA (fun _ => v)-j0 (fun _ => v)‖ ≤ _
    rw [hDA,hD0]
    calc
      _ ≤ B * ‖a q (fun _ => v)‖ * ‖Tsec q‖ := hBb E J Aref Dref a DA Tsec hTsec q v
      _ = _ := mul_right_comm _ _ _
  have hCFC := original_native_CFC_one_form_bound_of_every_slot_bound
    E J g q (a q) (jA-j0) (B*‖T q 0‖) (mul_nonneg hB.le (norm_nonneg _)) hSlot
  calc
    _ = ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (jA-j0)‖ := by rw [map_sub]
    _ ≤ (B*‖T q 0‖) * ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (a q)‖ := hCFC
    _ = _ := by
      rw [original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g q (T q)]
      exact mul_right_comm _ _ _

#print axioms original_actual_scalar_first_CFC_jet_connection_difference_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_SCALAR_FIRST_CFC_JET_AT_AREF_PLUS_PHYSICAL_A_DIFFERS_FROM_REFERENCE_JET_BY_UNIFORM_ORIGINAL_FROBENIUS_PRODUCT_BOUND_OF_PHYSICAL_A_ONEFORM_AND_SAME_SCALAR_ZERO_JET_NO_ASSUMED_COMPARISON_OR_CHANGED_NORM_NOT_GLOBAL_DA_CLM_NOT_PASS"
end OriginalActualScalarFirstCFCJetDifferenceBound


section OriginalActualNativeAdjointTrivializationIsometry

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1300000 in
theorem original_actual_native_adjoint_trivialization_equals_unitary_conjugation
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet)
      (T : ASDAdjoint.Fiber E q),
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearEquivAt ℝ q hq T =
        AdjointUnitaryConjugation.adjointConjugation E q (J.unitaryFrame a q hq) T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a q hq T
  apply Subtype.ext
  exact (J.frame_conjugation a q hq T).trans
    (congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E q (J.unitaryFrame a q hq)) T).symm

set_option synthInstance.maxHeartbeats 100000 in
theorem original_actual_native_adjoint_trivialization_preserves_original_fiber_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet)
      (T : ASDAdjoint.Fiber E q),
      ‖(trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearEquivAt ℝ q hq T‖ = ‖T‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a q hq T
  rw [original_actual_native_adjoint_trivialization_equals_unitary_conjugation E J a q hq T]
  exact (AdjointUnitaryConjugation.adjointConjugation E q (J.unitaryFrame a q hq)).norm_map T

#print axioms original_actual_native_adjoint_trivialization_equals_unitary_conjugation
#print axioms original_actual_native_adjoint_trivialization_preserves_original_fiber_norm
run_cmd Lean.logInfo "AGY30:ACTUAL_GIVEN_ADJOINT_NATIVE_TRIVIALIZATION_IS_THE_ORIGINAL_UNITARY_CONJUGATION_AND_PRESERVES_ORIGINAL_TRACE_FROBENIUS_FIBER_NORM_NOT_AN_ASSUMED_UNITARY_NATIVE_FRAME_OR_CFC_MODEL_PRODUCT_NOT_PASS"
end OriginalActualNativeAdjointTrivializationIsometry


section OriginalActualNativeAdjointFixedGram

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1500000 in
theorem original_actual_native_adjoint_fiberGram_is_fixed_model_Gram
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (q : ASDGeometry.Complement G),
      CovariantSobolev.fiberGram ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) b q =
        Matrix.gram ℝ b := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r b q
  let U := J.unitaryFrame q q (mem_baseSet_trivializationAt _ _ q)
  let C := AdjointUnitaryConjugation.adjointConjugation E q U
  let e := CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
  have he (T : ASDAdjoint.Fiber E q) : e T = C T :=
    original_actual_native_adjoint_trivialization_equals_unitary_conjugation
      E J q q (mem_baseSet_trivializationAt _ _ q) T
  have hi (T : ASDAdjoint.AdjointModel) : e.symm T = C.symm T := by
    apply e.injective
    rw [e.apply_symm_apply,he,C.apply_symm_apply]
  ext i j
  change inner ℝ (e.symm (b i)) (e.symm (b j)) = inner ℝ (b i) (b j)
  rw [hi,hi]
  exact C.symm.inner_map_map (b i) (b j)

#print axioms original_actual_native_adjoint_fiberGram_is_fixed_model_Gram
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_ADJOINT_FIBER_GRAM_EQUALS_FIXED_ORIGINAL_MODEL_GRAM_FOR_THE_SAME_ARBITRARY_COMPUTATIONAL_BASIS_NOT_ASSUMED_ORTHONORMAL_BASIS_NOT_PASS"
end OriginalActualNativeAdjointFixedGram

section OriginalFixedModelCFCCoefficientEquivalence

open scoped MatrixOrder Matrix.Norms.L2Operator

def originalModelCFCCoefficientLinear (r : ℕ)
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    ASDAdjoint.AdjointModel →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun A := WithLp.toLp 2 (fun i => ∑ j : Fin r,
    CFC.sqrt (Matrix.gram ℝ b) i j * b.repr A j)
  map_add' A B := by
    apply PiLp.ext
    intro i
    simp only [PiLp.toLp_apply,map_add,Finsupp.add_apply,mul_add,Finset.sum_add_distrib]
    rfl
  map_smul' c A := by
    apply PiLp.ext
    intro i
    simp only [PiLp.toLp_apply,map_smul,Finsupp.smul_apply,smul_eq_mul]
    change (∑ j : Fin r, CFC.sqrt (Matrix.gram ℝ b) i j * (c*b.repr A j)) =
      c*(∑ j : Fin r, CFC.sqrt (Matrix.gram ℝ b) i j * b.repr A j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

theorem originalModelCFCCoefficientLinear_bijective (r : ℕ)
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    Function.Bijective (originalModelCFCCoefficientLinear r b) := by
  let S := CFC.sqrt (Matrix.gram ℝ b)
  have hG : (Matrix.gram ℝ b).PosDef := Matrix.posDef_gram_of_linearIndependent b.linearIndependent
  have hu : IsUnit S := (CFC.isUnit_sqrt_iff _ hG.posSemidef.nonneg).2 hG.isUnit
  constructor
  · intro A B h
    apply b.equivFun.injective
    apply (Matrix.mulVec_injective_iff_isUnit).2 hu
    exact congrArg WithLp.ofLp h
  · intro v
    obtain ⟨c,hc⟩ := (Matrix.mulVec_surjective_iff_isUnit).2 hu (WithLp.ofLp v)
    refine ⟨b.equivFun.symm c,?_⟩
    apply PiLp.ext
    intro i
    change (S *ᵥ b.equivFun (b.equivFun.symm c)) i = v i
    rw [b.equivFun.apply_symm_apply,hc]

def originalModelCFCCoefficientEquiv (r : ℕ)
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    ASDAdjoint.AdjointModel ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (LinearEquiv.ofBijective (originalModelCFCCoefficientLinear r b)
    (originalModelCFCCoefficientLinear_bijective r b)).toContinuousLinearEquiv

theorem originalModelCFCCoefficientEquiv_full_value (r : ℕ)
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (A : ASDAdjoint.AdjointModel)
    (i : Fin r) :
    originalModelCFCCoefficientEquiv r b A i =
      ∑ j : Fin r, CFC.sqrt (Matrix.gram ℝ b) i j * b.repr A j := rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1400000 in
theorem original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (q : ASDGeometry.Complement G) (T : ASDAdjoint.Fiber E q),
      CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q b T =
        originalModelCFCCoefficientEquiv r b
          (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r b q T
  apply PiLp.ext
  intro i
  change (∑ j : Fin r, CFC.sqrt (CovariantSobolev.fiberGram
    ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) b q) i j *
      b.repr (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel q T) j) = _
  rw [original_actual_native_adjoint_fiberGram_is_fixed_model_Gram E J r b q]
  rfl

#print axioms originalModelCFCCoefficientLinear_bijective
#print axioms originalModelCFCCoefficientEquiv_full_value
#print axioms original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC
run_cmd Lean.logInfo "AGY30:SAME_LITERAL_CFC_SQRT_OF_FIXED_ORIGINAL_GRAM_GIVES_CONTINUOUS_LINEAR_EQUIVALENCE_AND_EXACT_NATIVE_FIBER_READOUT_VALUE_NO_ORTHONORMAL_BASIS_REPLACEMENT_NOT_PASS"
end OriginalFixedModelCFCCoefficientEquivalence

section OriginalModelActualCommutatorBilinear

theorem original_model_actual_commutator_mem (A B : ASDAdjoint.AdjointModel) :
    ((ASDAdjoint.FrobeniusEnd.operatorEquiv ASDSectors.SU2Model).symm
      ((ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B) -
       (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A))) ∈
      ASDAdjoint.adjointSubmodule ASDSectors.SU2Model := by
  have hA : star (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A) =
      -ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A := skewAdjoint.mem_iff.mp A.property.1
  have hB : star (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B) =
      -ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B := skewAdjoint.mem_iff.mp B.property.1
  constructor
  · change star ((ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A) *
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B) -
      (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B) *
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A)) = _
    simp only [star_sub,star_mul,hA,hB,neg_mul_neg]
    exact (neg_sub _ _).symm
  · change LinearMap.trace ℂ ASDSectors.SU2Model
      ((ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A).toLinearMap *
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B).toLinearMap -
       (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B).toLinearMap *
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A).toLinearMap) = 0
    rw [map_sub,LinearMap.trace_mul_comm]
    exact sub_self _

def originalModelCommutator (A B : ASDAdjoint.AdjointModel) : ASDAdjoint.AdjointModel :=
  ⟨(ASDAdjoint.FrobeniusEnd.operatorEquiv ASDSectors.SU2Model).symm
      ((ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B) -
       (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A)),
    original_model_actual_commutator_mem A B⟩

theorem originalModelCommutator_full_value (A B : ASDAdjoint.AdjointModel) :
    ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (originalModelCommutator A B) =
      (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B) -
      (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A) := rfl

def originalModelCommutatorRight (A : ASDAdjoint.AdjointModel) :
    ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel :=
  LinearMap.toContinuousLinearMap {
    toFun := originalModelCommutator A
    map_add' B C := by
      apply Subtype.ext
      let a := ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A
      let b := ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B
      let c := ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model C
      change a.comp (b+c) - (b+c).comp a =
        (a.comp b-b.comp a) + (a.comp c-c.comp a)
      simp only [ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp]
      abel
    map_smul' c B := by
      apply Subtype.ext
      let a := ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A
      let b := ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B
      change a.comp (c • b) - (c • b).comp a = c • (a.comp b-b.comp a)
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply,smul_sub]
      have hs : a (c • b x) = c • a (b x) := (a.restrictScalars ℝ).map_smul c (b x)
      rw [hs] }

def originalModelCommutatorBilinear :
    ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel :=
  LinearMap.toContinuousLinearMap {
    toFun := originalModelCommutatorRight
    map_add' A B := by
      apply ContinuousLinearMap.ext
      intro C
      apply Subtype.ext
      let a := ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A
      let b := ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B
      let c := ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model C
      change (a+b).comp c - c.comp (a+b) =
        (a.comp c-c.comp a) + (b.comp c-c.comp b)
      simp only [ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp]
      abel
    map_smul' c A := by
      apply ContinuousLinearMap.ext
      intro B
      apply Subtype.ext
      let a := ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A
      let b := ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B
      change (c • a).comp b - b.comp (c • a) = c • (a.comp b-b.comp a)
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply,smul_sub]
      have hs : b (c • a x) = c • b (a x) := (b.restrictScalars ℝ).map_smul c (a x)
      rw [hs] }

theorem originalModelCommutatorBilinear_full_value (A B : ASDAdjoint.AdjointModel) :
    ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (originalModelCommutatorBilinear A B) =
      (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B) -
      (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B).comp
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A) := rfl

#print axioms originalModelCommutatorBilinear_full_value
run_cmd Lean.logInfo "AGY30:ORIGINAL_TRACELESS_SKEW_HERMITIAN_MODEL_COMMUTATOR_IS_AN_ACTUAL_BOUNDED_BILINEAR_MAP_WITH_LITERAL_ORIGINAL_COMPOSITION_MINUS_REVERSED_COMPOSITION_VALUE_NOT_GLOBAL_DA_L2_OPERATOR_NOT_PASS"
end OriginalModelActualCommutatorBilinear


section OriginalActualCFCModelCommutatorValue

def originalModelCFCCommutator (r : ℕ)
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  let R := originalModelCFCCoefficientEquiv r b
  ((ContinuousLinearMap.compL ℝ ASDAdjoint.AdjointModel ASDAdjoint.AdjointModel
      (EuclideanSpace ℝ (Fin r)) R.toContinuousLinearMap).comp
      originalModelCommutatorBilinear).bilinearComp
    R.symm.toContinuousLinearMap R.symm.toContinuousLinearMap

theorem originalModelCFCCommutator_full_value (r : ℕ)
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (a t : EuclideanSpace ℝ (Fin r)) :
    originalModelCFCCommutator r b a t =
      originalModelCFCCoefficientEquiv r b
        (originalModelCommutator
          ((originalModelCFCCoefficientEquiv r b).symm a)
          ((originalModelCFCCoefficientEquiv r b).symm t)) := rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
theorem original_actual_native_scalar_connection_difference_has_fixed_model_bracket_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
        (DA.val T q v-Dref.val T q v) =
      originalModelCommutator
        (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel q (a q (fun _ => v)))
        (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel q (T q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro Aref Dref a DA T hT q v
  let U := J.unitaryFrame q q (mem_baseSet_trivializationAt _ _ q)
  let C := AdjointUnitaryConjugation.adjointConjugation E q U
  have he (X : ASDAdjoint.Fiber E q) :
      CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q X = C X :=
    original_actual_native_adjoint_trivialization_equals_unitary_conjugation
      E J q q (mem_baseSet_trivializationAt _ _ q) X
  rw [he,he,he]
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model
    (C (DA.val T q v-Dref.val T q v)) =
    ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model
      (originalModelCommutator (C (a q (fun _ => v))) (C (T q)))
  rw [originalModelCommutator_full_value]
  apply ContinuousLinearMap.ext
  intro w
  have hd : ASDAdjoint.AdjointFiber.toEnd _ (DA.val T q v-Dref.val T q v) (U.symm w) =
      ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v))
        (ASDAdjoint.AdjointFiber.toEnd _ (T q) (U.symm w)) -
      ASDAdjoint.AdjointFiber.toEnd _ (T q)
        (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) (U.symm w)) := by
    change ASDAdjoint.AdjointFiber.toEnd _ (DA.val T q v) (U.symm w) -
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (U.symm w) = _
    rw [original_actual_perturbed_adjoint_derivative_literal_fiber_value E J Aref Dref a DA T hT q v]
    abel
  change U (ASDAdjoint.AdjointFiber.toEnd _ (DA.val T q v-Dref.val T q v) (U.symm w)) =
    U (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v))
      (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ (T q) (U.symm w))))) -
    U (ASDAdjoint.AdjointFiber.toEnd _ (T q)
      (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) (U.symm w)))))
  rw [hd,U.symm_apply_apply,U.symm_apply_apply,map_sub]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1500000 in
theorem original_actual_native_scalar_connection_difference_has_fixed_CFC_bilinear_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q b
        (DA.val T q v-Dref.val T q v) =
      originalModelCFCCommutator r b
        (CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q b (a q (fun _ => v)))
        (CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q b (T q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r b Aref Dref a DA T hT q v
  rw [original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q,
      original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q,
      original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q,
      originalModelCFCCommutator_full_value,
      ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
      original_actual_native_scalar_connection_difference_has_fixed_model_bracket_value E J Aref Dref a DA T hT q v]

#print axioms originalModelCFCCommutator_full_value
#print axioms original_actual_native_scalar_connection_difference_has_fixed_model_bracket_value
#print axioms original_actual_native_scalar_connection_difference_has_fixed_CFC_bilinear_value
run_cmd Lean.logInfo "AGY30:ACTUAL_SCALAR_CONNECTION_DIFFERENCE_HAS_LITERAL_FIXED_BOUNDED_CFC_BILINEAR_COMMUTATOR_VALUE_FROM_THE_SAME_NATIVE_UNITARY_FRAME_AND_EXACT_ORIGINAL_SQRT_GRAM_COORDINATES_NOT_JUST_A_NORM_ESTIMATE_NOT_PASS"
end OriginalActualCFCModelCommutatorValue


section OriginalCFCScalarOneFormBilinearAction

def originalCFCCoefficientSlot (r p : ℕ) (α : Fin p → Fin 4) :
    CovariantSobolev.JetValue (n := 4) (r := r) p 0 →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 (fun i => v (α,i))
    map_add' := by intro v w; apply PiLp.ext; intro i; rfl
    map_smul' := by intro c v; apply PiLp.ext; intro i; rfl }

def originalCFCOneFormCommutatorRight (r : ℕ)
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (a : CovariantSobolev.JetValue (n := 4) (r := r) 1 0) :
    CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →L[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 1 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun t => WithLp.toLp 2 (fun idx =>
      originalModelCFCCommutator r b (originalCFCCoefficientSlot r 1 idx.1 a)
        (originalCFCCoefficientSlot r 0 0 t) idx.2)
    map_add' := by
      intro t s
      apply PiLp.ext
      intro idx
      change originalModelCFCCommutator r b (originalCFCCoefficientSlot r 1 idx.1 a)
          (originalCFCCoefficientSlot r 0 0 (t+s)) idx.2 = _
      simp only [map_add,PiLp.add_apply]
    map_smul' := by
      intro c t
      apply PiLp.ext
      intro idx
      change originalModelCFCCommutator r b (originalCFCCoefficientSlot r 1 idx.1 a)
          (originalCFCCoefficientSlot r 0 0 (c • t)) idx.2 = _
      simp only [map_smul,PiLp.smul_apply]
      rfl }

def originalCFCOneFormCommutatorBilinear (r : ℕ)
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    CovariantSobolev.JetValue (n := 4) (r := r) 1 0 →L[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →L[ℝ]
        CovariantSobolev.JetValue (n := 4) (r := r) 0 1 :=
  LinearMap.toContinuousLinearMap {
    toFun := originalCFCOneFormCommutatorRight r b
    map_add' := by
      intro a c
      apply ContinuousLinearMap.ext
      intro t
      apply PiLp.ext
      intro idx
      change originalModelCFCCommutator r b (originalCFCCoefficientSlot r 1 idx.1 (a+c))
          (originalCFCCoefficientSlot r 0 0 t) idx.2 = _
      simp only [map_add,ContinuousLinearMap.add_apply,PiLp.add_apply]
      rfl
    map_smul' := by
      intro c a
      apply ContinuousLinearMap.ext
      intro t
      apply PiLp.ext
      intro idx
      change originalModelCFCCommutator r b (originalCFCCoefficientSlot r 1 idx.1 (c • a))
          (originalCFCCoefficientSlot r 0 0 t) idx.2 = _
      simp only [map_smul,ContinuousLinearMap.smul_apply,PiLp.smul_apply]
      rfl }

theorem originalCFCOneFormCommutatorBilinear_full_value (r : ℕ)
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (a : CovariantSobolev.JetValue (n := 4) (r := r) 1 0)
    (t : CovariantSobolev.JetValue (n := 4) (r := r) 0 0)
    (idx : (Fin 1 → Fin 4) × Fin r) :
    originalCFCOneFormCommutatorBilinear r b a t idx =
      originalModelCFCCommutator r b
        (WithLp.toLp 2 (fun i => a (idx.1,i)))
        (WithLp.toLp 2 (fun i => t (0,i))) idx.2 := rfl

universe w z t
set_option maxHeartbeats 500000 in
theorem original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type t} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) (a : P → E) (ha : MemLp a ∞ μ) :
    ∃ R : Lp F 2 μ →L[ℝ] Lp H 2 μ,
      ∀ u, (fun p => R u p) =ᵐ[μ] fun p => B (a p) (u p) := by
  have hf : eLpNormEssSup a μ < ⊤ := eLpNormEssSup_le_eLpNorm_top.trans_lt ha
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hf
  have hm : AEStronglyMeasurable (fun p => B (a p)) μ :=
    B.continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable
  have hb : ∀ᵐ p ∂μ, ‖B (a p)‖ ≤ ‖B‖*(C : ℝ) := by
    filter_upwards [hC] with p hp
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (show ‖a p‖ ≤ (C : ℝ) from hp) (norm_nonneg _))
  obtain ⟨R,hR,hRv⟩ := bounded_real_operator_L2_multiplier_ae μ (fun p => B (a p)) hm
    (‖B‖*(C : ℝ)) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg B) C.coe_nonneg) hb
  exact ⟨R,hRv⟩

#print axioms originalCFCOneFormCommutatorBilinear_full_value
#print axioms original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier
run_cmd Lean.logInfo "AGY30:LITERAL_ORIGINAL_CFC_ONEFORM_SCALAR_COMMUTATOR_IS_BOUNDED_BILINEAR_AND_ANY_ACTUAL_LINFTY_COEFFICIENT_FIELD_GIVES_AN_L2_CLM_WITH_THE_SAME_AE_PRODUCT_VALUES_NO_EXTRA_MEASURABILITY_ASSUMPTION_ON_CHOSEN_UNITARY_FRAMES_NOT_PASS"
end OriginalCFCScalarOneFormBilinearAction


section OriginalActualScalarFirstJetFixedCoefficientValue

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
theorem original_actual_scalar_first_CFC_jet_difference_is_same_fixed_bilinear_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (T : ASDAdjoint.CovariantTensor E 0)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
    ∀ q : ASDGeometry.Complement G,
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor E J g
          (ASDAdjoint.addToConnection E Aref a) DA T hT 1 q) -
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 1 q) =
      originalCFCOneFormCommutatorBilinear _ ASDDomains.coefficientBasis
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (a q))
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g Aref Dref a DA T hT q
  let Tsec : ASDAdjoint.Section E := fun x => T x 0
  have hTs : ASDAdjoint.SmoothSection E J Tsec :=
    original_smooth_scalar_tensor_has_smooth_native_section E J T hT
  apply PiLp.ext
  intro idx
  change (Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension at idx
  let v := CovariantSobolev.metricFrame g q (idx.1 0)
  have hα : idx.1 = fun _ : Fin 1 => idx.1 0 :=
    funext (fun j => congrArg idx.1 (Subsingleton.elim j 0))
  have hslots (c : ASDAdjoint.CovariantTensor E 1) :
      (WithLp.toLp 2 (fun i =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (c q) (idx.1,i))) =
      CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q
        ASDDomains.coefficientBasis (c q (fun _ => v)) := by
    rw [hα]
    rfl
  have hzero : (fun j : Fin 0 => CovariantSobolev.metricFrame g q ((0 : Fin 0 → Fin 4) j)) = 0 :=
    Subsingleton.elim _ _
  have hslot0 :
      (WithLp.toLp 2 (fun i =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q) (0,i))) =
      CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q
        ASDDomains.coefficientBasis (Tsec q) := by
    apply PiLp.ext
    intro i
    change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis q (T q _) i = _
    rw [hzero]
    rfl
  have hj (Ac : E.NativeConnection) (Dc : ASDAdjoint.NativeAdjointConnection E J Ac) :
      (AdjointHigherCovariantJets.smoothJetTensor E J g Ac Dc T hT 1 q)
        (fun j => CovariantSobolev.metricFrame g q (idx.1 j)) = Dc.val Tsec q v := by
    rw [hα]
    exact (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g
      Ac Dc T hT 1 q) (fun _ => v)).trans
      (original_adjoint_scalar_first_native_jet_value E J g Dc.val T q v)
  have hB : originalCFCOneFormCommutatorBilinear _ ASDDomains.coefficientBasis
      (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (a q))
      (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)) idx =
      originalModelCFCCommutator _ ASDDomains.coefficientBasis
        (CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q
          ASDDomains.coefficientBasis (a q (fun _ => v)))
        (CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q
          ASDDomains.coefficientBasis (Tsec q)) idx.2 :=
    congrArg₂ (fun X Y => originalModelCFCCommutator _ ASDDomains.coefficientBasis X Y idx.2)
      (hslots a) hslot0
  have he := original_actual_native_scalar_connection_difference_has_fixed_CFC_bilinear_value
    E J _ ASDDomains.coefficientBasis Aref Dref a DA Tsec hTs q v
  rw [map_sub] at he
  have hi := congrArg (fun z => z idx.2) he
  calc
    _ = (CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q
          ASDDomains.coefficientBasis (DA.val Tsec q v)) idx.2 -
        (CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q
          ASDDomains.coefficientBasis (Dref.val Tsec q v)) idx.2 := by
      change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis q
          ((AdjointHigherCovariantJets.smoothJetTensor E J g (ASDAdjoint.addToConnection E Aref a)
            DA T hT 1 q) (fun j => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 -
        CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis q
          ((AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 1 q)
            (fun j => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 = _
      rw [hj,hj]
      rfl
    _ = originalModelCFCCommutator _ ASDDomains.coefficientBasis
        (CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q
          ASDDomains.coefficientBasis (a q (fun _ => v)))
        (CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q
          ASDDomains.coefficientBasis (Tsec q)) idx.2 := hi
    _ = _ := hB.symm

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem same_original_raw_actual_aRef_commutator_has_bounded_L2_scalar_to_oneform_map
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (aRef : ASDAdjoint.CovariantTensor S.bundle 1)
      (aH : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 S.order),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 S.order S.weight aH aRef →
    ∃ R : Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) 2 S.measure →L[ℝ]
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0) 2 S.measure,
      ∀ u, (fun q => R u q) =ᵐ[S.measure] fun q =>
        originalCFCOneFormCommutatorBilinear _ ASDDomains.coefficientBasis
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (aRef q)) (u q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro aRef aH hPhys
  exact original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier S.measure
    (originalCFCOneFormCommutatorBilinear _ ASDDomains.coefficientBasis)
    (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (aRef q))
    (same_original_raw_actual_aRef_has_original_CFC_Linfty S hS hW aRef aH hPhys)

#print axioms original_actual_scalar_first_CFC_jet_difference_is_same_fixed_bilinear_value
#print axioms same_original_raw_actual_aRef_commutator_has_bounded_L2_scalar_to_oneform_map
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_AREF_HAS_AN_ACTUAL_BOUNDED_L2_SCALAR_TO_ONEFORM_COMMUTATOR_OPERATOR_AND_ITS_FIXED_CFC_BILINEAR_VALUE_IS_THE_LITERAL_SMOOTH_NATIVE_DA_MINUS_DREF_FIRST_JET_VALUE_NO_ADDITIONAL_LINFTY_EMBEDDING_SUPPLIER_OR_CHANGED_COEFFICIENTS_NOT_FINAL_GLOBAL_DA_OR_SCALAR_INVERSE_NOT_PASS"
end OriginalActualScalarFirstJetFixedCoefficientValue


section OriginalActualSmoothJetCFCValue

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_unweighted_native_smooth_jet_is_original_CFC_readout
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (degree : ℕ)
      (T : ASDAdjoint.CovariantTensor E degree)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (k : ℕ) (q : ASDGeometry.Complement G),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T k q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT k q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D degree T hT k q
  apply PiLp.ext
  intro idx
  change 1*CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis q
      (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T k q
        (fun j => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 = _
  rw [one_mul]
  exact congrArg (fun x => CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis q x idx.2)
    (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT k q)
      (fun j => CovariantSobolev.metricFrame g q (idx.1 j))).symm

#print axioms original_unweighted_native_smooth_jet_is_original_CFC_readout
end OriginalActualSmoothJetCFCValue

section OriginalActualPerturbedWeightedGradientCore

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2400000 in
theorem original_actual_perturbed_weighted_gradient_on_original_scalar_core
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (aRef : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref aRef)),
      MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (aRef q)) ∞ μ →
    ∀ (φ : ASDGeometry.Complement G → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ p, φ p ≠ 0) →
    let a := fun p i => (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ p))
      ((mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ p) (CovariantSobolev.metricFrame g p i));
      Measurable a →
      (∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ (∀ p, ‖φ p‖ ≤ C) ∧ ∀ p, ‖a p‖ ≤ B) →
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ Aref Dref 0 k)
      (read : X → ASDAdjoint.CovariantTensor E 0),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 k φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ N : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 1) 2 μ,
      ∀ t : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref 0 k,
        (fun p => N (enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref 0 k t)) p) =ᵐ[μ]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g DA.val ASDDomains.coefficientBasis
            (fun _ => 1) (fun q => φ q • t.val.val q) 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ Aref Dref hμ aRef DA haRef φ hφ hφnz a ha hbd k hk X _ _ enc read hPhys hlin
  obtain ⟨N0,hN0⟩ := original_reference_weighted_gradient_from_actual_weight_coefficients
    E J atlas g μ Aref Dref hμ φ hφ hφnz ha hbd k hk X enc read hPhys hlin
  obtain ⟨C,B,hC,hB,hCb,hBb⟩ := hbd
  obtain ⟨Z,hZi,hZval,hZread⟩ := original_carrier_zeroJet_clm E J atlas g μ Aref Dref hμ
    0 k φ hφnz X enc read hPhys hlin
  obtain ⟨M,hMn,hMv⟩ := bounded_real_scalar_L2_multiplier μ
    (F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0)
    φ hφ.continuous.measurable C hC hCb
  obtain ⟨Q,hQv⟩ := original_bounded_bilinear_Linfty_field_gives_actual_L2_multiplier μ
    (originalCFCOneFormCommutatorBilinear _ ASDDomains.coefficientBasis)
    (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (aRef q)) haRef
  change Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) 2 μ →L[ℝ]
    Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 1) 2 μ at Q
  let N := N0 + Q.comp (M.comp Z)
  refine ⟨N,?_⟩
  intro t
  let x := enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref 0 k t)
  let U : ASDAdjoint.CovariantTensor E 0 := fun q => φ q • t.val.val q
  have hU : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U :=
    original_smooth_scalar_mul_tensor E J φ hφ 0 t.val.val t.val.property.1
  have hZcore : (fun p => Z x p) =ᵐ[μ]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) t.val.val 0 := by
    have he : Z x = (t.val.property.2 0).toLp
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) t.val.val 0) := by
      rw [hZval]
      change ASDDomains.zeroJet E J atlas g μ Aref Dref 0 k (enc (enc.symm _)) = _
      rw [enc.apply_symm_apply]
      rfl
    exact he.symm ▸ (t.val.property.2 0).coeFn_toLp
  have hz (p : ASDGeometry.Complement G) :
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) t.val.val 0 p =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g p ASDDomains.coefficientBasis (t.val.val p) := by
    rw [congrFun (original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref t.val.val) p]
    apply PiLp.ext
    intro idx
    exact one_mul _
  have hd (p : ASDGeometry.Complement G) :
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g DA.val ASDDomains.coefficientBasis
        (fun _ => 1) U 1 p -
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) U 1 p =
      originalCFCOneFormCommutatorBilinear _ ASDDomains.coefficientBasis
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g p ASDDomains.coefficientBasis (aRef p))
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g p ASDDomains.coefficientBasis (U p)) :=
    (congrArg₂ (fun X Y => X-Y)
      (original_unweighted_native_smooth_jet_is_original_CFC_readout E J g _ DA 0 U hU 1 p)
      (original_unweighted_native_smooth_jet_is_original_CFC_readout E J g _ Dref 0 U hU 1 p)).trans
    (original_actual_scalar_first_CFC_jet_difference_is_same_fixed_bilinear_value
      E J g Aref Dref aRef DA U hU p)
  filter_upwards [hN0 t,hQv (M (Z x)),hMv (Z x),hZcore,
    Lp.coeFn_add (N0 x) (Q (M (Z x)))] with p h0 hq hm hz0 hadd
  change (N0 x+Q (M (Z x))) p = _
  change (N0 x+Q (M (Z x))) p = N0 x p+Q (M (Z x)) p at hadd
  have hmU : M (Z x) p = CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      ASDAdjoint.AdjointModel g p ASDDomains.coefficientBasis (U p) := by
    calc
      _ = φ p • Z x p := hm
      _ = φ p • CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g p ASDDomains.coefficientBasis (t.val.val p) :=
        congrArg (fun z => φ p • z) (hz0.trans (hz p))
      _ = _ := (map_smul (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g p ASDDomains.coefficientBasis) (φ p) (t.val.val p)).symm
  calc
    _ = N0 x p+Q (M (Z x)) p := hadd
    _ = CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) U 1 p +
        originalCFCOneFormCommutatorBilinear _ ASDDomains.coefficientBasis
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            ASDAdjoint.AdjointModel g p ASDDomains.coefficientBasis (aRef p))
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            ASDAdjoint.AdjointModel g p ASDDomains.coefficientBasis (U p)) :=
      congrArg₂ (fun X Y => X+Y) h0 (hq.trans (congrArg
        (originalCFCOneFormCommutatorBilinear _ ASDDomains.coefficientBasis
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            ASDAdjoint.AdjointModel g p ASDDomains.coefficientBasis (aRef p))) hmU))
    _ = _ := (add_comm _ _).trans (sub_eq_iff_eq_add.mp (hd p)).symm

#print axioms original_actual_perturbed_weighted_gradient_on_original_scalar_core
run_cmd Lean.logInfo "AGY30:ACTUAL_AREF_PLUS_PHYSICAL_ONEFORM_WEIGHTED_GRADIENT_IS_A_BOUNDED_CLM_ON_SAME_ORIGINAL_SCALAR_CARRIER_WITH_LITERAL_DA_FIRST_JET_VALUES_ON_ITS_ORIGINAL_DENSE_ORBIFOLD_CORE_NOT_AN_ASSUMED_DA_SUPPLIER_NOT_FINAL_GREEN_OR_SCALAR_INVERSE_NOT_PASS"
end OriginalActualPerturbedWeightedGradientCore


section SameOriginalRawActualPerturbedWeightedGradient

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
theorem same_original_raw_actual_DA_weighted_gradient_on_same_scalar_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    (∀ a : ASDGeometry.Complement S.completion,
      @Measurable (ASDGeometry.Complement S.completion) (Model 4 →L[ℝ] Model 4) (borel _) (borel _)
        (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ q))) →
    (∀ s : Completion.Surface disk, ∃ F : Model 4 → ℝ,
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        F z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        F (ASDAdjoint.deckCoordinates ν k z) = F z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < F z)) →
    ∀ (region : Bool → Set (ASDGeometry.Complement S.completion)),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    ∀ (aRef : ASDAdjoint.CovariantTensor S.bundle 1)
      (aH : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 S.order),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 S.order S.weight aH aRef →
    ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint
        (ASDAdjoint.addToConnection S.bundle S.reference.val.val aRef))
      (k : ℕ) (hk : 1 ≤ k) (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 k)
      (read : X → ASDAdjoint.CovariantTensor S.bundle 0),
      (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 k S.weight (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ N : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 1) 2 S.measure,
      ∀ t : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 k,
        (fun p => N (enc.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 k t)) p) =ᵐ[S.measure]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric DA.val
            ASDDomains.coefficientBasis (fun _ => 1) (fun q => S.weight q • t.val.val q) 1 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hframe hF region hopen hread aRef aH hPhys DA k hk X _ _ enc read hPhysX hlinX
  obtain ⟨B,hB,ha,hb,hc,hBa,hBb,hCb⟩ :=
    same_original_raw_supplies_actual_normalized_weight_coefficients S hS hW hframe hF region hopen hread
  have hφ : ∀ p, ‖S.weight p‖ ≤ 1 := fun p => by
    simpa only [Real.norm_eq_abs,abs_of_pos (hW.1.2.1 p).1] using (hW.1.2.1 p).2
  exact original_actual_perturbed_weighted_gradient_on_original_scalar_core
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume
    aRef DA (same_original_raw_actual_aRef_has_original_CFC_Linfty S hS hW aRef aH hPhys)
    S.weight hW.1.1 (fun p => ne_of_gt (hW.1.2.1 p).1) ha
    ⟨1,B,by norm_num,hB.le,hφ,hBa⟩ k hk X enc read hPhysX hlinX

#print axioms same_original_raw_actual_DA_weighted_gradient_on_same_scalar_core
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_FULL_AXIS_WEIGHT_ACTUAL_HIGH_PHYSICAL_AREF_AND_GIVEN_DA_SUPPLY_BOUNDED_WEIGHTED_SCALAR_DA_GRADIENT_WITH_LITERAL_ORIGINAL_DENSE_CORE_FIRST_JET_VALUES_ALL_ORDERS_K_AT_LEAST_ONE_NO_ADDITIONAL_DERIVATIVE_BOUND_OR_OPERATOR_ASSUMPTION_NOT_FINAL_COULOMB_INVERSE_NOT_PASS"
end SameOriginalRawActualPerturbedWeightedGradient


section OriginalScalarGradientIndexIsometry

def originalScalarGradientIndexEquiv (r : ℕ) :
    ((Fin 1 → Fin 4) × Fin r) ≃ Fin (4*r) :=
  (Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin 4)) (Equiv.refl (Fin r))).trans finProdFinEquiv

def originalScalarGradientCoefficientIsometry (r : ℕ) :
    CovariantSobolev.JetValue (n := 4) (r := r) 0 1 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (4*r)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (originalScalarGradientIndexEquiv r)

theorem originalScalarGradientCoefficientIsometry_full_value (r : ℕ)
    (x : CovariantSobolev.JetValue (n := 4) (r := r) 0 1) (i : Fin (4*r)) :
    originalScalarGradientCoefficientIsometry r x i = x ((originalScalarGradientIndexEquiv r).symm i) := rfl

theorem originalScalarGradientCoefficientIsometry_preserves_actual_CFC_norm (r : ℕ)
    (x : CovariantSobolev.JetValue (n := 4) (r := r) 0 1) :
    ‖originalScalarGradientCoefficientIsometry r x‖ = ‖x‖ :=
  (originalScalarGradientCoefficientIsometry r).norm_map x

universe w
theorem original_scalar_gradient_CLM_has_actual_final_Mid_values
    {P : Type u} [MeasurableSpace P] (μ : Measure P) (r : ℕ)
    {X : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 1) 2 μ) :
    ∃ N' : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin (4*r))) 2 μ,
      ∀ x, (fun q => N' x q) =ᵐ[μ] fun q => originalScalarGradientCoefficientIsometry r (N x q) := by
  let R := (originalScalarGradientCoefficientIsometry r).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨(R.compLpL 2 μ).comp N,?_⟩
  intro x
  exact R.coeFn_compLpL (N x)

#print axioms originalScalarGradientCoefficientIsometry_full_value
#print axioms originalScalarGradientCoefficientIsometry_preserves_actual_CFC_norm
#print axioms original_scalar_gradient_CLM_has_actual_final_Mid_values
run_cmd Lean.logInfo "AGY30:ORIGINAL_SCALAR_FIRST_CFC_JET_FLATTENS_TO_THE_EXACT_FINAL_FIN_FOUR_TIMES_ADJOINT_FINRANK_GRADIENT_CARRIER_BY_LITERAL_INDEX_REINDEXING_ISOMETRY_AND_HAS_AN_L2_CLM_WITH_SAME_AE_VALUES_NOT_CHANGED_GRADIENT_NORM_NOT_PASS"
end OriginalScalarGradientIndexIsometry


end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

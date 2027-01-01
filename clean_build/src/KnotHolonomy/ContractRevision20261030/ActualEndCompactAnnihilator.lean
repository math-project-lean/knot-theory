import KnotHolonomy.ContractRevision20261030.ActualEndCoreTargetPairing
import KnotHolonomy.ContractRevision20261030.ActualNativeCompactSupport
import KnotHolonomy.ContractRevision20261030.ActualReferenceFirstTensorSplit
import KnotHolonomy.ContractRevision20261030.ActualEndNativeCompactRows

/-!
SOURCE_ONLY. Original core-output annihilation is transported to the
same product-tail pairing for compact actual tests. Support preservation
is proved for the complete conjugated tensor, including the logarithmic
weight term. The separated native test is already in the original m-core.
No rough derivative, boundary graph admission or transpose input is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualEndCompactAnnihilator
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndTranslation NativeEndParameterGeometry
open NativeProductEndSmoothOneForm NativeTensorTraceLast
open NativeFredholm
open KnotHolonomy.ContractRevision20261021
open CoreGraphSequence ActualProductEndMeasure ActualEndBorelOneFormCoordinates
open ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualVariationPhysicalRows ActualEndAuxiliaryTargetL2 ActualEndCoreTargetPairing
open ActualReferenceCorePhysicalPairing ActualReferenceFirstTensorSplit
open ActualNativeCompactSupport ActualEndNativeCompactTests ActualEndNativeCompactRows
open ActualEndSmoothReconstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualReferenceFirstTensor_zero_off_closed
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsClosed C)
    (hzero : ∀ q ∉ C, a q = 0) (q : ASDGeometry.Complement S.completion) (hq : q ∉ C) :
    nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint (fun _ => 0) a ha S.weight q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  rw [actualReferenceFirstTensor_split]
  change nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val a ha q +
    nativeLogTensor S.bundle S.weight a q = 0
  rw [actualNativeCovariantTensor_zero_off_closed S a ha C hC hzero q hq,zero_add]
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,nativeLogTensor_apply,hzero q hq,ContinuousMultilinearMap.zero_apply,smul_zero]
  rfl

theorem actualReferencePhysicalPairing_zero_off_closed
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsClosed C)
    (hzero : ∀ q ∉ C, a q = 0) (y : actualAuxiliaryTarget S)
    (q : ASDGeometry.Complement S.completion) (hq : q ∉ C) :
    actualReferencePhysicalPairing S a ha y q = 0 := by
  have hT := actualReferenceFirstTensor_zero_off_closed S a ha C hC hzero q hq
  obtain ⟨htrace,hsd⟩ := actualNativeScalarSD_zero_at S _ q hT
  have hc0 := actualNativeCoefficient_zero_at S _ q htrace
  have hc2 := actualNativeCoefficient_zero_at S _ q hsd
  simp only [actualReferencePhysicalPairing,hc0,hc2,inner_zero_left,zero_add]

variable (hS : S.GeometryConditions) {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hS hphi in
theorem actualReference_annihilator_tail_integral_zero
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (y : actualAuxiliaryTarget S) (hy : actualReferenceCoreOutputAnnihilator S D0 y)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hzero : ∀ q ∉ C, a q = 0) (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (hsub : C ⊆ nativeProductEndPoint S.completion side '' nativeProductEndTail K side) :
    let f := fun p => inner ℝ (actualEndTensorPhysicalRows S
      (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint (fun _ => 0) a ha S.weight) z0 side p)
      (actualAuxiliaryTargetEndReadout S z0 side anchor y p)
    Integrable f (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
      (∫ p, f p ∂nativeProductEndTailMeasure K (nu : ℝ) side) = 0 := by
  dsimp only
  obtain ⟨hi,hzeroI⟩ := actualReference_annihilator_compact_test_integral_zero
    S hS hphi D0 hD0 y hy a ha C hC hzero
  have hP := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData hS.metric
    S.measure hS.volume z0 side
  have haeq := actualReferencePhysicalPairing_end_ae S hS a ha y z0 side anchor
  have hiTail : Integrable (fun p : NativeEndProduct K side =>
      actualReferencePhysicalPairing S a ha y (nativeProductEndPoint S.completion side p))
      (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    hP.integrable_comp_of_integrable (hi.mono_measure Measure.restrict_le_self)
  refine ⟨hiTail.congr haeq,?_⟩
  have hs : (∫ q, actualReferencePhysicalPairing S a ha y q
      ∂S.measure.restrict (nativeProductEndPoint S.completion side '' nativeProductEndTail K side)) =
      ∫ q, actualReferencePhysicalPairing S a ha y q ∂S.measure := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    exact actualReferencePhysicalPairing_zero_off_closed S a ha C hC.isClosed hzero y q
      (fun hqC => hq (hsub hqC))
  exact (actualReferencePhysicalPairing_end_integral S hS a ha y z0 side anchor).symm.trans
    (hs.trans hzeroI)

def actualSeparatedNativeReferenceOutput (z0 : Circle) (side : Bool)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ) (delta : Bool → ℝ) (p : NativeEndProduct K side) : RealForm :=
  deriv theta p.2.val • nativeCompactCoreCoordinateMap
    (ASDGeometry.endKnot (K := K) side) z0 v p.1 +
  (if side then (1 : ℝ) else -1) •
    (theta p.2.val • nativeCompactCoreHessianCoordinateMap
      (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 v p.1 -
      ((if side then (1 : ℝ) else -1) * delta side) •
        (theta p.2.val • nativeCompactCoreCoordinateMap
          (ASDGeometry.endKnot (K := K) side) z0 v p.1))

include hS hphi in
theorem actualNativeCompactEnd_annihilator_product_integral
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (y : actualAuxiliaryTarget S) (hy : actualReferenceCoreOutputAnnihilator S D0 y)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta)
    (hc : HasCompactSupport theta) (hs : tsupport theta ⊆ Ioi (1 : ℝ)) :
    let f := fun p => inner ℝ (actualSeparatedNativeReferenceOutput S hS z0 side v theta delta p)
      (actualAuxiliaryTargetEndReadout S z0 side anchor y p)
    Integrable f (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
      (∫ p, f p ∂nativeProductEndTailMeasure K (nu : ℝ) side) = 0 := by
  dsimp only
  let sig : ℝ := if side then 1 else -1
  let w := actualNativeCompactProductCoordinates S sig z0 side v theta
  let b := actualNativeCompactEndOriginalCore S hS sig z0 side anchor v theta htheta hc hs
  have hws := actualNativeCompactProductCoordinates_support S sig z0 side v theta hc hs
  have hC : IsCompact (nativeProductEndPoint S.completion side '' tsupport w) :=
    hws.1.image (nativeProductEndPoint_contMDiff S.completion side).continuous
  obtain ⟨hi,hz⟩ := actualReference_annihilator_tail_integral_zero S hS hphi D0 hD0 y hy
    b.val.val b.val.property.1 (nativeProductEndPoint S.completion side '' tsupport w) hC
    (actualCompactSmoothEndTensor_zero_off_support S hS z0 side anchor w)
    z0 side anchor (image_mono hws.2)
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      p ∈ nativeProductEndTail K side := by
    rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side z0]
    exact ae_restrict_mem (nativeProductEndTail_measurable K side)
  have he : (fun p => inner ℝ (actualEndTensorPhysicalRows S
      (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint (fun _ => 0) b.val.val b.val.property.1 S.weight) z0 side p)
      (actualAuxiliaryTargetEndReadout S z0 side anchor y p)) =ᵐ[
        nativeProductEndTailMeasure K (nu : ℝ) side]
      (fun p => inner ℝ (actualSeparatedNativeReferenceOutput S hS z0 side v theta delta p)
        (actualAuxiliaryTargetEndReadout S z0 side anchor y p)) := by
    filter_upwards [ht] with p hp
    exact congrArg (fun r => inner ℝ r (actualAuxiliaryTargetEndReadout S z0 side anchor y p))
      (actualNativeCompactEndOriginalCore_reference_rows S hS hphi z0 side anchor v
        theta htheta hc hs p hp)
  exact ⟨hi.congr he,(integral_congr_ae he).symm.trans hz⟩

#print axioms actualReferenceFirstTensor_zero_off_closed
#print axioms actualReferencePhysicalPairing_zero_off_closed
#print axioms actualReference_annihilator_tail_integral_zero
#print axioms actualNativeCompactEnd_annihilator_product_integral
end KnotHolonomy.ContractRevision20261030.ActualEndCompactAnnihilator
end

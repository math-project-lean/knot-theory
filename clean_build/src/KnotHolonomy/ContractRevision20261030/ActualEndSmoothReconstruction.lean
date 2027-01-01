import KnotHolonomy.ContractRevision20261030.ActualEndFiberInverseSmooth
import KnotHolonomy.ContractRevision20261021.ActualEndFixedTangentCoordinates
import KnotHolonomy.ContractRevision20261029.ActualCompactEndChartTests

/-! SOURCE_ONLY.  A compact smooth native coordinate test is reconstructed
in the SAME physical one-form bundle and extended by zero away from its
actual product tail.  Smoothness and compact support are proved outputs.
No arbitrary L2 representative is asserted smooth. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualEndSmoothReconstruction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeProductEndInverse
open NativeProductEndAdjointFrame NativeProductEndTangentBasis NativeEndParameterGeometry
open NativeEndTranslation NativeEndHilbertAlongMap PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021
open ActualProductEndOneFormReadout ActualProductEndCoordinateChart ActualProductEndMeasure
open ActualEndFixedTangentCoordinates
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualEndSuspensionTensor ActualEndSmoothTestReadout
open ActualCompactEndChartTests
open KnotHolonomy.ContractRevision20261030.ActualEndFiberInverseSmooth

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualEndReconstructed_contraction_readout
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (v : Fin 1 → TangentSpace (𝓡 4) (nativeProductEndPoint S.completion side p)) :
    nativeEndHilbertCoefficient S.bundle side (nativeProductEndPoint S.completion side p)
      (actualEndReconstructedTensor S z0 side anchor w
        (nativeProductEndPoint S.completion side p) v) =
      ∑ i : Fin 4, S.metricData.metric.tensor (nativeProductEndPoint S.completion side p)
        (actualEndFrameField S.completion nu z0 side anchor i
          (nativeProductEndPoint S.completion side p)) (v 0) • w p i := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hp : ASDGeometry.openEndMap (d := d) side (p.1.val,p.2) ∉
      range (Completion.surfaceMap d) :=
    (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let bt := actualProductEndTangentBasis S.completion nu z0 side (p.1.val,p.2) hp
    S.metricData hS.metric ht
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  let L := actualOneFormReconstruct S.completion nu z0 side (p.1.val,p.2) hp
    S.bundle S.metricData hS.metric ht (w p)
  have hcoef (A : Fiber S.bundle q) :
      nativeEndHilbertCoefficient S.bundle side q A = H A :=
    nativeEndHilbertCoefficient_product S.bundle side (p.1.val,p.2) hp A
  have hrepr (i : Fin 4) : bt.repr (v 0) i =
      S.metricData.metric.tensor q (bt i) (v 0) := by
    have hv := congrArg (fun x => S.metricData.metric.tensor q (bt i) x) (bt.sum_repr (v 0))
    have hpair (j : Fin 4) : S.metricData.metric.tensor q (bt i) (bt j) =
        if i = j then 1 else 0 := by
      simp only [bt,actualProductEndTangentBasis_apply]
      exact actualProductEndFrame_metric S.completion nu z0 side (p.1.val,p.2) hp
        S.metricData hS.metric ht i j
    simpa only [map_sum,map_smul,smul_eq_mul,hpair,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true] using hv
  rw [actualEndReconstructedTensor_atPoint S hS z0 side anchor w p ht,
    ContinuousMultilinearMap.ofSubsingleton_apply_apply]
  change nativeEndHilbertCoefficient S.bundle side q (L (v 0)) = _
  rw [hcoef]
  calc
    H (L (v 0)) = H (L (∑ i : Fin 4, bt.repr (v 0) i • bt i)) :=
      congrArg (fun x => H (L x)) (bt.sum_repr (v 0)).symm
    _ = ∑ i : Fin 4, S.metricData.metric.tensor q (bt i) (v 0) • w p i := by
      simp only [map_sum,map_smul,hrepr,bt,actualProductEndTangentBasis_apply,L,
        actualOneFormReconstruct_atFrame,H,LinearIsometryEquiv.apply_symm_apply]
    _ = _ := by
      simp only [actualEndFrameField_atPoint,bt,actualProductEndTangentBasis_apply,q]

include hS in
/-- Only the contraction direction required for actual smooth-test admission. -/
theorem actualEndReconstructed_contraction_contMDiffAt
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm)
    (hw : ContMDiff Completion.ambientEndModel 𝓘(ℝ,RealForm) ∞ w)
    (X : Fin 1 → VectorField (n := 4) (M := ASDGeometry.Complement S.completion))
    (hX : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ∀ j, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,X j q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))))
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ actualPhysicalTailSet S side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
      (fun y => (⟨y,actualEndReconstructedTensor S z0 side anchor w y (fun j => X j y)⟩ :
        TotalSpace AdjointModel (Fiber S.bundle))) q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hend := actualPhysicalTailSet_subset_end S side hq
  apply actualEndHilbertReadout_smooth_section S.bundle S.adjoint
    ASDDomains.coefficientBasis side _ q hend
  have hparam := nativeProductEndParameter_contMDiffAt S.completion side anchor q hend
  have hwq := (hw (nativeProductEndParameter S.completion side anchor q)).comp q hparam
  have hsum : ContMDiffAt (𝓡 4) 𝓘(ℝ,HilbertSU2) ∞
      (fun y => ∑ i : Fin 4, S.metricData.metric.tensor y
        (actualEndFrameField S.completion nu z0 side anchor i y) (X 0 y) •
          w (nativeProductEndParameter S.completion side anchor y) i) q := by
    apply contMDiffAt_finsetSum
    intro i _
    apply (nativeMetricPair_contMDiffAt S.metricData.metric
      (actualEndFrameField S.completion nu z0 side anchor i) (X 0) q
      (actualEndFrameField_contMDiffAt S.completion nu z0
        (Nat.cast_ne_zero.mpr hS.metric.1.ne') side anchor i q hend) (hX 0 q)).smul
    exact (PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) i).contMDiffAt.comp q hwq
  apply hsum.congr_of_eventuallyEq
  filter_upwards [(actualPhysicalTailSet_isOpen S side).mem_nhds hq] with y hy
  rcases hy with ⟨p,hp,rfl⟩
  rw [nativeProductEndParameter_point]
  exact actualEndReconstructed_contraction_readout S hS z0 side anchor w p hp _

def actualCompactSmoothEndTensor
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) : CovariantTensor S.bundle 1 :=
  actualEndTailZeroExtension S side (actualEndReconstructedTensor S z0 side anchor w)

include hS in
theorem actualCompactSmoothEndTensor_zero_off_support
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm)
    (q : ASDGeometry.Complement S.completion)
    (hq : q ∉ nativeProductEndPoint S.completion side '' tsupport w) :
    actualCompactSmoothEndTensor S z0 side anchor w q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  by_cases ht : q ∈ actualPhysicalTailSet S side
  · rcases ht with ⟨p,hp,rfl⟩
    have hw : w p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq ⟨p,h,rfl⟩)
    rw [actualCompactSmoothEndTensor,actualEndTailZeroExtension_atPoint S side _ p hp,
      actualEndReconstructedTensor_atPoint S hS z0 side anchor w p hp,hw]
    have hL : actualOneFormReconstruct S.completion nu z0 side (p.1.val,p.2)
        ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
        S.bundle S.metricData hS.metric hp 0 = 0 :=
      (actualOneFormCoordinatesLinearEquiv S.completion nu z0 side (p.1.val,p.2)
        ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
        S.bundle S.metricData hS.metric hp).symm.map_zero
    rw [hL]
    ext v
    simp only [ContinuousMultilinearMap.ofSubsingleton_apply_apply,
      ContinuousLinearMap.zero_apply,ContinuousMultilinearMap.zero_apply]
  · exact if_neg ht

include hS in
/-- A genuinely smooth compact native test gives a genuinely smooth
original physical tensor, without a regularity premise on any L2 unknown. -/
theorem actualCompactSmoothEndTensor_smooth
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm)
    (hw : ContMDiff Completion.ambientEndModel 𝓘(ℝ,RealForm) ∞ w)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ nativeProductEndTail K side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    SmoothTensor AdjointModel (actualCompactSmoothEndTensor S z0 side anchor w) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let C := nativeProductEndPoint S.completion side '' tsupport w
  have hC : IsCompact C := hc.image (nativeProductEndPoint_contMDiff S.completion side).continuous
  have hCtail : C ⊆ actualPhysicalTailSet S side := image_mono hs
  apply nativeSmoothTensor_of_smoothGlobalContractions AdjointModel
  intro X hX q
  by_cases hq : q ∈ C
  · have htail := hCtail hq
    apply (actualEndReconstructed_contraction_contMDiffAt S hS z0 side anchor w hw X hX q
      htail).congr_of_eventuallyEq
    filter_upwards [(actualPhysicalTailSet_isOpen S side).mem_nhds htail] with y hy
    simp only [actualCompactSmoothEndTensor,actualEndTailZeroExtension,if_pos hy]
  · have hz : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
        (fun y => (⟨y,(0 : Fiber S.bundle y)⟩ : TotalSpace AdjointModel (Fiber S.bundle))) q :=
      (contMDiff_zeroSection ℝ (Fiber S.bundle)) q
    apply hz.congr_of_eventuallyEq
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hq] with y hy
    rw [actualCompactSmoothEndTensor_zero_off_support S hS z0 side anchor w y hy]
    rfl

#print axioms actualEndReconstructed_contraction_readout
#print axioms actualEndReconstructed_contraction_contMDiffAt
#print axioms actualCompactSmoothEndTensor_zero_off_support
#print axioms actualCompactSmoothEndTensor_smooth
end KnotHolonomy.ContractRevision20261030.ActualEndSmoothReconstruction
end

import KnotHolonomy.ContractRevision20261030.ActualEndAuxiliaryTargetL2
import KnotHolonomy.ContractRevision20261030.ActualReferenceCorePhysicalPairing

/-!
SOURCE_ONLY. Exact pairing of the same reference core output with the
same arbitrary genuine lower target, in the actual product-tail measure.
The signed end output and the ordered scalar/two-tensor normalization
are unchanged. No weak equation or adjoint-domain assertion is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualEndCoreTargetPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndTranslation NativeEndParameterGeometry
open NativeProductEndSmoothOneForm NativeTensorTraceLast NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021
open CoreGraphSequence ActualProductEndMeasure ActualEndBorelOneFormCoordinates
open ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029.ActualSelfDualTarget
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualVariationPhysicalRows
open ActualEndGenuineTargetPairing ActualEndAuxiliaryTargetL2
open ActualReferenceCorePhysicalPairing

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualSelfDualPart_pointwise_fixed (F : ASDClosedGraph.TwoForm S.bundle)
    (q : ASDGeometry.Complement S.completion) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric q
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q) =
      ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  change ASDGeometry.hodgeAt S.completion S.metricData.metric q
      ((1/2 : ℝ) • (F q + ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q))) =
    (1/2 : ℝ) • (F q + ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q))
  rw [nativeHodgeAt_smul,nativeHodgeAt_add,actualHodgeAt_twice,add_comm]

theorem actualEndTensorPhysicalRows_pairing_ae (hS : S.GeometryConditions)
    (T : CovariantTensor S.bundle 2) (y : actualAuxiliaryTarget S)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side) :
    ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (nativeTensorTraceLast S.metricData.metric T) (nativeProductEndPoint S.completion side p))
        (y.val.ofLp.1 (nativeProductEndPoint S.completion side p)) +
      inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (nativeTensorSelfDualOutput S.bundle S.metricData.metric T)
          (nativeProductEndPoint S.completion side p))
        (y.val.ofLp.2 (nativeProductEndPoint S.completion side p)) =
      inner ℝ (actualEndTensorPhysicalRows S T z0 side p)
        (actualAuxiliaryTargetEndReadout S z0 side anchor y p) := by
  obtain ⟨b,F,hF,h0,h2⟩ := actualAuxiliaryTarget_physical_representatives S hS y
  have hread := actualAuxiliaryTargetEndReadout_physical_ae S hS z0 side anchor y b F hF h0 h2
  have hP := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData hS.metric
    S.measure hS.volume z0 side
  have ha0 := hP.quasiMeasurePreserving.ae (ae_restrict_of_ae h0)
  have ha2 := hP.quasiMeasurePreserving.ae (ae_restrict_of_ae h2)
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      p ∈ nativeProductEndTail K side := by
    rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side z0]
    exact ae_restrict_mem (nativeProductEndTail_measurable K side)
  filter_upwards [hread,ha0,ha2,ht] with p hpr hp0 hp2 hpt
  rw [hpr,actualEndTensorPhysicalRows_eq_genuineTarget,
    actualEndGenuineTargetCoordinates_inner S hS
      (nativeTensorTraceLast S.metricData.metric T) b
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (nativeTensorExteriorOutput S.bundle T)) F z0 side p hpt
      (actualSelfDualPart_pointwise_fixed S _ _) (hF _),hp0,hp2]
  rfl

theorem actualReferencePhysicalPairing_end_ae (hS : S.GeometryConditions)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (y : actualAuxiliaryTarget S) (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) :
    (fun p : NativeEndProduct K side =>
      actualReferencePhysicalPairing S a ha y (nativeProductEndPoint S.completion side p)) =ᵐ[
        nativeProductEndTailMeasure K (nu : ℝ) side]
      (fun p => inner ℝ (actualEndTensorPhysicalRows S
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint (fun _ => 0) a ha S.weight) z0 side p)
        (actualAuxiliaryTargetEndReadout S z0 side anchor y p)) :=
  actualEndTensorPhysicalRows_pairing_ae S hS _ y z0 side anchor

theorem actualReferencePhysicalPairing_end_integral (hS : S.GeometryConditions)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      CovariantSobolev.SmoothTensor AdjointModel a)
    (y : actualAuxiliaryTarget S) (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) :
    (∫ q, actualReferencePhysicalPairing S a ha y q
      ∂S.measure.restrict (nativeProductEndPoint S.completion side '' nativeProductEndTail K side)) =
    ∫ p, inner ℝ (actualEndTensorPhysicalRows S
      (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint (fun _ => 0) a ha S.weight) z0 side p)
      (actualAuxiliaryTargetEndReadout S z0 side anchor y p)
      ∂nativeProductEndTailMeasure K (nu : ℝ) side := by
  have hP := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData hS.metric
    S.measure hS.volume z0 side
  have hE := (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding
  rw [← hP.map_eq,hE.integral_map]
  exact integral_congr_ae (actualReferencePhysicalPairing_end_ae S hS a ha y z0 side anchor)

#print axioms actualSelfDualPart_pointwise_fixed
#print axioms actualEndTensorPhysicalRows_pairing_ae
#print axioms actualReferencePhysicalPairing_end_ae
#print axioms actualReferencePhysicalPairing_end_integral
end KnotHolonomy.ContractRevision20261030.ActualEndCoreTargetPairing
end

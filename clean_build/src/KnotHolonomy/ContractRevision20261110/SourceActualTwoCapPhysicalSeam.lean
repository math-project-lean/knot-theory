import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapAdjointParallelGauge
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCollarGaugeReadback
import KnotHolonomy.ContractRevision20261110.SourceActualCapAssociatedAdjoint

/-!
The actual outgoing cap-cover adjoint coordinates map into the SAME
physical original adjoint fiber.  The map is the already constructed
full SU(2) boundary/collar gauge followed by the inverse of the retained
original end frame.  Its positive-deck descent is proved with the literal
original isotropy, not inferred from equality of characters or norms.

This is the physical fiber seam on the actual collar cover.  Descent to
the associated bundle, its global two-cap assembly, and the incoming
cap are separate consumers.  No new SOURCE premise or connection is
postulated here, and no assertion of the whole SOURCE conclusion occurs.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapPhysicalSeam
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors FloerObjects
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ContractRevision20261020 NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapOriginalFiberAction SourceActualCapAssociatedAdjoint
open SourceActualTwoCapAdjointParallelGauge SourceActualTwoCapEndFrame
open SourceActualTwoCapCollarGaugeReadback

/-- The fixed trace-Hilbert identification is the existing actual
matrix identification, including its norm synonym. -/
theorem actualNativeHilbert_toActual (A : AdjointModel) :
    SU2HilbertTrace.toActual (nativeHilbertIsometry A) = nativeToActual A := by
  change SU2HilbertTrace.toActual (SU2HilbertTrace.toActual.symm (nativeToActual A)) = _
  exact SU2HilbertTrace.toActual.apply_symm_apply _

theorem actualModelGaugeOperator_toActual (g : SU2) (A : AdjointModel) :
    nativeToActual (actualModelGaugeOperator g A) =
      adjointLinear g (nativeToActual A) := by
  have he : nativeHilbertIsometry (actualModelGaugeOperator g A) =
      SU2HilbertTrace.gaugeIsometry g (nativeHilbertIsometry A) := by
    exact nativeHilbertIsometry.apply_symm_apply _
  calc
    _ = SU2HilbertTrace.toActual (nativeHilbertIsometry (actualModelGaugeOperator g A)) :=
      (actualNativeHilbert_toActual _).symm
    _ = SU2HilbertTrace.toActual
        (SU2HilbertTrace.gaugeIsometry g (nativeHilbertIsometry A)) :=
      congrArg SU2HilbertTrace.toActual he
    _ = adjointLinear g (SU2HilbertTrace.toActual (nativeHilbertIsometry A)) := by
      rw [SU2HilbertTrace.gaugeIsometry_apply,SU2HilbertTrace.gaugeLinear_apply,
        SU2HilbertTrace.toActual.apply_symm_apply]
    _ = _ := congrArg (adjointLinear g) (actualNativeHilbert_toActual A)
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapPhysicalSeam

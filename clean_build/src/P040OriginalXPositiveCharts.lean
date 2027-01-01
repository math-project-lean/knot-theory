import P040OriginalXSelectedMark
import P040FourPositiveInverse

universe uRaw36
/-! The literal original X positive four-charts simultaneously realize
its actual GP02 physical tangent orientation and the unchanged CT04 native
point marks. The three-piece proof uses the quotient's own selected lift,
including the original outgoing reflection and retained ambient chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold CategoryTheory Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261027 NativeActualAmbientRelativeFourClass
open Geometry.GP01 Geometry.GP02 P040FourOrientation
open CT04ActualOriginalAmbientSmoothMarks CT04ActualGP02MarkPatchGlue CT04ActualOriginalXGP02Positive
attribute [local instance] GP031045V2.quotientTopology
local notation "I4" => 𝓘(ℝ,E4)
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n raw).hausdorff

abbrev originalXPositiveChart (p : XX) : OpenPartialHomeomorph XX E4 :=
  fourPointChart (originalXPhysicalTopForm x d n raw) p

theorem originalXPositiveChart_source (p : XX) : p ∈ (originalXPositiveChart x d n raw p).source :=
  fourPointChart_source (originalXPhysicalTopForm x d n raw) p

abbrev originalXPositiveChartInverse (p : XX) : E4 ≃L[ℝ] E4 :=
  (fourPointCorrection (originalXPhysicalTopForm x d n raw) p).symm

theorem originalXPositiveChart_inverse_derivative (p : XX) :
    HasMFDerivAt I4 I4 (originalXPositiveChart x d n raw p).symm
      (originalXPositiveChart x d n raw p p) (originalXPositiveChartInverse x d n raw p).toContinuousLinearMap :=
  fourPointChart_inverse_derivative (originalXPhysicalTopForm x d n raw) p

theorem originalXPositiveChart_inverse_positive (p : XX) :
    positiveQuotientFrame x d raw.completion p
      (fun i => originalXPositiveChartInverse x d n raw p (EuclideanSpace.basisFun (Fin 4) ℝ i)) :=
  (originalXPhysicalTopForm_positive x d n raw p _).mp
    (fourPointChart_inverse_positive (originalXPhysicalTopForm x d n raw) p)

/-- Exact original CT04 local generator readback, for every original point.
Neither a new local generator nor an orientation assumption is introduced. -/
theorem originalXPositiveChart_nativeMark (p : XX) :
    (actualNativeChartAtPointEquiv (originalXPositiveChart x d n raw p) p
      (originalXPositiveChart_source x d n raw p)).symm actualOriginalCubeFourLocalClass =
      actualOriginalGP02PhysicalNativeMark x d raw.completion p := by
  change actualSmoothNativeFourMark fourReferenceReflection (originalXPhysicalTopForm x d n raw) p = _
  letI := raw.completion.ambientCharts
  have spec := collarRepresentative_spec (actualTwoCapOverlap x d raw.completion) p
  rcases h : collarRepresentative (actualTwoCapOverlap x d raw.completion) p with (q | q) | q
  · have hp : outgoingInclusion x d raw.completion q = p := by
      simpa only [h] using! spec
    have hc : chartAt E4 p = (chartAt E4 q).lift_openEmbedding (outgoingInclusion_open x d raw.completion) := by
      change actualPieceChart x d raw.completion
        (collarRepresentative (actualTwoCapOverlap x d raw.completion) p) = _
      rw [h]
      rfl
    subst p
    exact selected_outgoing_nativeMark x d n raw q hc
  · have hp : incomingInclusion x d raw.completion q = p := by
      simpa only [h] using! spec
    have hc : chartAt E4 p = (chartAt E4 q).lift_openEmbedding (incomingInclusion_open x d raw.completion) := by
      change actualPieceChart x d raw.completion
        (collarRepresentative (actualTwoCapOverlap x d raw.completion) p) = _
      rw [h]
      rfl
    subst p
    exact selected_incoming_nativeMark x d n raw q hc
  · have hp : rightInclusion (actualTwoCapOverlap x d raw.completion) q = p := by
      simpa only [h] using! spec
    have hc : chartAt E4 p = (chartAt E4 q).lift_openEmbedding
        (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d raw.completion)) := by
      change actualPieceChart x d raw.completion
        (collarRepresentative (actualTwoCapOverlap x d raw.completion) p) = _
      rw [h]
      rfl
    subst p
    exact selected_retained_nativeMark x d n raw q hc

#print axioms originalXPositiveChart_inverse_derivative
#print axioms originalXPositiveChart_inverse_positive
#print axioms originalXPositiveChart_nativeMark
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry

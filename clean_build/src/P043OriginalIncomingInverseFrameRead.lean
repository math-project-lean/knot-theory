import P026MixedIncomingOperators
import P026OriginalEndFrame
import P043RotationOrdinary

/-! The inverse of the literal incoming normal-chart isometry reads the
actual original physical tensor through the unchanged original end frame.
The statement is valid at every positive end time; the P012 parameter only
chooses the fixed boundary gauge and is not the physical point's clock. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseFrameRead
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualIncomingRadialProjection001
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG26CanonicalFibre P026Ordinary
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (p : Completion.Surface d.disk)
  (z : ActualOriginalOffAxis S.bundle (S.atlas.charts p))
  (hz : (coverPoint n (S.atlas.charts p).chart z).val∈actualEndOpen S.completion false)
  (r0 : Geometry.P012IncomingFrame.IncomingPuncturedCollarParameters x d)
local notation "q0" => incomingAttachmentComplementPoint x d r0
local notation "P" => coverPoint n (S.atlas.charts p).chart z

theorem normal_inverse_physical (T : Fiber S.bundle P) :
    (P026MixedIncomingOperators.regularIsometry x d S hS hAb anchor hR p z hz q0).symm
      ((S.atlas.charts p).fiberIsometry z T)=
    initialFrame S hS hAb anchor
      (Geometry.P012IncomingFrame.inverseOperator x d S hS anchor hR hAb r0
        (actualGlobalToEndFrame S.bundle false P ((actualOriginalFrame S.bundle P).symm T))) := by
  rw [←P026MixedIncomingOperators.regularInverseOperator_apply x d S hS hAb anchor hR p z hz q0]
  change initialFrame S hS hAb anchor
      (Geometry.P012IncomingFrame.inverseOperator x d S hS anchor hR hAb r0
        (actualOriginalToEndModelField S.bundle (S.atlas.charts p) false z.val
          ((S.atlas.charts p).fiberIsometry z T)))=_
  rw [actualOriginalToEndModelField_physical S.bundle (S.atlas.charts p) false z hz T,
    actualGlobalToEndFrame_read S.bundle false P hz,LinearIsometryEquiv.apply_symm_apply]

theorem normal_inverse_tensor {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
    (s : OriginalCore S r R) (v : Fin r→Model 4) :
    (P026MixedIncomingOperators.regularIsometry x d S hS hAb anchor hR p z hz q0).symm
      (s.val (.inl p) z.val v)=
    initialFrame S hS hAb anchor
      (Geometry.P012IncomingFrame.inverseOperator x d S hS anchor hR hAb r0
        (actualGlobalToEndFrame S.bundle false P
          ((actualOriginalFrame S.bundle P).symm
            (physicalTensor S R s P (fun a=>coverTangent n (S.atlas.charts p).chart z (v a)))))) := by
  have hread := physicalTensor_nativeRead S R s (.inl p) z v
  have hr : (S.atlas.charts p).fiberIsometry z
      (physicalTensor S R s P (fun a=>coverTangent n (S.atlas.charts p).chart z (v a)))=
      s.val (.inl p) z.val v := by
    cases z with
    | mk zv hzv =>
      simpa only [nativeRead,originalNativeFrame,originalNativeTangent_singular,originalNativePoint,
        originalNativeProjection,coverPoint,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe] using hread
  rw [←hr]
  exact normal_inverse_physical x d S hS hAb anchor hR p z hz r0 _

#print axioms normal_inverse_physical
#print axioms normal_inverse_tensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingInverseFrameRead

import P012IncomingFrame

/-! Literal two-sided inverse identities for the original incoming frame
operators. These are read from the actual fibre isometries, without a
choice of a replacement coefficient space. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseOperator
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapEndFrame
open Geometry.P012IncomingFrame
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : EndpointIndexContracts.AbelianBoundary S)

theorem inverse_frame (r : IncomingPuncturedCollarParameters x d) (a : AdjointModel) :
    inverseOperator x d S hS anchor hR hAb r (frameOperator x d S hS anchor hR hAb r a)=a := by
  have H := inverse_readback x d S hS anchor hR hAb r (frame x d S hS anchor hR hAb r a)
  rw [LinearIsometryEquiv.symm_apply_apply,frame_readback] at H
  exact H.symm

theorem frame_inverse (r : IncomingPuncturedCollarParameters x d) (a : AdjointModel) :
    frameOperator x d S hS anchor hR hAb r (inverseOperator x d S hS anchor hR hAb r a)=a := by
  let F := actualEndAdjointFrame S.bundle false (incomingWholePuncturedRetainedPosting x d n S.completion r)
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion r)
  have H := inverse_readback x d S hS anchor hR hAb r (F.symm a)
  rw [LinearIsometryEquiv.apply_symm_apply] at H
  rw [←H,←frame_readback,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

#print axioms inverse_frame
#print axioms frame_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingInverseOperator

import P043GlobalIncomingInverseOperator
import P026OriginalEndFrame
import P043InitialFibreInstances
import P037PairedCoefficientPhysical

/-! The preserved incoming P012 gauge is independent of its retained
reference clock. Its actual inverse and its physical fibre reading have
the same independence, proved from the original two-sided identities. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingClockFrame
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapEndFrame
open Geometry.P012IncomingFrame Geometry.GG26CanonicalFibre P026Ordinary
open Geometry.GG02 Geometry.GG02.Incoming809 Incoming809 Geometry.GG02.NormalizedFamily809
open P026FullOriginalRead P037PairedNative
open SourceActualIncomingRadialProjection001 SourceActualIncomingUnknotCollar001
open P043GlobalIncomingInverseOperator
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (y : KnotHolonomy.Family.KnotComplement.Complement KnotHolonomy.Unknotting.KnotType.unknotRepresentative)
  (t0 t1 : capAttachmentTimeOpen x d)

theorem inverseOperator_clock :
    inverseOperator x d S hS anchor hR hAb (y,t0)=
      inverseOperator x d S hS anchor hR hAb (y,t1) := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    inverseOperator x d S hS anchor hR hAb (y,t0) v=
        inverseOperator x d S hS anchor hR hAb (y,t0)
          (frameOperator x d S hS anchor hR hAb (y,t1)
            (inverseOperator x d S hS anchor hR hAb (y,t1) v)) :=
      congrArg (inverseOperator x d S hS anchor hR hAb (y,t0))
        (frame_inverse x d S hS anchor hR hAb (y,t1) v).symm
    _=inverseOperator x d S hS anchor hR hAb (y,t1) v := by
      rw [frameOperator_clock x d S hS anchor hR hAb y t1 t0,inverse_frame]

theorem physical_frame_cancel (v : AdjointModel) :
    let p := incomingWholePuncturedRetainedPosting x d n S.completion (y,t1)
    initialFrame S hS hAb anchor
      (inverseOperator x d S hS anchor hR hAb (y,t0)
        (actualGlobalToEndFrame S.bundle false p
          ((actualOriginalFrame S.bundle p).symm (frame x d S hS anchor hR hAb (y,t1) v))))=
      initialFrame S hS hAb anchor v := by
  dsimp only
  rw [actualGlobalToEndFrame_read S.bundle false
    (incomingWholePuncturedRetainedPosting x d n S.completion (y,t1))
    (incomingWholePuncturedRetainedPosting_mem x d n S.completion (y,t1)),
    LinearIsometryEquiv.apply_symm_apply,frame_readback,
    inverseOperator_clock x d S hS hAb anchor hR y t0 t1,inverse_frame]

variable (hn : 0<n)
local instance : TopologicalSpace (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem normalized_fibre_cancel (b : incomingCapBall) (z : KnotHolonomy.Dots.SharedGeometry.E4)
    (r : IncomingPuncturedCollarParameters x d) (tau : capAttachmentTimeOpen x d)
    (p : Complement S.completion)
    (hcap : (incomingAttachmentComplementPoint x d r).val=incoming863InverseChart b z)
    (hp : OriginalLift x d n S ((incoming949Chart x d n S hn b).projection z) p)
    (v : AdjointModel) :
    initialFrame S hS hAb anchor
      (inverseOperator x d S hS anchor hR hAb (r.1,tau)
        (actualGlobalToEndFrame S.bundle false p
          ((actualOriginalFrame S.bundle p).symm
            (actualPhysicalFibreRead x d n S hn anchor hS hAb hR (.inr (.inl b)) z p v))))=
      initialFrame S hS hAb anchor v := by
  have hf := P026IncomingCommonFrame.frame_read x d n S hS hAb anchor hR hn b z
    (incomingAttachmentComplementPoint x d r) hcap
  have hp0 := originalPoint_eq x d n S hS hAb anchor hp
  change initialFrame S hS hAb anchor
    (inverseOperator x d S hS anchor hR hAb (r.1,tau)
      (actualGlobalToEndFrame S.bundle false p
        ((actualOriginalFrame S.bundle p).symm
          (actualOriginalFrame S.bundle p
            ((P026IncomingCommonFrame.frame x d n S hS hAb anchor hR hn b z).symm v)))))=_
  rw [LinearIsometryEquiv.symm_apply_apply,hf,LinearIsometryEquiv.symm_symm,hp0,
    P026IncomingGlobal.isometry_apply,LinearIsometryEquiv.apply_symm_apply]
  change initialFrame S hS hAb anchor
    (inverseOperator x d S hS anchor hR hAb (r.1,tau)
      (frameOperator x d S hS anchor hR hAb r v))=_
  rw [inverseOperator_clock x d S hS hAb anchor hR r.1 tau r.2,inverse_frame]

#print axioms inverseOperator_clock
#print axioms physical_frame_cancel
#print axioms normalized_fibre_cancel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingClockFrame

import P015OutgoingFullProduct
import P037OriginalProductMetric

/-! The exact original outgoing pulled end cover at arbitrary positive
raw time. Its boundary coordinate is the original finite cover, and its
physical point is read through the original physical end homeomorphism. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingEndPosting
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeProductEndSmoothOneForm
open Geometry.GG20 Geometry.GG22 Geometry.GG24 Geometry.GG41Original
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

def physicalPoint (p : ActualBoundaryCover x d n×Completion.PositiveTime) :
    physicalEndOpen S.completion true :=
  (actualPhysicalEndProduct S.completion true).symm
    (actualBoundaryCoverProjection x d n p.1,p.2)

theorem physicalPoint_projection (p : ActualBoundaryCover x d n×Completion.PositiveTime) :
    actualPhysicalEndProjection S.completion true (physicalPoint x d n S p)=
      actualBoundaryCoverProjection x d n p.1 := by
  change ((actualPhysicalEndProduct S.completion true)
    ((actualPhysicalEndProduct S.completion true).symm
      (actualBoundaryCoverProjection x d n p.1,p.2))).1=_
  exact congrArg Prod.fst ((actualPhysicalEndProduct S.completion true).apply_symm_apply _)

theorem physicalPoint_read (p : ActualBoundaryCover x d n×Completion.PositiveTime) :
    (physicalPoint x d n S p).val.val=
      openEndMap (d:=d.disk) true ((actualBoundaryCoverProjection x d n p.1).val,p.2) := rfl

def posting (p : ActualBoundaryCover x d n×Completion.PositiveTime) : ActualPulledEndCover x d S :=
  ⟨(p.1,physicalPoint x d n S p),(physicalPoint_projection x d n S p).symm⟩

theorem posting_continuous : Continuous (posting x d n S) := by
  have h := (actualPhysicalEndProduct S.completion true).symm.continuous.comp
    (((actualBoundaryCoverProjection x d n).continuous.comp continuous_fst).prodMk continuous_snd)
  exact (continuous_fst.prodMk h).subtype_mk _

theorem native_boundary_read (y : OutgoingRegularBoundary x d n) :
    (actualBoundaryCoverProjection x d n ((outgoingRegularBoundaryEquiv x d n).symm y)).val=
      y.val.val.2 := by
  have h := (outgoingRegularBoundaryEquiv x d n).apply_symm_apply y
  exact congrArg (fun z : OutgoingRegularBoundary x d n=>z.val.val.2) h

def nativePosting (p : outgoingRegularBoundaryOpen x d n×Completion.PositiveTime) :
    ActualPulledEndCover x d S :=
  posting x d n S ((outgoingRegularBoundaryEquiv x d n).symm p.1,p.2)

theorem nativePosting_continuous : Continuous (nativePosting x d n S) :=
  (posting_continuous x d n S).comp
    (((outgoingRegularBoundaryEquiv_symm_continuous x d n).comp continuous_fst).prodMk continuous_snd)

theorem nativePosting_read (p : outgoingRegularBoundaryOpen x d n×Completion.PositiveTime) :
    (nativePosting x d n S p).val.2.val.val=
      openEndMap (d:=d.disk) true (p.1.val.val.2,p.2) := by
  change (physicalPoint x d n S _).val.val=_
  rw [physicalPoint_read,native_boundary_read]

#print axioms physicalPoint_projection
#print axioms nativePosting_continuous
#print axioms nativePosting_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingEndPosting

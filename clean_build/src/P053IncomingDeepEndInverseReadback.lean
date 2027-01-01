import P053IncomingDeepEndFrames

/- The original checked reference-band readbacks are imported separately to avoid repeated elaboration. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapComplement
open SourceActualTwoCapEndFrame SourceActualIncomingNativeCapGauge001 SourceActualIncomingRadialProjection001
open SourceActualTwoCapFrameConnection SourceActualTwoCapComplement
open Geometry.GG01 Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre Window812 P026Ordinary
open P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints
open P053OriginalDeepEnd P053OriginalEndFull
open KnotHolonomy.ContractRevision20261125.P003 BoundaryEndColour BoundaryConnectionRestriction
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)


theorem incomingFibre_cancel
    (p : Complement unknotRepresentative × Completion.PositiveTime)
    (A : P037OriginalFlat.InitialFibre x d S hS hAb anchor) :
    (incomingFibre x d n S hn anchor w hS hAb hR p.1 p.2).symm
      (incomingFibre x d n S hn anchor w hS hAb hR p.1 p.2 A) = A := by
  exact LinearIsometryEquiv.symm_apply_apply _ _
#print axioms incomingFibre_cancel

theorem originalFrame_cancel
    (p : Complement unknotRepresentative × Completion.PositiveTime)
    (A : Fiber S.bundle (incomingSourcePoint x d n S p)) :
    actualOriginalFrame S.bundle (incomingSourcePoint x d n S p)
      ((actualOriginalFrame S.bundle (incomingSourcePoint x d n S p)).symm A) = A := by
  exact LinearIsometryEquiv.apply_symm_apply _ _
#print axioms originalFrame_cancel

theorem globalFrame_cancel
    (p : Complement unknotRepresentative × Completion.PositiveTime) (A : AdjointModel) :
    globalFrame x d n S hn anchor w hS hAb hR p
      ((globalFrame x d n S hn anchor w hS hAb hR p).symm A) = A := by
  exact LinearIsometryEquiv.apply_symm_apply _ _
#print axioms globalFrame_cancel


theorem globalFrame_physical_apply
    (p : Complement unknotRepresentative × Completion.PositiveTime) (A : AdjointModel) :
    incomingFibre x d n S hn anchor w hS hAb hR p.1 p.2
      (initialFrame S hS hAb anchor A) =
    actualOriginalFrame S.bundle (incomingSourcePoint x d n S p)
      (globalFrame x d n S hn anchor w hS hAb hR p A) := by
  exact (originalFrame_cancel x d n S p _).symm.trans
    (congrArg (actualOriginalFrame S.bundle (incomingSourcePoint x d n S p))
      (globalFrame_apply x d n S hn anchor w hS hAb hR p A).symm)
#print axioms globalFrame_physical_apply

theorem globalFrame_physical_inverse
    (p : Complement unknotRepresentative × Completion.PositiveTime) (A : AdjointModel) :
    incomingFibre x d n S hn anchor w hS hAb hR p.1 p.2
      (initialFrame S hS hAb anchor ((globalFrame x d n S hn anchor w hS hAb hR p).symm A)) =
    actualOriginalFrame S.bundle (incomingSourcePoint x d n S p) A := by
  exact (globalFrame_physical_apply x d n S hn anchor w hS hAb hR p
    ((globalFrame x d n S hn anchor w hS hAb hR p).symm A)).trans
    (congrArg (actualOriginalFrame S.bundle (incomingSourcePoint x d n S p))
      (globalFrame_cancel x d n S hn anchor w hS hAb hR p A))
#print axioms globalFrame_physical_inverse

theorem globalFrame_inverse_apply
    (p : Complement unknotRepresentative × Completion.PositiveTime) (A : AdjointModel) :
    initialFrame S hS hAb anchor ((globalFrame x d n S hn anchor w hS hAb hR p).symm A) =
      (incomingFibre x d n S hn anchor w hS hAb hR p.1 p.2).symm
        (actualOriginalFrame S.bundle (incomingSourcePoint x d n S p) A) := by
  exact (incomingFibre_cancel x d n S hn anchor w hS hAb hR p _).symm.trans
    (congrArg (incomingFibre x d n S hn anchor w hS hAb hR p.1 p.2).symm
      (globalFrame_physical_inverse x d n S hn anchor w hS hAb hR p A))
#print axioms globalFrame_inverse_apply

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053IncomingDeepEnd
end

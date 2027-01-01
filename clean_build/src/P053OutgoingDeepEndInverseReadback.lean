import P053OutgoingDeepEndFrames

/- Checked reference-cover and original frame readbacks are isolated in the preceding module. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDNormalConventions
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open Geometry.GG20 Geometry.GG22 Geometry.GG24 Geometry.GG25Canonical Geometry.GG26CanonicalFibre
open Geometry.GG41Original Geometry.GG41Product P026Ordinary
open P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints P053OriginalDeepEnd
open KnotHolonomy.ContractRevision20261125.P003 BoundaryEndColour BoundaryConnectionRestriction
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)

attribute [local instance] outgoingDeepBoundaryCharts outgoingDeepBoundarySmooth


theorem outgoingFibre_cancel
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (A : P037OriginalFlat.InitialFibre x d S hS hAb anchor) :
    (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2).symm
      (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2 A) = A := by
  exact LinearIsometryEquiv.symm_apply_apply _ _
#print axioms outgoingFibre_cancel

theorem originalFrame_cancel
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (A : Fiber S.bundle (outgoingSourcePoint x d n S p)) :
    actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p)
      ((actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p)).symm A) = A := by
  exact LinearIsometryEquiv.apply_symm_apply _ _
#print axioms originalFrame_cancel

theorem globalFrame_cancel
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (A : AdjointModel) :
    globalFrame x d n S hn anchor w hS hAb p
      ((globalFrame x d n S hn anchor w hS hAb p).symm A) = A := by
  exact LinearIsometryEquiv.apply_symm_apply _ _
#print axioms globalFrame_cancel


theorem globalFrame_physical_apply
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (A : AdjointModel) :
    outgoingFibre x d n S hn anchor w hS hAb p.1 p.2
      (initialFrame S hS hAb anchor A) =
    actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p)
      (globalFrame x d n S hn anchor w hS hAb p A) := by
  exact (originalFrame_cancel x d n S p _).symm.trans
    (congrArg (actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p))
      (globalFrame_apply x d n S hn anchor w hS hAb p A).symm)
#print axioms globalFrame_physical_apply

theorem globalFrame_physical_inverse
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (A : AdjointModel) :
    outgoingFibre x d n S hn anchor w hS hAb p.1 p.2
      (initialFrame S hS hAb anchor ((globalFrame x d n S hn anchor w hS hAb p).symm A)) =
    actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p) A := by
  exact (globalFrame_physical_apply x d n S hn anchor w hS hAb p
    ((globalFrame x d n S hn anchor w hS hAb p).symm A)).trans
    (congrArg (actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p))
      (globalFrame_cancel x d n S hn anchor w hS hAb p A))
#print axioms globalFrame_physical_inverse

theorem globalFrame_inverse_apply
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (A : AdjointModel) :
    initialFrame S hS hAb anchor ((globalFrame x d n S hn anchor w hS hAb p).symm A) =
      (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2).symm
        (actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p) A) := by
  exact (outgoingFibre_cancel x d n S hn anchor w hS hAb p _).symm.trans
    (congrArg (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2).symm
      (globalFrame_physical_inverse x d n S hn anchor w hS hAb p A))
#print axioms globalFrame_inverse_apply

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
end

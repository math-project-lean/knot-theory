import P053OutgoingDeepEndReference
import P053OriginalNativeParallelExtension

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

#check "P053OutgoingDeepEndFibreSmooth_globalFrame_BEGIN"


/-- The unchanged original P026 global realization on the exact GG24 sheet. -/
def globalFrame (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  P026OutgoingGlobal.isometry x d S hS hAb anchor (outgoingCover x d n S hn anchor w p)


theorem globalFrame_eq_original (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) :
    globalFrame x d n S hn anchor w hS hAb p =
      P026OutgoingGlobal.isometry x d S hS hAb anchor (outgoingCover x d n S hn anchor w p) := rfl



theorem fibre_end_coordinates
    (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (A : AdjointModel) :
    outgoingColour x d n S p
      (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2
        (initialFrame S hS hAb anchor A)) =
      BoundaryAdjointModel.modelIdentification.val
        (actualGlobalToEndFrame S.bundle true (outgoingSourcePoint x d n S p)
          (globalFrame x d n S hn anchor w hS hAb p A)) := by
  change outgoingColour x d n S p
    (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2
      (initialFrame S hS hAb anchor A)) =
    BoundaryAdjointModel.modelIdentification.val
      (actualGlobalToEndFrame S.bundle true (outgoingSourcePoint x d n S p)
        (P026OutgoingGlobal.isometry x d S hS hAb anchor
          (outgoingCover x d n S hn anchor w p) A))
  exact (outgoing_coefficient_stationary x d n S hn anchor w hS hAb p.1 p.2
    (initialFrame S hS hAb anchor A)).trans
    ((referenceBand_end_coordinates x d n S hn anchor w hS hAb p.1 A).trans
      (congrArg BoundaryAdjointModel.modelIdentification.val
        (isometry_end_coordinates x d n S hn anchor w hS hAb p A)).symm)
#print axioms fibre_end_coordinates


theorem globalFrame_apply (p : outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (A : AdjointModel) :
    globalFrame x d n S hn anchor w hS hAb p A =
      (actualOriginalFrame S.bundle (outgoingSourcePoint x d n S p)).symm
        (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2
          (initialFrame S hS hAb anchor A)) := by
  symm
  apply (actualGlobalToEndFrame S.bundle true (outgoingSourcePoint x d n S p)).injective
  apply BoundaryAdjointModel.modelIdentification.val.injective
  exact (outgoingColour_global_coordinates x d n S hn anchor w p
    (outgoingFibre x d n S hn anchor w hS hAb p.1 p.2
      (initialFrame S hS hAb anchor A))).symm.trans
    (fibre_end_coordinates x d n S hn anchor w hS hAb p A)
#print axioms globalFrame_apply



end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
end

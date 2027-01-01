import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24PathIndependence
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Handoff20261011.IntegralHurewiczLeftInverse
open KnotHolonomy.Family KnotComplement
open GG20 GG22 GG21PhysicalCoefficient GG21WithinPacket GG21WithinEndpoint
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)

/-- Actual physical end pullback, including its positive time coordinate. -/
abbrev ActualPulledEndCover := Function.Pullback
  (actualBoundaryCoverProjection x d n) (actualPhysicalEndProjection S.completion true)

/-- The fixed original initial fibre in GG26, expressed in the actual global
end trivialization. It is NOT identified with initialFrame.symm. -/
def actualInitialEndFrame : GG26CanonicalFibre.V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  originalAdjointEndFrame S.bundle true (GG26CanonicalFibre.initialPoint S hS hAb anchor)
    (withinPacket_domain S hS hAb anchor (GG21Production.radius S anchor)
      (GG21Production.radius_pos S anchor) 0).1

/-- This explicit transition retains the original initial-frame normalization. -/
def actualInitialToEndTransition : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (GG26CanonicalFibre.initialFrame S hS hAb anchor).trans
    (actualInitialEndFrame x d S hS hAb anchor)

def actualInitialBoundaryPath : Path (productionBoundaryBase x d S hS hAb anchor)
    ((actualBoundaryCoverProjection x d n) (actualBoundaryCoverBasepoint x d n)) :=
  endpointPathsZ (productionBoundaryBase x d S hS hAb anchor) _

/-- The SAME original fibre is transported by actual connection path values.
Smooth/parallel and Lie laws are separate obligations, not definition fields. -/
def actualCanonicalPhysicalFrame (e : ActualPulledEndCover x d S) :
    GG26CanonicalFibre.V S hS hAb anchor ≃ₗᵢ[ℝ] Fiber S.bundle e.val.2.val :=
  (((actualInitialEndFrame x d S hS hAb anchor).trans
    (actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor))).trans
    (actualChosenCoverModelFrame x d S hAb e.val.1)).trans
    (originalAdjointEndFrame S.bundle true e.val.2.val e.val.2.property).symm

theorem actualCanonicalPhysicalFrame_metric (e : ActualPulledEndCover x d S)
    (v w : GG26CanonicalFibre.V S hS hAb anchor) :
    inner ℝ (actualCanonicalPhysicalFrame x d S hS hAb anchor e v)
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e w)=inner ℝ v w :=
  (actualCanonicalPhysicalFrame x d S hS hAb anchor e).inner_map_map v w

theorem actualCanonicalPhysicalFrame_initial_normalization
    (e : ActualPulledEndCover x d S) (v : AdjointModel) :
    originalAdjointEndFrame S.bundle true e.val.2.val e.val.2.property
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e
        (GG26CanonicalFibre.initialFrame S hS hAb anchor v)) =
    actualChosenCoverModelFrame x d S hAb e.val.1
      (actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor)
        (actualInitialToEndTransition x d S hS hAb anchor v)) := by
  simp only [actualCanonicalPhysicalFrame,actualInitialToEndTransition,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCanonicalPhysicalFrame_initial_normalization

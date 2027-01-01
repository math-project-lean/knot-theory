import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24CanonicalPhysicalFrame
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG20 GG21PhysicalCoefficient GG21TracePair GG21EndMatrixDictionary
variable {K : Representative} {disk : ImmersedDisk K}

theorem actualPhysicalProjection_originalBoundary (G : Completion.Geometry disk) (side : Bool)
    (anchor : physicalEndOpen G side) (q : physicalEndOpen G side) :
    actualPhysicalEndProjection G side q=endBoundary G side anchor q.val := by
  have hr : physicalEndRetraction G side anchor q.val=q := by
    unfold physicalEndRetraction
    rw [dif_pos q.property]
  change physicalEndBoundary G side q=physicalEndBoundary G side (physicalEndRetraction G side anchor q.val)
  rw [hr]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)

def actualCanonicalInitialCoefficient (v : GG26CanonicalFibre.V S hS hAb anchor) : AdjointModel :=
  actualBoundaryPathAction x d S hAb (actualInitialBoundaryPath x d S hS hAb anchor)
    (actualInitialEndFrame x d S hS hAb anchor v)

theorem actualCanonicalPhysicalFrame_coefficient (e : ActualPulledEndCover x d S)
    (v : GG26CanonicalFibre.V S hS hAb anchor) :
    originalAdjointEndFrame S.bundle true e.val.2.val e.val.2.property
      (actualCanonicalPhysicalFrame x d S hS hAb anchor e v)=
    actualChosenCoverModelFrame x d S hAb e.val.1 (actualCanonicalInitialCoefficient x d S hS hAb anchor v) := by
  simp only [actualCanonicalPhysicalFrame,actualCanonicalInitialCoefficient,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]

theorem actualCanonicalPhysicalFrame_pair (e : ActualPulledEndCover x d S)
    (v : GG26CanonicalFibre.V S hS hAb anchor) (B : Fiber S.bundle e.val.2.val) :
    ⟪actualCanonicalPhysicalFrame x d S hS hAb anchor e v,B⟫_ℝ=
    tracePair (modelMatrix (actualChosenCoverModelFrame x d S hAb e.val.1
      (actualCanonicalInitialCoefficient x d S hS hAb anchor v)))
      (endMatrix S true e.val.2.val B) := by
  rw [←originalAdjointEndFrame_inner S.bundle true e.val.2.val e.val.2.property,
    original_inner_tracePair,actualCanonicalPhysicalFrame_coefficient,
    ←endMatrix_originalFrame S true e.val.2.val e.val.2.property]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualPhysicalProjection_originalBoundary
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualCanonicalPhysicalFrame_pair

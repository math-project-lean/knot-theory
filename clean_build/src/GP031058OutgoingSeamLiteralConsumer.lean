import GP031058OuterSeamPhysicalCoverage
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment


/-- Literal collar parameter, not a guessed identification of an abstract pair of surfaces. -/
theorem outgoing_parameter_seam_glue (θ : Circle) (t : capAttachmentTimeOpen x d) :
    let u : UnitS3 × capAttachmentTimeOpen x d := (d.representative θ,t)
    ∃ a : outgoingParameterOpen x d, ∃ b : originalSurfacePortion x d G,
      (pushedOutgoing x d a).val = capAttachmentCapPoint x d u ∧
      originalSurfacePointInPiece x d G b = capAttachmentOriginalPoint x d G u ∧
      (pushedOutgoingToFull x d G a).val = originalSurfacePointInX x d G b := by
  intro u
  have cu : capAttachmentCapPoint x d u ∈ outgoingSurfaceSet x d := by
    change (capAttachmentCapPoint x d u).val ∈ sourceCapDivisor x d
    exact (capInteriorCollar_divisor_iff x d (capAttachmentParameter x d u)).mpr ⟨θ,rfl⟩
  have ou := (outgoingSurfaceSeam_exact x d G u).mp cu
  obtain ⟨p,hp⟩ := ou
  let a := (outgoingSurfaceHomeomorph x d).symm ⟨_,cu⟩
  have ae : (pushedOutgoing x d a).val = capAttachmentCapPoint x d u :=
    congrArg Subtype.val ((outgoingSurfaceHomeomorph x d).apply_symm_apply ⟨_,cu⟩)
  let b : originalSurfacePortion x d G := ⟨p,by change surfaceMap d.disk p ∈ (capAttachmentOriginalPiece x d G : Set _); rw [hp]; exact (capAttachmentOriginalPoint x d G u).property⟩
  have be : originalSurfacePointInPiece x d G b = capAttachmentOriginalPoint x d G u := Subtype.ext hp
  refine ⟨a,b,ae,be,?_⟩
  change outgoingInclusion x d G (pushedOutgoing x d a).val = rightInclusion _ (originalSurfacePointInPiece x d G b)
  rw [ae,be]
  apply (collarQuotient_eq_iff (actualTwoCapOverlap x d G) _ _).mpr
  change actualTwoCapPoint x d (.inl u) ∈ (actualTwoCapOverlap x d G).source ∧ actualTwoCapOverlap x d G (actualTwoCapPoint x d (.inl u)) = actualTwoCapOriginalPoint x d G (.inl u)
  exact ⟨by rw [actualTwoCapOverlap_source]; exact mem_range_self _,actualTwoCapOverlap_on x d G _⟩
#print axioms outgoing_parameter_seam_glue
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

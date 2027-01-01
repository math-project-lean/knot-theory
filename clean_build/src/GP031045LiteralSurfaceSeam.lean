import GP031045ActualQuotientAtlasV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def outgoingSurfaceSet : Set (capAttachmentBall x d) := Subtype.val ⁻¹' sourceCapDivisor x d

def originalSurfaceSet : Set (capAttachmentOriginalPiece x d G) :=
  Subtype.val ⁻¹' range (Completion.surfaceMap d.disk)

theorem outgoingSurfaceSeam_exact (p : UnitS3 × capAttachmentTimeOpen x d) :
    capAttachmentCapPoint x d p ∈ outgoingSurfaceSet x d ↔
      capAttachmentOriginalPoint x d G p ∈ originalSurfaceSet x d G := by
  change (capInteriorCollarDiffeomorph x d (capAttachmentParameter x d p)).val ∈ sourceCapDivisor x d ↔
    (actualEndDiffeomorph G true (p.1,capAttachmentShift x d p.2)).val ∈ range (Completion.surfaceMap d.disk)
  rw [capInteriorCollar_divisor_iff]
  change p.1 ∈ range d.representative ↔
    (p.1,capAttachmentShift x d p.2) ∈ (Completion.outerOpenEnd d.disk) ⁻¹' range (Completion.surfaceMap d.disk)
  rw [G.outerOpenEnd_surface_preimage]
  rfl

theorem incomingSurfaceSeam_exact (p : UnitS3 × capAttachmentTimeOpen x d) :
    incomingAttachmentCapPoint x d p ∈ incomingCapDivisor ↔
      incomingAttachmentOriginalPoint x d G p ∈ originalSurfaceSet x d G := by
  change incomingCapPoint (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p ∈ incomingCapDivisor ↔
    (actualEndDiffeomorph G false (p.1,capAttachmentShift x d p.2)).val ∈ range (Completion.surfaceMap d.disk)
  rw [incomingCapPoint_divisor_iff]
  change p.1 ∈ range unknotRepresentative ↔
    (p.1,capAttachmentShift x d p.2) ∈ (Completion.innerOpenEnd d.disk) ⁻¹' range (Completion.surfaceMap d.disk)
  rw [G.innerOpenEnd_surface_preimage]
  rfl

def capSurfaceSet : Set (actualTwoCapPieces x d) :=
  fun q => match q with
    | Sum.inl p => p ∈ outgoingSurfaceSet x d
    | Sum.inr p => p ∈ incomingCapDivisor

/-- Exact membership equivalence on the entire literal overlap, not a
punctured comparison. It uses the original surface preimages of both ends. -/
theorem actualPhysicalDivisor_overlap (p : actualTwoCapPieces x d)
    (hp : p ∈ (actualTwoCapOverlap x d G).source) :
    p ∈ capSurfaceSet x d ↔ actualTwoCapOverlap x d G p ∈ originalSurfaceSet x d G := by
  rw [actualTwoCapOverlap_source] at hp
  obtain ⟨q,rfl⟩ := hp
  rw [actualTwoCapOverlap_on]
  rcases q with q|q
  · exact outgoingSurfaceSeam_exact x d G q
  · exact incomingSurfaceSeam_exact x d G q

#print axioms actualPhysicalDivisor_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
#print KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001.actualTwoCapDivisor

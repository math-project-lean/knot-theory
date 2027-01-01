import GP031050Projection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

theorem originalSurfacePointInX_exact_range :
    range (originalSurfacePointInX x d G) =
      rightInclusion (actualTwoCapOverlap x d G) '' originalSurfaceSet x d G := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨originalSurfacePointInPiece x d G p,mem_range_self p.val,rfl⟩
  · rintro ⟨p,⟨a,ha⟩,rfl⟩
    have h : Completion.surfaceMap d.disk a ∈ (capAttachmentOriginalPiece x d G : Set _) := ha.symm ▸ p.property
    refine ⟨⟨a,h⟩,?_⟩
    exact congrArg (rightInclusion (actualTwoCapOverlap x d G)) (Subtype.ext ha)


def retainedInDivisor (p : originalSurfacePortion x d G) : quotientPhysicalDivisor x d G :=
  fullSurfaceProjection x d G ⟨Sum.inr (originalSurfacePointInPiece x d G p),
    (physicalSource_exact x d G _).mpr (mem_range_self p.val)⟩
theorem retainedInDivisor_range :
    range (retainedInDivisor x d G) = Subtype.val ⁻¹' range (rightInclusion (actualTwoCapOverlap x d G)) := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨originalSurfacePointInPiece x d G p,rfl⟩
  · rintro ⟨q,e⟩
    have hy : rightInclusion (actualTwoCapOverlap x d G) q ∈ quotientPhysicalDivisor x d G := e.symm ▸ y.property
    have hq := (physicalSource_exact x d G (Sum.inr q)).mp hy
    have hr : y.val ∈ range (originalSurfacePointInX x d G) := by
      rw [originalSurfacePointInX_exact_range]; exact ⟨q,hq,e⟩
    obtain ⟨p,hp⟩ := hr
    exact ⟨p,Subtype.ext hp⟩
theorem retainedInDivisor_open : IsOpenEmbedding (retainedInDivisor x d G) := by
  let := actualAmbientTopology x d G
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp (originalSurfacePointInX_isEmbedding x d G),?_⟩
  rw [retainedInDivisor_range]
  exact (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).isOpen_range.preimage continuous_subtype_val
def retainedDivisorHomeomorph : originalSurfacePortion x d G ≃ₜ range (retainedInDivisor x d G) :=
  (retainedInDivisor_open x d G).isEmbedding.toHomeomorph
#print axioms retainedInDivisor_open
#print axioms retainedDivisorHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050

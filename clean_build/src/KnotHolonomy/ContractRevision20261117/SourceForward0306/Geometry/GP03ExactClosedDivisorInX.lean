import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03LiteralSurfaceSeam
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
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
open Geometry.GP01 Geometry.GP02
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def divisorPieceSet : Set (Piece x d G) :=
  fun q => match q with
    | Sum.inl p => p ∈ capSurfaceSet x d
    | Sum.inr p => p ∈ originalSurfaceSet x d G

def quotientPhysicalDivisor : Set (ActualTwoCapAttachment x d G) :=
  collarQuotient (actualTwoCapOverlap x d G) '' divisorPieceSet x d G

theorem divisor_saturated {a b : Piece x d G}
    (h : collarQuotient (actualTwoCapOverlap x d G) a =
      collarQuotient (actualTwoCapOverlap x d G) b) :
    a ∈ divisorPieceSet x d G ↔ b ∈ divisorPieceSet x d G := by
  have he := (collarQuotient_eq_iff (actualTwoCapOverlap x d G) a b).mp h
  rcases a with a|a <;> rcases b with b|b
  · change a = b at he
    subst b
    rfl
  · change a ∈ (actualTwoCapOverlap x d G).source ∧ actualTwoCapOverlap x d G a = b at he
    rcases he with ⟨hs,rfl⟩
    exact actualPhysicalDivisor_overlap x d G a hs
  · change b ∈ (actualTwoCapOverlap x d G).source ∧ actualTwoCapOverlap x d G b = a at he
    rcases he with ⟨hs,rfl⟩
    exact (actualPhysicalDivisor_overlap x d G b hs).symm
  · change a = b at he
    subst b
    rfl

theorem physicalDivisor_quotient_preimage :
    collarQuotient (actualTwoCapOverlap x d G) ⁻¹' quotientPhysicalDivisor x d G =
      divisorPieceSet x d G := by
  ext q
  constructor
  · rintro ⟨a,ha,he⟩
    exact (divisor_saturated x d G he).mp ha
  · intro h
    exact ⟨q,h,rfl⟩

theorem physicalIncomingDivisor_closed : IsClosed incomingCapDivisor := by
  have h (i : Fin 4) : Continuous (fun p : incomingCapBall => p.val i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  exact (isClosed_eq (h 2) continuous_const).inter (isClosed_eq (h 3) continuous_const)

theorem literalPhysicalDivisor_closed : IsClosed (quotientPhysicalDivisor x d G) := by
  letI := actualAmbientTopology x d G
  apply (collarQuotient_isQuotientMap (actualTwoCapOverlap x d G)).isClosed_preimage.mp
  rw [physicalDivisor_quotient_preimage,isClosed_sum_iff,isClosed_sum_iff]
  exact ⟨⟨(sourceCapDivisor_closed x d).preimage continuous_subtype_val,physicalIncomingDivisor_closed⟩,
    G.surfaceClosed.preimage continuous_subtype_val⟩

theorem literalPhysicalDivisor_compact : IsCompact (quotientPhysicalDivisor x d G) := by
  letI := actualQuotient_compact x d G
  exact (literalPhysicalDivisor_closed x d G).isCompact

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

#print axioms literalPhysicalDivisor_compact
#print axioms originalSurfacePointInX_exact_range
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

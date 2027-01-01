import GP031049Audit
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

/-- The actual source consists of the two physical cap divisors and the retained
resolved-surface piece. We use the literal preimage subtype so the topology is
the subspace topology; the next statement identifies it with the piecewise
divisor definition rather than importing any smooth or Hausdorff structure. -/
abbrev physicalSource := (collarQuotient (actualTwoCapOverlap x d G) ⁻¹' quotientPhysicalDivisor x d G : Set _)
def fullSurfaceProjection : physicalSource x d G → quotientPhysicalDivisor x d G :=
  (quotientPhysicalDivisor x d G).restrictPreimage (collarQuotient (actualTwoCapOverlap x d G))
theorem physicalSource_exact (p : Piece x d G) :
    p ∈ physicalSource x d G ↔ p ∈ divisorPieceSet x d G := by
  rw [physicalSource,physicalDivisor_quotient_preimage]
theorem fullSurfaceProjection_fiber (a b : physicalSource x d G) :
    fullSurfaceProjection x d G a = fullSurfaceProjection x d G b ↔
      collarRel (actualTwoCapOverlap x d G) a.val b.val := by
  change (⟨collarQuotient _ a.val,_⟩ : quotientPhysicalDivisor x d G) =
    ⟨collarQuotient _ b.val,_⟩ ↔ _
  rw [Subtype.mk.injEq,collarQuotient_eq_iff]
theorem fullSurfaceProjection_open_quotient :
    letI := actualAmbientTopology x d G
    IsOpenQuotientMap (fullSurfaceProjection x d G) := by
  let := actualAmbientTopology x d G
  let e := actualTwoCapOverlap x d G
  let f := collarQuotient e
  let B := quotientPhysicalDivisor x d G
  have ho := collarQuotient_isOpenMap e
  have hQ := collarQuotient_isQuotientMap e
  refine ⟨?_,?_,?_⟩
  · intro y
    obtain ⟨a,ha⟩ := hQ.surjective y.val
    have hb : collarQuotient e a ∈ quotientPhysicalDivisor x d G := ha.symm ▸ y.property
    exact ⟨⟨a,hb⟩,Subtype.ext ha⟩
  · exact (hQ.continuous.comp continuous_subtype_val).subtype_mk _
  · exact ho.restrictPreimage _
#print axioms fullSurfaceProjection_fiber
#print axioms fullSurfaceProjection_open_quotient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ContinuousOriginalBoundarySheetReturn
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25LiteralBoundaryDeckAndKnot
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Family.KnotComplement GG01 GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
def sphereBall (q : UnitS3) : ClosedBall4 := ⟨q.val,Metric.sphere_subset_closedBall q.property⟩
def regularFullCapFibre (b : SourceCapComplement x d) :
    (capCyclicCoverProjection x d n ⁻¹' {b}) ≃ (capBranchedProjection x d n ⁻¹' {b.val}) where
  toFun e := ⟨capCoverInclusion x d n e.val,congrArg Subtype.val e.property⟩
  invFun e := by
    rcases e with ⟨z,hz⟩; cases z with
    | inl u => exact ⟨u,Subtype.ext hz⟩
    | inr p =>
      exfalso; apply b.property
      exact ⟨p,congrArg Subtype.val (show capAxisPointInBall x d p=b.val from hz)⟩
  left_inv e := rfl
  right_inv e := by
    rcases e with ⟨z,hz⟩; cases z with
    | inl u => rfl
    | inr p => exact False.elim (b.property ⟨p,congrArg Subtype.val (show capAxisPointInBall x d p=b.val from hz)⟩)
def regularSphereCapFibre (b : trueCapParam x d) :
    (capBranchedProjection x d n ⁻¹' {sphereBall b.1.val}) ≃
    (capBranchedProjection x d n ⁻¹' {capOrdinaryBall x d (b.1.val,b.2)}) := by
  have h : (trueCapInterior x d b).val=capOrdinaryBall x d (b.1.val,b.2) := Subtype.ext (actualInteriorPosting x d b)
  exact (((regularFullCapFibre x d n (sourceCapBoundaryInclusion x d b.1)).symm.trans (actualCollarSheetEquiv x d n b)).trans (regularFullCapFibre x d n _)).trans
    (Equiv.cast (congrArg (fun q : ClosedBall4=> ↥(capBranchedProjection x d n ⁻¹' {q})) h))
theorem sphereKnot_divisor (q : UnitS3) : (sphereBall q).val∈sourceCapDivisor x d ↔ q∈range d.representative := by
  have h : (sphereBall q).val∈range (ambientKnot d.representative) ↔ q∈range d.representative := by
    constructor
    · rintro ⟨s,hs⟩; exact ⟨s,Subtype.ext hs⟩
    · rintro ⟨s,hs⟩; exact ⟨s,congrArg Subtype.val hs⟩
  rw [←h,←sourceCap_sphere_intersection x d]; exact ⟨fun h=>⟨h,q.property⟩,And.left⟩
theorem collarKnot_divisor (q : UnitS3 × capAttachmentTimeOpen x d) :
    (capOrdinaryBall x d q).val∈sourceCapDivisor x d ↔ q.1∈range d.representative :=
  capInteriorCollar_divisor_iff x d (capAttachmentParameter x d q)
#print axioms regularSphereCapFibre
#print axioms collarKnot_divisor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical

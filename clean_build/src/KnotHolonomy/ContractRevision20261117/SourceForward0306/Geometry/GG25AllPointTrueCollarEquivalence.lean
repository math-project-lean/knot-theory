import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25FullCollarProjectedCapFibres
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeFilledAxisProjectionContinuity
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
def uniqueOriginalAxisFibre (b : ClosedBall4) (h : b.val∈sourceCapDivisor x d) :
    Unique (capBranchedProjection x d n ⁻¹' {b}) := by
  classical
  let p := h.choose
  have e : capAxisPointInBall x d p=b := Subtype.ext h.choose_spec
  let a : capBranchedProjection x d n ⁻¹' {b} := ⟨capBranchInclusion x d n p,e⟩
  exact ⟨⟨a⟩,fun q=>Subtype.ext (actual_branch_fibre_singleton x d n p q.val (q.property.trans e.symm))⟩
def allOriginalCollarFibres (q : UnitS3 × capAttachmentTimeOpen x d) :
    (capBranchedProjection x d n ⁻¹' {sphereBall q.1}) ≃ (capBranchedProjection x d n ⁻¹' {capOrdinaryBall x d q}) := by
  classical
  by_cases branch : q.1∈range d.representative
  · letI := uniqueOriginalAxisFibre x d n _ ((sphereKnot_divisor x d q.1).mpr branch)
    letI := uniqueOriginalAxisFibre x d n _ ((collarKnot_divisor x d q).mpr branch)
    exact Equiv.ofUnique _ _
  · exact regularSphereCapFibre x d n (⟨q.1,branch⟩,q.2)
abbrev boundaryCylinder := originalFullBoundary x d n × capAttachmentTimeOpen x d
def originalFullCollarForward (v : boundaryCylinder x d n) : ActualOutgoingFilledSeam x d n := by
  let q := (v.1.val.2,v.2)
  let a : capBranchedProjection x d n ⁻¹' {sphereBall q.1} := ⟨v.1.val.1,Subtype.ext v.1.property⟩
  let b := allOriginalCollarFibres x d n q a
  exact ⟨(q,b.val),congrArg Subtype.val b.property⟩
def originalFullCollarBackward (v : ActualOutgoingFilledSeam x d n) : boundaryCylinder x d n := by
  let q := v.val.1
  let b : capBranchedProjection x d n ⁻¹' {capOrdinaryBall x d q} := ⟨v.val.2,Subtype.ext v.property⟩
  let a := (allOriginalCollarFibres x d n q).symm b
  exact (⟨(a.val,q.1),congrArg Subtype.val a.property⟩,q.2)
def actualFullCollarBijection : boundaryCylinder x d n ≃ ActualOutgoingFilledSeam x d n where
  toFun := originalFullCollarForward x d n
  invFun := originalFullCollarBackward x d n
  left_inv v := by
    let q := (v.1.val.2,v.2)
    let a : capBranchedProjection x d n ⁻¹' {sphereBall q.1} := ⟨v.1.val.1,Subtype.ext v.1.property⟩
    exact Prod.ext (Subtype.ext (Prod.ext (congrArg Subtype.val ((allOriginalCollarFibres x d n q).symm_apply_apply a)) rfl)) rfl
  right_inv v := by
    let q := v.val.1
    let b : capBranchedProjection x d n ⁻¹' {capOrdinaryBall x d q} := ⟨v.val.2,Subtype.ext v.property⟩
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((allOriginalCollarFibres x d n q).apply_symm_apply b)))
#print axioms actualFullCollarBijection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical

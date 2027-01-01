import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25AllPointTrueCollarEquivalence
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
open SourceActualCapNormalCharts
def capUnfill (e : CapFilledCarrier x d n) (h : e∉range (capBranchInclusion x d n)) : CapCyclicComplementCover x d n :=
  match e with
  | .inl a => a
  | .inr p => (h ⟨p,rfl⟩).elim
theorem capUnfill_read (e : CapFilledCarrier x d n) (h : e∉range (capBranchInclusion x d n)) :
    capCoverInclusion x d n (capUnfill x d n e h)=e := by
  cases e with
  | inl _ => rfl
  | inr p => exact (h ⟨p,rfl⟩).elim
theorem capUnfill_cont {I : Type*} [TopologicalSpace I] (f : I→CapFilledCarrier x d n) (cf : Continuous f)
    (h : ∀ i,f i∉range (capBranchInclusion x d n)) : Continuous (fun i=>capUnfill x d n (f i) (h i)) := by
  apply (capCoverInclusion_isOpenEmbedding x d n).isEmbedding.isInducing.continuous_iff.mpr
  exact cf.congr (fun i=>(capUnfill_read x d n (f i) (h i)).symm)
theorem regularFullCapFibre_inverse (b : SourceCapComplement x d) (a : capBranchedProjection x d n ⁻¹' {b.val})
    (h : a.val∉range (capBranchInclusion x d n)) :
    ((regularFullCapFibre x d n b).symm a).val=capUnfill x d n a.val h := by
  apply capCoverInclusion_injective x d n; rw [capUnfill_read]
  exact congrArg Subtype.val ((regularFullCapFibre x d n b).apply_symm_apply a)
theorem castCapFibre_val {b c : ClosedBall4} (eq : b=c) (a : capBranchedProjection x d n ⁻¹' {b}) :
    ((Equiv.cast (congrArg (fun z : ClosedBall4=> ↥(capBranchedProjection x d n ⁻¹' {z})) eq)) a).val=a.val := by cases eq; rfl
theorem castCapFibre_symm_val {b c : ClosedBall4} (eq : b=c) (a : capBranchedProjection x d n ⁻¹' {c}) :
    ((Equiv.cast (congrArg (fun z : ClosedBall4=> ↥(capBranchedProjection x d n ⁻¹' {z})) eq)).symm a).val=a.val := by cases eq; rfl
abbrev regularCylinder := {v : boundaryCylinder x d n // v.1.val.2∉range d.representative}
abbrev regularInterior := {v : ActualOutgoingFilledSeam x d n // v.val.1.1∉range d.representative}
def cylinderRegPoint (v : regularCylinder x d n) : actualBoundarySheetTotal x d n := by
  let q : trueCapParam x d := (⟨v.val.1.val.2,v.property⟩,v.val.2)
  let a : capBranchedProjection x d n ⁻¹' {(sourceCapBoundaryInclusion x d q.1).val} :=
    ⟨v.val.1.val.1,Subtype.ext v.val.1.property⟩
  let r := (regularFullCapFibre x d n (sourceCapBoundaryInclusion x d q.1)).symm a
  exact ⟨(r.val,q),r.property⟩
def interiorRegPoint (v : regularInterior x d n) : actualInteriorSheetTotal x d n := by
  let q : trueCapParam x d := (⟨v.val.val.1.1,v.property⟩,v.val.val.1.2)
  let a : capBranchedProjection x d n ⁻¹' {(trueCapInterior x d q).val} :=
    ⟨v.val.val.2,Subtype.ext (v.val.property.trans (actualInteriorPosting x d q).symm)⟩
  let r := (regularFullCapFibre x d n (trueCapInterior x d q)).symm a
  exact ⟨(r.val,q),r.property⟩
theorem actualForward_regular_cap (v : regularCylinder x d n) :
    (originalFullCollarForward x d n v.val).val.2=
      capCoverInclusion x d n (boundaryToInterior x d n (cylinderRegPoint x d n v)).val.1 := by
  dsimp only [originalFullCollarForward,allOriginalCollarFibres]; rw [dif_neg v.property]
  let q : trueCapParam x d := (⟨v.val.1.val.2,v.property⟩,v.val.2)
  have h : (trueCapInterior x d q).val=capOrdinaryBall x d (q.1.val,q.2) := Subtype.ext (actualInteriorPosting x d q)
  let a : capCyclicCoverProjection x d n ⁻¹' {trueCapInterior x d q} := ⟨(boundaryToInterior x d n (cylinderRegPoint x d n v)).val.1,(boundaryToInterior x d n (cylinderRegPoint x d n v)).property⟩
  exact castCapFibre_val x d n h (regularFullCapFibre x d n _ a)
theorem actualBackward_regular_cap (v : regularInterior x d n) :
    (originalFullCollarBackward x d n v.val).1.val.1=
      capCoverInclusion x d n (interiorToBoundary x d n (interiorRegPoint x d n v)).val.1 := by
  dsimp only [originalFullCollarBackward,allOriginalCollarFibres]; rw [dif_neg v.property]
  let q : trueCapParam x d := (⟨v.val.val.1.1,v.property⟩,v.val.val.1.2)
  let B := trueCapInterior x d q
  let a : capBranchedProjection x d n ⁻¹' {capOrdinaryBall x d (q.1.val,q.2)} := ⟨v.val.val.2,Subtype.ext v.val.property⟩
  let b : capBranchedProjection x d n ⁻¹' {B.val} := ⟨a.val,Subtype.ext (v.val.property.trans (actualInteriorPosting x d q).symm)⟩
  have h : B.val=capOrdinaryBall x d (q.1.val,q.2) := Subtype.ext (actualInteriorPosting x d q)
  let castF := Equiv.cast (congrArg (fun z : ClosedBall4=> ↥(capBranchedProjection x d n ⁻¹' {z})) h)
  have eq : castF.symm a=b := Subtype.ext (castCapFibre_symm_val x d n h a)
  let F := fun c : capBranchedProjection x d n ⁻¹' {B.val} => capCoverInclusion x d n
    ((actualCollarSheetEquiv x d n q).symm ((regularFullCapFibre x d n B).symm c)).val
  exact congrArg F eq
#print axioms actualForward_regular_cap
#print axioms actualBackward_regular_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical

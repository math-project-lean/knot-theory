import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualCapCyclicResidueIdentity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapCyclicCover SourceActualCapCyclicFibers SourceCapPositiveDeckMonodromy
open SourceActualCapPositiveDeck SourceActualCapPositiveMeridian
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open GG20 GG22 GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (G : Completion.Geometry d.disk)
theorem actual_deck_iterations_eq (e : ActualOutgoingLiftedEnd x d G n) (k l : ℕ) :
    (actualOutgoingPositiveDeck x d G n)^[k] e=(actualOutgoingPositiveDeck x d G n)^[l] e ↔ (k:ZMod n)=(l:ZMod n) := by
  let y := actualPhysicalEndProjection G true e.val.2
  let inc := sourceCapBoundaryInclusion x d
  let T : (capCyclicCoverProjection x d n ⁻¹' {inc y}) → ActualOutgoingLiftedEnd x d G n :=
    fun z => ⟨(⟨(z.val,y),z.property⟩,e.val.2),rfl⟩
  let a : capCyclicCoverProjection x d n ⁻¹' {inc y} := ⟨e.val.1.val.1,e.val.1.property.trans (congrArg inc e.property)⟩
  have h : T a=e := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl e.property.symm)) rfl)
  have comm : Function.Semiconj T (capPositiveDeckOnFiber x d n (inc y)) (actualOutgoingPositiveDeck x d G n) :=
    fun _ => rfl
  have inj : Injective T := fun _ _ eq => Subtype.ext (congrArg (fun q : ActualOutgoingLiftedEnd x d G n => q.val.1.val.1) eq)
  rw [←h,←comm.iterate_right k a,←comm.iterate_right l a,inj.eq_iff]
  exact actual_cap_fibre_residue_eq x d n a k l
theorem original_physical_residue_cocycle (a b c : ActualOutgoingLiftedEnd x d G n) {i j k : ℕ}
    (ab : (actualOutgoingPositiveDeck x d G n)^[i] a=b)
    (bc : (actualOutgoingPositiveDeck x d G n)^[j] b=c)
    (ac : (actualOutgoingPositiveDeck x d G n)^[k] a=c) : (k:ZMod n)=(j:ZMod n)+i := by
  rw [←Nat.cast_add]; apply (actual_deck_iterations_eq x d n G a k (j+i)).mp
  rw [Function.iterate_add_apply,ab,bc,ac]
#print axioms original_physical_residue_cocycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical

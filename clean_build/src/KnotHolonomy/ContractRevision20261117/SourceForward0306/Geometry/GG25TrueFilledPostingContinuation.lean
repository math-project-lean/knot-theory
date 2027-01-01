import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PrescribedOriginalSeamSheet
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GenuineFullCollarAllDeckPowers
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
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open GG20 GG24
universe u
variable (G : Completion.Geometry d.disk)

open SourceCapFullDiskTransition SourceActualCapPositiveDeck

theorem unique_filled_posting_at_true_branch (z w : ActualOutgoingFilledSeam x d n)
    (eq : z.val.1=w.val.1) (br : z.val.2∈range (capBranchInclusion x d n)) : z=w := by
  have hd := (capBranchedProjection_divisor_iff x d n z.val.2).mpr br
  rw [z.property] at hd
  let b := capOrdinaryBall x d z.val.1
  letI := uniqueOriginalAxisFibre x d n b hd
  let a : capBranchedProjection x d n ⁻¹' {b} := ⟨z.val.2,Subtype.ext z.property⟩
  let a' : capBranchedProjection x d n ⁻¹' {b} := ⟨w.val.2,Subtype.ext (w.property.trans (congrArg (fun s=>(capOrdinaryBall x d s).val) eq.symm))⟩
  exact Subtype.ext (Prod.ext eq (congrArg Subtype.val (Subsingleton.elim a a')))
theorem true_filled_overlap_extends_deck {I : Type*} (hn : 0<n) (A B : I→ActualOutgoingFilledSeam x d n)
    (k : ℕ) (eq : ∀ q,(A q).val.1=(B q).val.1)
    (regular : ∀ q,(A q).val.2∉range (capBranchInclusion x d n) →
      (actualOutgoingFilledDeckHomeomorph x d n hn)^[k] (A q)=B q) :
    ∀ q,(actualOutgoingFilledDeckHomeomorph x d n hn)^[k] (A q)=B q := by
  intro q
  by_cases h : (A q).val.2∈range (capBranchInclusion x d n)
  · have base (j : ℕ) : ((actualOutgoingFilledDeckHomeomorph x d n hn)^[j] (A q)).val.1=(A q).val.1 := by
      induction j with
      | zero => rfl
      | succ j hj => rw [iterate_succ_apply']; exact hj
    have az := unique_filled_posting_at_true_branch x d n (A q)
      ((actualOutgoingFilledDeckHomeomorph x d n hn)^[k] (A q)) (base k).symm h
    exact az.symm.trans (unique_filled_posting_at_true_branch x d n (A q) (B q) (eq q) h)
  · exact regular q h
#print axioms true_filled_overlap_extends_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical

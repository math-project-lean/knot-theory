import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ExactPhysicalSheetFaithfulReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25PhysicalDeckResidueCocycle
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapCyclicCover SourceActualCapCyclicFibers SourceCapPositiveDeckMonodromy
open SourceActualCapPositiveDeck SourceActualCapPositiveMeridian
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open GG20 GG22 GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (G : Completion.Geometry d.disk)

variable {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
def physCapSlot (e : ActualOutgoingLiftedEnd x d G n) := e.val.1.val.1
theorem physCapSlot_cont : Continuous (physCapSlot x d n G) := continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
theorem physCapSlot_proj (e : ActualOutgoingLiftedEnd x d G n) :
    capCyclicCoverProjection x d n (physCapSlot x d n G e)=sourceCapBoundaryInclusion x d (actualPhysicalEndProjection G true e.val.2) :=
  e.val.1.property.trans (congrArg _ e.property)
theorem same_connected_physical_sheet [NeZero n] (L M : C(I,ActualOutgoingLiftedEnd x d G n)) (w : I)
    (b : ∀ z,(L z).val.2=(M z).val.2) :
    ∃ k : ℕ,k<n ∧ (∀ z,(actualOutgoingPositiveDeck x d G n)^[k] (L z)=M z) ∧
      ∀ j : ℕ, (∃ z,(actualOutgoingPositiveDeck x d G n)^[j] (L z)=M z)→(j:ZMod n)=(k:ZMod n) := by
  obtain ⟨k,kn,atw⟩ := actualOutgoingSheet_orbit_positive x d n G (L w) (M w) (b w)
  let H := (actualOutgoingPositiveDeck x d G n)^[k] ∘ L
  have cH : Continuous H := ((actualOutgoingPositiveDeck x d G n).continuous.iterate k).comp L.continuous
  have base (z) : (H z).val.2=(M z).val.2 := by
    change ((actualOutgoingPositiveDeck x d G n)^[k] (L z)).val.2=(M z).val.2
    have e (j : ℕ) : ((actualOutgoingPositiveDeck x d G n)^[j] (L z)).val.2=(L z).val.2 := by
      induction j with
      | zero => rfl
      | succ j hj => rw [iterate_succ_apply']; exact hj
    exact (e k).trans (b z)
  let f := physCapSlot x d n G
  have pr : capCyclicCoverProjection x d n ∘ (f ∘ H)=capCyclicCoverProjection x d n ∘ (f ∘ M) := by
    funext z; exact (physCapSlot_proj x d n G (H z)).trans ((congrArg (fun t=>sourceCapBoundaryInclusion x d (actualPhysicalEndProjection G true t)) (base z)).trans (physCapSlot_proj x d n G (M z)).symm)
  have cc := physCapSlot_cont x d n G
  have eq := (capCyclicCoverProjection_isCovering x d n).eq_of_comp_eq (cc.comp cH) (cc.comp M.continuous) pr w (congrArg f atw)
  have same (z) : H z=M z := by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; apply Prod.ext
      · exact congrFun eq z
      · exact (H z).property.trans ((congrArg _ (base z)).trans (M z).property.symm)
    · exact base z
  refine ⟨k,kn,same,?_⟩; rintro j ⟨z,hz⟩
  exact (actual_deck_iterations_eq x d n G (L z) j k).mp (hz.trans (same z).symm)
#print axioms same_connected_physical_sheet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical

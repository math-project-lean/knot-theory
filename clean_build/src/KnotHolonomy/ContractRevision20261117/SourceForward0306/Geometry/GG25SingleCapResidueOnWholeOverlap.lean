import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ConnectedPrescribedPhysicalCover
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology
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

variable {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
def trueRegularDeck (hn : 0<n) (z : regularInterior x d n) : regularInterior x d n :=
  ⟨actualOutgoingFilledDeckHomeomorph x d n hn z.val,z.property⟩
include G in
theorem true_seam_whole_overlap_one_residue [NeZero n] (A B : C(I,regularInterior x d n)) (w : I)
    (eq : ∀ z,(A z).val.val.1=(B z).val.val.1) :
    ∃ k : ℕ,k<n ∧ ∀ z,(actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[k] (A z).val=(B z).val := by
  let f := actualGG24FromRegularSeam x d n G
  let c : C(regularInterior x d n,ActualOutgoingLiftedEnd x d G n) := ⟨f,actualGG24FromRegularSeam_cont x d n G⟩
  have base (z) : ((c.comp A) z).val.2=((c.comp B) z).val.2 := by
    apply Subtype.ext; apply Subtype.ext
    change (actualGG24FromRegularSeam x d n G _).val.2.val.val=(actualGG24FromRegularSeam x d n G _).val.2.val.val
    rw [actualGG24FromRegularSeam_physical,actualGG24FromRegularSeam_physical]
    exact congrArg (originalCollarAmbient x d G true) (eq z)
  obtain ⟨k,kn,all,_⟩ := same_connected_physical_sheet x d n G (c.comp A) (c.comp B) w base
  have sf : Semiconj f (trueRegularDeck x d n (NeZero.pos n)) (actualOutgoingPositiveDeck x d G n) := actualGG24FromRegularSeam_fullClock x d n G (NeZero.pos n)
  have sv : Semiconj (Subtype.val : regularInterior x d n → ActualOutgoingFilledSeam x d n)
    (trueRegularDeck x d n (NeZero.pos n)) (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n)) := fun _=>rfl
  refine ⟨k,kn,?_⟩; intro z
  rw [←sv.iterate_right k (A z)]
  apply congrArg Subtype.val; apply prescribed_GG24_seam_injective x d n G
  exact (sf.iterate_right k (A z)).trans (all z)
#print axioms true_seam_whole_overlap_one_residue
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical

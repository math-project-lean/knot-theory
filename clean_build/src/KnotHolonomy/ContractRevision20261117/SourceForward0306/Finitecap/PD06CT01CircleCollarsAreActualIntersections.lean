import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01ActualSigmaOpenCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01IncomingSourceCollar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01OutgoingSourceCollar
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
open _root_.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualCapInteriorCollar SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
open Geometry.GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

private def range_subset_collar_homeomorph {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (f : P → Y) (he : IsEmbedding f) (S : Set P) (T : Set Y) (eq : ∀ p, p ∈ S ↔ f p ∈ T) :
    S ≃ₜ ↥(range f ∩ T) := by
  let g : S → ↥(range f ∩ T) := fun q => ⟨f q.val,mem_range_self _, (eq q.val).mp q.property⟩
  have cg : Continuous g := (he.continuous.comp continuous_subtype_val).subtype_mk _
  have eg : IsEmbedding g := IsEmbedding.of_comp cg continuous_subtype_val (he.comp IsEmbedding.subtypeVal)
  have su : Function.Surjective g := by
    rintro ⟨p,⟨⟨q,hq⟩,hp⟩⟩
    have hh : f q ∈ T := hq.symm ▸ hp
    exact ⟨⟨q,(eq q).mpr hh⟩,Subtype.ext hq⟩
  let E := Equiv.ofBijective g ⟨eg.injective,su⟩
  refine ⟨E,cg,eg.isInducing.continuous_iff.mpr ?_⟩
  change Continuous (g ∘ E.symm)
  simpa only [show g ∘ E.symm = id from funext E.apply_symm_apply] using continuous_id

/-- The actual incoming collar is homeomorphic to the literal open
intersection in the fixed original surface, not just to a model copy. -/
def actual_CT01_incoming_sigma_intersection :
    IncomingSurfaceParam x d ≃ₜ ↥(ct01ActualIncoming x d G ∩ ct01ActualRetained x d G) :=
  (actual_CT01_incoming_source_collar x d G).trans
    (range_subset_collar_homeomorph (incomingDiskInDivisor x d G)
      (incomingDiskInDivisor_isOpenEmbedding x d G).isEmbedding (incomingDiskBand x d)
      (ct01ActualRetained x d G) (fun z => disk_band_iff x d G z))

/-- The actual outgoing collar uses the same retained range and its genuine
native working-knot parameter and inverse clock. -/
def actual_CT01_outgoing_sigma_intersection :
    (Circle × capAttachmentTimeOpen x d) ≃ₜ ↥(ct01ActualOutgoing x d G ∩ ct01ActualRetained x d G) :=
  (actual_CT01_outgoing_source_collar x d G).trans
    (range_subset_collar_homeomorph (pushedOutgoingToFull x d G)
      (pushedOutgoingToFull_isOpenEmbedding x d G).isEmbedding (outgoingMeetsRetained x d G)
      (ct01ActualRetained x d G) (fun _ => Iff.rfl))

theorem actual_CT01_sigma_collar_intersection_partition :
    (ct01ActualIncoming x d G ∪ ct01ActualOutgoing x d G) ∩ ct01ActualRetained x d G =
      (ct01ActualIncoming x d G ∩ ct01ActualRetained x d G) ∪
      (ct01ActualOutgoing x d G ∩ ct01ActualRetained x d G) ∧
    Disjoint (ct01ActualIncoming x d G ∩ ct01ActualRetained x d G)
      (ct01ActualOutgoing x d G ∩ ct01ActualRetained x d G) := by
  refine ⟨Set.union_inter_distrib_right _ _ _,?_⟩
  exact (ct01_actual_sigma_open_cover x d G).2.2.2.1.mono inter_subset_left inter_subset_left
#print axioms actual_CT01_incoming_sigma_intersection
#print axioms actual_CT01_outgoing_sigma_intersection
#print axioms actual_CT01_sigma_collar_intersection_partition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

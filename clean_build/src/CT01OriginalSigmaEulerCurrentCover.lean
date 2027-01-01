import GP031055ActualRayDescent
import GP031058OutgoingPhysicalCollarConnected
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold CategoryTheory DifferentialGeometry.Topology
open scoped ContDiff Manifold InnerProductSpace
open _root_.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerCover
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031045V2 GP031046 GP031047 GP031048 GP031049 GP031050 GP031055 GP031058
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d

def ct01ActualRetained : Set (OriginalSigma x d G) := range (retainedInDivisor x d G)
def ct01ActualIncoming : Set (OriginalSigma x d G) := range (incomingDiskInDivisor x d G)
def ct01ActualOutgoing : Set (OriginalSigma x d G) := range (pushedOutgoingToFull x d G)

/-- The actual two-open cover of the original Σ has retained source on
one side and the two *disjoint native cap images* on the other. -/
theorem ct01_actual_sigma_open_cover :
    IsOpen (ct01ActualRetained x d G) ∧
    IsOpen (ct01ActualIncoming x d G) ∧
    IsOpen (ct01ActualOutgoing x d G) ∧
    Disjoint (ct01ActualIncoming x d G) (ct01ActualOutgoing x d G) ∧
    ct01ActualRetained x d G ∪ (ct01ActualIncoming x d G ∪ ct01ActualOutgoing x d G) = univ := by
  refine ⟨(retainedInDivisor_open x d G).isOpen_range,
    (incomingDiskInDivisor_isOpenEmbedding x d G).isOpen_range,
    (pushedOutgoingToFull_isOpenEmbedding x d G).isOpen_range,?_ ,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨o,ho⟩
    exact caps_disjoint_on_sigma x d G o i ho
  · apply eq_univ_of_forall
    intro p
    obtain ⟨q,rfl⟩ := surfacePiecePoint_surjective x d G p
    rcases q with (q|q)|q
    · exact Or.inr (Or.inr (mem_range_self q))
    · exact Or.inr (Or.inl (mem_range_self q))
    · exact Or.inl (mem_range_self q)

/-- The actual outgoing SOURCE overlap is the genuine collar of the working
knot, with inverse recovered from its certified embedded ambient parameters. -/
def actual_CT01_outgoing_source_collar : (Circle × T) ≃ₜ outgoingMeetsRetained x d G := by
  let f := physicalOutgoingOverlapParam x d G
  let j := fun p : outgoingMeetsRetained x d G => (pushedOutgoing x d p.val).val
  have jc : Continuous j := continuous_subtype_val.comp
    ((outgoingSurfaceHomeomorph x d).continuous.comp continuous_subtype_val)
  have pairEmb : IsEmbedding (fun p : Circle × T => (d.representative p.1,p.2)) :=
    d.representative.isEmbedding.prodMap (Homeomorph.refl T).isEmbedding
  have emb : IsEmbedding (j ∘ f) := by
    have e : j ∘ f = fun p : Circle × T => capAttachmentCapPoint x d (d.representative p.1,p.2) :=
      funext (physicalOutgoingOverlapParam_point x d G)
    rw [e]
    exact (capAttachmentCapPoint_isOpenEmbedding x d).isEmbedding.comp pairEmb
  have E := IsEmbedding.of_comp (physicalOutgoingOverlapParam_cont x d G) jc emb
  let w := Equiv.ofBijective f ⟨E.injective,physicalOutgoingOverlapParam_surj x d G⟩
  refine ⟨w,physicalOutgoingOverlapParam_cont x d G,E.isInducing.continuous_iff.mpr ?_⟩
  have eq : f ∘ w.symm = id := funext w.apply_symm_apply
  change Continuous (f ∘ w.symm)
  rw [eq]
  exact continuous_id
theorem actual_CT01_outgoing_source_collar_read (p : Circle × T) :
    (actual_CT01_outgoing_source_collar x d G) p = physicalOutgoingOverlapParam x d G p := rfl
private def range_subset_collar_homeomorph {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (f : P → Y) (he : IsEmbedding f) (S : Set P) (S0 : Set Y) (eq : ∀ p, p ∈ S ↔ f p ∈ S0) :
    S ≃ₜ ↥(range f ∩ S0) := by
  let g : S → ↥(range f ∩ S0) := fun q => ⟨f q.val,mem_range_self _, (eq q.val).mp q.property⟩
  have cg : Continuous g := (he.continuous.comp continuous_subtype_val).subtype_mk _
  have eg : IsEmbedding g := IsEmbedding.of_comp cg continuous_subtype_val (he.comp IsEmbedding.subtypeVal)
  have su : Function.Surjective g := by
    rintro ⟨p,⟨⟨q,hq⟩,hp⟩⟩
    have hh : f q ∈ S0 := hq.symm ▸ hp
    exact ⟨⟨q,(eq q).mpr hh⟩,Subtype.ext hq⟩
  let E := Equiv.ofBijective g ⟨eg.injective,su⟩
  refine ⟨E,cg,eg.isInducing.continuous_iff.mpr ?_⟩
  change Continuous (g ∘ E.symm)
  simpa only [show g ∘ E.symm = id from funext E.apply_symm_apply] using continuous_id

/-- The native incoming disk collar uses the graph of its true posting;
its angular and time parameters have not been independently chosen. -/
def actual_CT01_incoming_sigma_intersection :
    IncomingSurfaceParam x d ≃ₜ ↥(ct01ActualIncoming x d G ∩ ct01ActualRetained x d G) := by
  let f : IncomingSurfaceParam x d → physicalIncomingDisk := incomingDiskSeamPt x d
  let e : physicalIncomingDisk → OriginalSigma x d G := incomingDiskInDivisor x d G
  have hf : IsEmbedding f := by
    have hc : Continuous f := by
      apply incomingPlaneDiskHomeomorph.isEmbedding.isInducing.continuous_iff.mpr
      apply Continuous.subtype_mk
      change Continuous (fun u : IncomingSurfaceParam x d => incomingDiskToBall (incomingDiskSeamPt x d u))
      simp_rw [incomingDiskSeam_raw]
      exact (incomingAttachmentCapPoint_isOpenEmbedding x d).continuous.comp
        ((unknotRepresentative.contMDiff.continuous.comp continuous_fst).prodMk continuous_snd)
    have pairEmb : IsEmbedding (incomingKnotParam x d) :=
      unknotRepresentative.isEmbedding.prodMap (Homeomorph.refl T).isEmbedding
    apply IsEmbedding.of_comp hc (continuous_subtype_val.comp incomingPlaneDiskHomeomorph.continuous)
    have eq : (Subtype.val ∘ incomingPlaneDiskHomeomorph) ∘ f =
        incomingAttachmentCapPoint x d ∘ incomingKnotParam x d :=
      funext (incomingDiskSeam_raw x d)
    rw [eq]
    exact (incomingAttachmentCapPoint_isOpenEmbedding x d).isEmbedding.comp pairEmb
  have ge : IsEmbedding (e ∘ f) := (incomingDiskInDivisor_isOpenEmbedding x d G).isEmbedding.comp hf
  let j : IncomingSurfaceParam x d → ↥(ct01ActualIncoming x d G ∩ ct01ActualRetained x d G) :=
    fun p => ⟨e (f p),mem_range_self _, ⟨incomingOriginalSurfaceSeamPt x d G p,
      (incoming_exact_seam x d G p).symm⟩⟩
  have cj : Continuous j := ge.continuous.subtype_mk _
  have ej : IsEmbedding j := IsEmbedding.of_comp cj continuous_subtype_val ge
  have sj : Surjective j := by
    rintro ⟨_,⟨⟨u,rfl⟩,⟨v,h⟩⟩⟩
    obtain ⟨p,hp,_⟩ := (incoming_seam_full_graph x d G u v).mp h.symm
    exact ⟨p,Subtype.ext (congrArg e hp.symm)⟩
  let E := Equiv.ofBijective j ⟨ej.injective,sj⟩
  refine ⟨E,cj,ej.isInducing.continuous_iff.mpr ?_⟩
  change Continuous (j ∘ E.symm)
  simpa only [show j ∘ E.symm = id from funext E.apply_symm_apply] using continuous_id

theorem actual_CT01_incoming_sigma_intersection_read (p : IncomingSurfaceParam x d) :
    (actual_CT01_incoming_sigma_intersection x d G p).val =
      incomingDiskInDivisor x d G (incomingDiskSeamPt x d p) := rfl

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

#print axioms ct01_actual_sigma_open_cover
#print axioms actual_CT01_incoming_sigma_intersection
#print axioms actual_CT01_outgoing_sigma_intersection
#print axioms actual_CT01_incoming_sigma_intersection_read
#print axioms actual_CT01_outgoing_source_collar_read
#print axioms actual_CT01_sigma_collar_intersection_partition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerCover

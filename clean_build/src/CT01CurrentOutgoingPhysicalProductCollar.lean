import CT01CurrentLiteralSourceCircleHomeomorph
import GP031058OutgoingPhysicalCollarConnected
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPhysicalProductCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralSourceCircleHomeomorph
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "e" => actualTwoCapOverlap x d G

/-- Current physical outgoing angular-clock collar, with continuous inverse
obtained from the original cap's native embedding. -/
def ct01_current_outgoing_physical_collar_model :
    (Circle × T) ≃ₜ outgoingMeetsRetained x d G := by
  let f := physicalOutgoingOverlapParam x d G
  let j := fun p : outgoingMeetsRetained x d G => (pushedOutgoing x d p.val).val
  have jc : Continuous j := continuous_subtype_val.comp
    ((outgoingSurfaceHomeomorph x d).continuous.comp continuous_subtype_val)
  have pairEmb : IsEmbedding (fun p : Circle × T => (d.representative p.1,p.2)) :=
    d.representative.isEmbedding.prodMap (Homeomorph.refl T).isEmbedding
  have emb : IsEmbedding (j ∘ f) := by
    have eq : j ∘ f = fun p : Circle × T => capAttachmentCapPoint x d (d.representative p.1,p.2) :=
      funext (physicalOutgoingOverlapParam_point x d G)
    rw [eq]
    exact (capAttachmentCapPoint_isOpenEmbedding x d).isEmbedding.comp pairEmb
  have E := IsEmbedding.of_comp (physicalOutgoingOverlapParam_cont x d G) jc emb
  let F := Equiv.ofBijective f ⟨E.injective, physicalOutgoingOverlapParam_surj x d G⟩
  refine ⟨F, physicalOutgoingOverlapParam_cont x d G, E.isInducing.continuous_iff.mpr ?_⟩
  change Continuous (f ∘ F.symm)
  rw [show f ∘ F.symm = id from funext F.apply_symm_apply]
  exact continuous_id

def ct01CurrentOutgoingPhysicalProduct (p : Circle × T) : Y :=
  pushedOutgoingToFull x d G (ct01_current_outgoing_physical_collar_model x d G p).val

theorem ct01_current_outgoing_physical_product_open :
    IsOpenEmbedding (ct01CurrentOutgoingPhysicalProduct x d G) :=
  (pushedOutgoingToFull_isOpenEmbedding x d G).comp
    ((outgoingMeetsRetained x d G).isOpen.isOpenEmbedding_subtypeVal.comp
      (ct01_current_outgoing_physical_collar_model x d G).isOpenEmbedding)

/-- The outgoing slice of the full open product is literally the same
physical point as the second circle in the admitted compact intersection. -/
theorem ct01_current_outgoing_physical_product_slice (t : T) (θ : Circle) :
    ct01CurrentOutgoingPhysicalProduct x d G (θ,t) =
      (ct01_current_literal_source_circle_homeomorph x d G t (Sum.inr θ)).val := by
  apply Subtype.ext
  rw [ct01_current_literal_source_circle_homeomorph_readback]
  change leftInclusion e (Sum.inl
      (pushedOutgoing x d (physicalOutgoingOverlapParam x d G (θ,t)).val).val) =
    leftInclusion e (Sum.inl (capAttachmentCapPoint x d (d.representative θ,t)))
  rw [physicalOutgoingOverlapParam_point]

#print axioms ct01_current_outgoing_physical_product_open
#print axioms ct01_current_outgoing_physical_product_slice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingPhysicalProductCollar

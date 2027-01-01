import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03OutgoingPhysicalCollarConnected
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 Geometry.GP02
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

local notation "I4" => 𝓘(ℝ,V4)

local notation "I2" => 𝓡 2

local notation "T" => capAttachmentTimeOpen x d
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
#print axioms actual_CT01_outgoing_source_collar_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

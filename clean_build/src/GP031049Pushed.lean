import GP031048Audit
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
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
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)


open SourceActualCapAttachment
/-- Domain is the actual pushed-in Seifert surface over the original outgoing attachment ball. -/
def outgoingParameterOpen : TopologicalSpace.Opens ((sourceCapSurface x).core.carrier) :=
  ⟨(sourceCap x d).map ⁻¹' (capAttachmentBall x d : Set V4),
    (capAttachmentBall x d).isOpen.preimage (sourceCap x d).map.contMDiff.continuous⟩
def pushedOutgoing (p : outgoingParameterOpen x d) : outgoingSurfaceSet x d :=
  ⟨⟨(sourceCap x d).map p.val,p.property⟩,p.val,rfl⟩
theorem pushedOutgoing_bijective : Function.Bijective (pushedOutgoing x d) := by
  constructor
  · intro p q h
    exact Subtype.ext ((sourceCap x d).map.isEmbedding.injective (congrArg (fun s : outgoingSurfaceSet x d => s.val.val) h))
  · intro q
    obtain ⟨p,hp⟩ := q.property
    refine ⟨⟨p,?_⟩,?_⟩
    · change (sourceCap x d).map p ∈ (capAttachmentBall x d : Set V4); rw [hp]; exact q.val.property
    · exact Subtype.ext (Subtype.ext hp)
def outgoingSurfaceEquiv : outgoingParameterOpen x d ≃ outgoingSurfaceSet x d :=
  Equiv.ofBijective _ (pushedOutgoing_bijective x d)
def outgoingSurfaceHomeomorph : outgoingParameterOpen x d ≃ₜ outgoingSurfaceSet x d where
  toEquiv := outgoingSurfaceEquiv x d
  continuous_toFun := (((sourceCap x d).map.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (sourceCap x d).map.isEmbedding.isInducing.continuous_iff.mpr
    have e : ((sourceCap x d).map ∘ (fun q : outgoingSurfaceSet x d => ((outgoingSurfaceEquiv x d).symm q).val)) = fun q => q.val.val := by
      funext q
      exact congrArg (fun s : outgoingSurfaceSet x d => s.val.val) ((outgoingSurfaceEquiv x d).apply_symm_apply q)
    change Continuous ((sourceCap x d).map ∘ (fun q : outgoingSurfaceSet x d => ((outgoingSurfaceEquiv x d).symm q).val))
    rw [e]; exact continuous_subtype_val.comp continuous_subtype_val
#print axioms outgoingSurfaceHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049

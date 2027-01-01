import GG40ActualOutgoingSignedSmoothZero

/-! The literal coarse short-tail posting and its unchanged projection
square. The physical boundary and signed clock are not reparameterized. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG25Canonical Geometry.GG41Original
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

/-- The old physical right inclusion, on exactly the original short ray. -/
def physicalShortPosting (q : UnitS3 × gg40SignedTailTime B.gamma) :
    ActualOutgoingAuxiliaryPhysicalCap x d :=
  rightInclusion (outgoingAuxiliaryOverlap x d)
    (q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property⟩)

theorem physicalShortPosting_openEmbedding :
    IsOpenEmbedding (physicalShortPosting x d n hn S anchor B) := by
  let j : UnitS3 × gg40SignedTailTime B.gamma → OriginalOutgoingExtendedProduct x d :=
    fun q => (q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property⟩)
  apply (rightInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).comp
  apply IsOpenEmbedding.of_comp j
    (IsOpenEmbedding.id.prodMap (outwardClockDomain x d).isOpen.isOpenEmbedding_subtypeVal)
  exact IsOpenEmbedding.id.prodMap (gg40SignedTailTime B.gamma).isOpen.isOpenEmbedding_subtypeVal

theorem physicalShortPosting_injective :
    Injective (physicalShortPosting x d n hn S anchor B) :=
  (physicalShortPosting_openEmbedding x d n hn S anchor B).injective

theorem physicalShortPosting_commutes (q : OutgoingBoundary x d n × gg40SignedTailTime B.gamma) :
    outgoingNativeToPhysical x d n hn (actualGG40SignedTailPosting x d n hn S anchor B q)=
      physicalShortPosting x d n hn S anchor B (q.1.val.2,q.2) :=
  outgoingNativeToPhysical_on_tail x d n hn
    (q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property⟩)

#print axioms physicalShortPosting_openEmbedding
#print axioms physicalShortPosting_commutes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical

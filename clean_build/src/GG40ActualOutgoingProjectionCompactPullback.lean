import GG40ActualOutgoingClosedCoreAndTail
import GG40ActualOutgoingAuxiliaryHausdorff

/-! R-P037/GG40 CP011. The actual CP007 original outgoing projection
pulls compact physical support back to compact native support, including the
zero seam and the filled axis. No new height or measure is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false

open Set Function Topology Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open Geometry Geometry.GG25Canonical Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open SourceCapBranchedTopology SourceCapFilledHausdorff SourceCapFilledCompact
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev OriginalOutgoingPhysicalClosedTail := UnitS3 × Ici (0:ℝ)

private def nonnegativePhysicalClock (t : Ici (0:ℝ)) : outwardClockDomain x d :=
  ⟨t.val,(neg_lt_zero.mpr (capAttachmentWidth_pos x d)).trans_le t.property⟩

private def nonnegativePhysicalClockHomeomorph :
    (Ici (0:ℝ)) ≃ₜ {t : outwardClockDomain x d // 0 ≤ t.val} where
  toFun t := ⟨nonnegativePhysicalClock x d t,t.property⟩
  invFun t := ⟨t.val.val,t.property⟩
  left_inv t := Subtype.ext rfl
  right_inv t := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem nonnegativePhysicalClock_isEmbedding :
    IsEmbedding (nonnegativePhysicalClock x d) :=
  IsEmbedding.subtypeVal.comp (nonnegativePhysicalClockHomeomorph x d).isEmbedding

private def physicalClosedTailInclusion (q : OriginalOutgoingPhysicalClosedTail) :
    OriginalOutgoingExtendedProduct x d :=
  (q.1,nonnegativePhysicalClock x d q.2)

/-- The physical closed tail of the exact CP001 quotient, with no reclocking. -/
def actualOutgoingPhysicalClosedTailMap (q : OriginalOutgoingPhysicalClosedTail) :
    ActualOutgoingAuxiliaryPhysicalCap x d :=
  rightInclusion (outgoingAuxiliaryOverlap x d) (physicalClosedTailInclusion x d q)

private theorem outgoingPhysicalNegativeRight_isLeft (t : OriginalOutgoingExtendedProduct x d)
    (ht : t.2.val < 0) :
    ∃ a : capAttachmentBall x d,
      leftInclusion (outgoingAuxiliaryOverlap x d) a =
        rightInclusion (outgoingAuxiliaryOverlap x d) t := by
  have hmem : t ∈ range (outgoingProductLeg x d) := by
    rw [outgoingProductLeg_range]
    exact ht
  obtain ⟨p,hp⟩ := hmem
  exact ⟨capAttachmentCapPoint x d p,
    (outgoingAuxiliary_left_right_iff x d _ _).mpr ⟨p,rfl,hp⟩⟩

theorem actualOutgoingPhysicalClosedTailMap_range :
    range (actualOutgoingPhysicalClosedTailMap x d) =
      (range (leftInclusion (outgoingAuxiliaryOverlap x d)))ᶜ := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩ ⟨a,ha⟩
    exact outgoingAuxiliary_true_outward_not_cap x d a
      (physicalClosedTailInclusion x d q) q.2.property ha
  · intro hz
    obtain ⟨w,rfl⟩ := collarQuotient_surjective (outgoingAuxiliaryOverlap x d) z
    rcases w with a | t
    · exact False.elim (hz ⟨a,rfl⟩)
    · by_cases ht : 0 ≤ t.2.val
      · let q : OriginalOutgoingPhysicalClosedTail := (t.1,⟨t.2.val,ht⟩)
        exact ⟨q,rfl⟩
      · obtain ⟨a,ha⟩ := outgoingPhysicalNegativeRight_isLeft x d t (lt_of_not_ge ht)
        exact False.elim (hz ⟨a,ha⟩)

theorem actualOutgoingPhysicalClosedTailMap_isClosedEmbedding :
    IsClosedEmbedding (actualOutgoingPhysicalClosedTailMap x d) := by
  refine ⟨(rightInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).isEmbedding.comp
      (IsEmbedding.id.prodMap (nonnegativePhysicalClock_isEmbedding x d)),?_⟩
  rw [actualOutgoingPhysicalClosedTailMap_range]
  exact (leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).isOpen_range.isClosed_compl

/-- The projection uses the literal original pullback component and exact t. -/
def originalOutgoingClosedTailProjection (p : OriginalOutgoingNativeClosedTail x d n) :
    OriginalOutgoingPhysicalClosedTail := (p.1.val.2,p.2)

theorem originalOutgoingClosedTailProjection_continuous :
    Continuous (originalOutgoingClosedTailProjection x d n) :=
  (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd

theorem outgoingNativeToPhysical_on_closedTail (p : OriginalOutgoingNativeClosedTail x d n) :
    outgoingNativeToPhysical x d n hn (actualOutgoingNativeClosedTailMap x d n hn p) =
      actualOutgoingPhysicalClosedTailMap x d (originalOutgoingClosedTailProjection x d n p) :=
  outgoingNativeToPhysical_on_tail x d n hn (outgoingClosedTailInclusion x d n p)

include hn in
theorem originalOutgoingClosedTailProjection_compact_preimage
    (K : Set OriginalOutgoingPhysicalClosedTail) (hK : IsCompact K) :
    IsCompact ((originalOutgoingClosedTailProjection x d n) ⁻¹' K) := by
  letI : CompactSpace (originalFullBoundary x d n) := originalOutgoingNativeBoundary_compact x d n hn
  have hbound : IsCompact ((univ : Set (originalFullBoundary x d n)) ×ˢ (Prod.snd '' K)) :=
    isCompact_univ.prod (hK.image continuous_snd)
  have hc : IsClosed ((originalOutgoingClosedTailProjection x d n) ⁻¹' K) :=
    hK.isClosed.preimage (originalOutgoingClosedTailProjection_continuous x d n)
  refine hbound.of_isClosed_subset hc ?_
  intro p hp
  exact ⟨mem_univ _, ⟨originalOutgoingClosedTailProjection x d n p,hp,rfl⟩⟩

/-- Exact disjunctive support decomposition, not a claim of disjointness at t=0. -/
theorem outgoingNativeToPhysical_preimage_split (K : Set (ActualOutgoingAuxiliaryPhysicalCap x d)) :
    (outgoingNativeToPhysical x d n hn) ⁻¹' K =
      (range (actualOutgoingNativeClosedCoreMap x d n hn) ∩
        (outgoingNativeToPhysical x d n hn) ⁻¹' K) ∪
      (actualOutgoingNativeClosedTailMap x d n hn) ''
        ((originalOutgoingClosedTailProjection x d n) ⁻¹'
          ((actualOutgoingPhysicalClosedTailMap x d) ⁻¹' K)) := by
  ext z
  constructor
  · intro hz
    have hcover : z ∈ range (actualOutgoingNativeClosedCoreMap x d n hn) ∪
        range (actualOutgoingNativeClosedTailMap x d n hn) := by
      rw [actualOutgoingNativeCore_closedTail_cover]
      exact mem_univ z
    rcases hcover with ha | ⟨p,rfl⟩
    · exact Or.inl ⟨ha,hz⟩
    · right
      refine ⟨p,?_,rfl⟩
      change actualOutgoingPhysicalClosedTailMap x d
        (originalOutgoingClosedTailProjection x d n p) ∈ K
      change outgoingNativeToPhysical x d n hn (actualOutgoingNativeClosedTailMap x d n hn p) ∈ K at hz
      rwa [outgoingNativeToPhysical_on_closedTail] at hz
  · rintro (⟨_,hz⟩ | ⟨p,hp,rfl⟩)
    · exact hz
    · change outgoingNativeToPhysical x d n hn (actualOutgoingNativeClosedTailMap x d n hn p) ∈ K
      rw [outgoingNativeToPhysical_on_closedTail]
      exact hp

/-- Compactly supported physical tests pull back to compact native support on
the same auxiliary cap, including the seam and filled ramification locus. -/
theorem outgoingNativeToPhysical_compact_preimage
    (K : Set (ActualOutgoingAuxiliaryPhysicalCap x d)) (hK : IsCompact K) :
    IsCompact ((outgoingNativeToPhysical x d n hn) ⁻¹' K) := by
  letI : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) := outgoingAuxiliary_hausdorff x d
  have hpclosed : IsClosed ((outgoingNativeToPhysical x d n hn) ⁻¹' K) :=
    hK.isClosed.preimage (outgoingNativeToPhysical_continuous x d n hn)
  have hcore := (actualOutgoingNativeClosedCore_compact x d n hn).inter_right hpclosed
  have hKt : IsCompact ((actualOutgoingPhysicalClosedTailMap x d) ⁻¹' K) :=
    (actualOutgoingPhysicalClosedTailMap_isClosedEmbedding x d).isCompact_preimage hK
  have ht := originalOutgoingClosedTailProjection_compact_preimage x d n hn _ hKt
  have htail := ht.image
    (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).isEmbedding.continuous
  rw [outgoingNativeToPhysical_preimage_split]
  exact hcore.union htail

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary

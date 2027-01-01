import GG40ActualOutgoingNativeToPhysical

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
open Set Function Filter Topology Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open Geometry Geometry.GG25Canonical Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open SourceCapBranchedTopology SourceCapFilledHausdorff SourceCapFilledCompact
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

abbrev OriginalOutgoingNativeClosedTail :=
  originalFullBoundary x d n × (Ici (0:ℝ))

private def outgoingNonnegativeClock (s : Ici (0:ℝ)) : outwardClockDomain x d :=
  ⟨s.val,(neg_lt_zero.mpr (capAttachmentWidth_pos x d)).trans_le s.property⟩

private def outgoingNonnegativeClockHomeomorph :
    (Ici (0:ℝ)) ≃ₜ {s : outwardClockDomain x d // 0 ≤ s.val} where
  toFun s := ⟨outgoingNonnegativeClock x d s,s.property⟩
  invFun s := ⟨s.val.val,s.property⟩
  left_inv s := Subtype.ext rfl
  right_inv s := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem outgoingNonnegativeClock_isEmbedding :
    IsEmbedding (outgoingNonnegativeClock x d) :=
  IsEmbedding.subtypeVal.comp (outgoingNonnegativeClockHomeomorph x d).isEmbedding

def outgoingClosedTailInclusion (t : OriginalOutgoingNativeClosedTail x d n) :
    OriginalOutgoingNativeTail x d n :=
  (t.1,outgoingNonnegativeClock x d t.2)

theorem outgoingClosedTailInclusion_isEmbedding :
    IsEmbedding (outgoingClosedTailInclusion x d n) :=
  IsEmbedding.id.prodMap (outgoingNonnegativeClock_isEmbedding x d)

def actualOutgoingNativeClosedTailMap (t : OriginalOutgoingNativeClosedTail x d n) :
    ActualOutgoingAuxiliaryNativeCap x d n hn :=
  rightInclusion (outgoingActualNativeOverlap x d n hn) (outgoingClosedTailInclusion x d n t)

private theorem actualOutgoingNegativeRight_isLeft (t : OriginalOutgoingNativeTail x d n)
    (ht : t.2.val < 0) :
    ∃ a : nativeAuxCapInterior x d n,
      leftInclusion (outgoingActualNativeOverlap x d n hn) a =
        rightInclusion (outgoingActualNativeOverlap x d n hn) t := by
  have hmem : t ∈ range (outgoingActualNativeTailLeg x d n) := by
    rw [outgoingActualNativeTailLeg_range]
    exact ht
  obtain ⟨p,hp⟩ := hmem
  exact ⟨outgoingOriginalBoundaryToNativeCap x d n hn p,
    (outgoingActualNative_left_right_iff x d n hn _ _).mpr ⟨p,rfl,hp⟩⟩

theorem actualOutgoingNativeClosedTailMap_range :
    range (actualOutgoingNativeClosedTailMap x d n hn) =
      (range (leftInclusion (outgoingActualNativeOverlap x d n hn)))ᶜ := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩ ⟨a,ha⟩
    exact outgoingActualNative_true_outward_not_cap x d n hn a
      (outgoingClosedTailInclusion x d n p) p.2.property ha
  · intro hz
    obtain ⟨p,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) z
    rcases p with a|t
    · exact False.elim (hz ⟨a,rfl⟩)
    · by_cases ht : 0 ≤ t.2.val
      · let q : OriginalOutgoingNativeClosedTail x d n := (t.1,⟨t.2.val,ht⟩)
        exact ⟨q,rfl⟩
      · obtain ⟨a,ha⟩ := actualOutgoingNegativeRight_isLeft x d n hn t (lt_of_not_ge ht)
        exact False.elim (hz ⟨a,ha⟩)

theorem actualOutgoingNativeClosedTailMap_isClosedEmbedding :
    IsClosedEmbedding (actualOutgoingNativeClosedTailMap x d n hn) := by
  refine ⟨(rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).isEmbedding.comp
      (outgoingClosedTailInclusion_isEmbedding x d n),?_⟩
  rw [actualOutgoingNativeClosedTailMap_range]
  exact (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).isOpen_range.isClosed_compl

def actualOutgoingNativeClosedTailHomeomorph :
    OriginalOutgoingNativeClosedTail x d n ≃ₜ range (actualOutgoingNativeClosedTailMap x d n hn) :=
  (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).isEmbedding.toHomeomorph

def actualOutgoingNativeBoundaryZero (y : originalFullBoundary x d n) :
    ActualOutgoingAuxiliaryNativeCap x d n hn :=
  rightInclusion (outgoingActualNativeOverlap x d n hn) (y,outgoingNativeZeroClock x d)

private theorem actualOutgoingClosedCore_on_left (a : nativeAuxCapInterior x d n) :
    actualOutgoingNativeClosedCoreMap x d n hn a.val =
      leftInclusion (outgoingActualNativeOverlap x d n hn) a := by
  classical
  unfold actualOutgoingNativeClosedCoreMap
  rw [dif_pos a.property] <;> rfl

private theorem actualOutgoingOldBoundary_notInterior (y : originalFullBoundary x d n) :
    y.val.1 ∉ nativeAuxCapInterior x d n := by
  intro hy
  have hh : ‖(capBranchedProjection x d n y.val.1).val‖ < 1 := mem_ball_zero_iff.mp hy
  have hnorm : ‖y.val.2.val‖=1 := mem_sphere_zero_iff_norm.mp y.val.2.property
  rw [show (capBranchedProjection x d n y.val.1).val = y.val.2.val from y.property,hnorm] at hh
  exact (lt_irrefl (1:ℝ)) hh

theorem actualOutgoingNativeBoundaryZero_closedCore (y : originalFullBoundary x d n) :
    actualOutgoingNativeClosedCoreMap x d n hn y.val.1 = actualOutgoingNativeBoundaryZero x d n hn y := by
  classical
  have hy := actualOutgoingOldBoundary_notInterior x d n y
  unfold actualOutgoingNativeClosedCoreMap
  rw [dif_neg hy]
  change rightInclusion (outgoingActualNativeOverlap x d n hn)
    (originalActualNativeBoundaryPoint x d n y.val.1 hy,outgoingNativeZeroClock x d) =
    rightInclusion (outgoingActualNativeOverlap x d n hn) (y,outgoingNativeZeroClock x d)
  apply congrArg (rightInclusion (outgoingActualNativeOverlap x d n hn))
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact y.property
  · rfl

theorem actualOutgoingNativeCore_closedTail_cover :
    range (actualOutgoingNativeClosedCoreMap x d n hn) ∪ range (actualOutgoingNativeClosedTailMap x d n hn) =
      univ := by
  ext z
  constructor
  · intro _
    exact mem_univ z
  · intro _
    obtain ⟨p,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) z
    rcases p with a|t
    · exact Or.inl ⟨a.val,actualOutgoingClosedCore_on_left x d n hn a⟩
    · by_cases ht : 0 ≤ t.2.val
      · let q : OriginalOutgoingNativeClosedTail x d n := (t.1,⟨t.2.val,ht⟩)
        exact Or.inr ⟨q,rfl⟩
      · obtain ⟨a,ha⟩ := actualOutgoingNegativeRight_isLeft x d n hn t (lt_of_not_ge ht)
        exact Or.inl ⟨a.val,(actualOutgoingClosedCore_on_left x d n hn a).trans ha⟩

theorem actualOutgoingNativeCore_closedTail_inter :
    range (actualOutgoingNativeClosedCoreMap x d n hn) ∩ range (actualOutgoingNativeClosedTailMap x d n hn) =
      range (actualOutgoingNativeBoundaryZero x d n hn) := by
  ext z
  constructor
  · rintro ⟨⟨a,rfl⟩,⟨p,hp⟩⟩
    by_cases hi : a ∈ nativeAuxCapInterior x d n
    · have ha := actualOutgoingClosedCore_on_left x d n hn (⟨a,hi⟩ : nativeAuxCapInterior x d n)
      exact False.elim (outgoingActualNative_true_outward_not_cap x d n hn ⟨a,hi⟩
        (outgoingClosedTailInclusion x d n p) p.2.property (ha.symm.trans hp.symm))
    · refine ⟨originalActualNativeBoundaryPoint x d n a hi,?_⟩
      classical
      unfold actualOutgoingNativeClosedCoreMap
      rw [dif_neg hi] <;> rfl
  · rintro ⟨y,rfl⟩
    exact ⟨⟨y.val.1,actualOutgoingNativeBoundaryZero_closedCore x d n hn y⟩,
      ⟨(y,⟨0,Set.mem_Ici.mpr (le_refl (0:ℝ))⟩),rfl⟩⟩

theorem actualOutgoingNativeBoundaryZero_compact :
    IsCompact (range (actualOutgoingNativeBoundaryZero x d n hn)) := by
  letI := originalOutgoingNativeBoundary_compact x d n hn
  apply isCompact_range
  exact (rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous.comp
    (continuous_id.prodMk continuous_const)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary

set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.OriginalOutgoingNativeClosedTail
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingClosedTailInclusion
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingClosedTailInclusion_isEmbedding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeClosedTailMap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeClosedTailMap_range
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeClosedTailMap_isClosedEmbedding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeClosedTailHomeomorph
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeBoundaryZero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeBoundaryZero_closedCore
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeCore_closedTail_cover
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeCore_closedTail_inter
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeBoundaryZero_compact

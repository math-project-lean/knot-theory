import GG40ActualOutgoingNativeBoundaryNeighbourhood
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter Topology Metric
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapFilledHausdorff SourceCapFilledCompact SourceOpenCollarGluing
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapSphereCollar
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem originalCapNotInterior_on_sphere (a : CapFilledCarrier x d n)
    (ha : a ∉ nativeAuxCapInterior x d n) :
    (capBranchedProjection x d n a).val ∈ sphere (0:E4) 1 := by
  have h1 : ‖(capBranchedProjection x d n a).val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right]
      using (capBranchedProjection x d n a).property
  have h2 : ¬ ‖(capBranchedProjection x d n a).val‖ < 1 := by
    intro he
    apply ha
    exact mem_ball_zero_iff.mpr he
  exact mem_sphere_zero_iff_norm.mpr (le_antisymm h1 (le_of_not_gt h2))

def originalActualNativeBoundaryPoint (a : CapFilledCarrier x d n)
    (ha : a ∉ nativeAuxCapInterior x d n) : originalFullBoundary x d n :=
  ⟨(a,⟨(capBranchedProjection x d n a).val,originalCapNotInterior_on_sphere x d n a ha⟩),rfl⟩

def outgoingNativeZeroClock : outwardClockDomain x d :=
  ⟨0,neg_lt_zero.mpr (capAttachmentWidth_pos x d)⟩

def actualOutgoingNativeClosedCoreMap (a : CapFilledCarrier x d n) :
    ActualOutgoingAuxiliaryNativeCap x d n hn := by
  classical
  exact if h : a ∈ nativeAuxCapInterior x d n then
    leftInclusion (outgoingActualNativeOverlap x d n hn) ⟨a,h⟩
  else rightInclusion (outgoingActualNativeOverlap x d n hn)
    (originalActualNativeBoundaryPoint x d n a h,outgoingNativeZeroClock x d)

def outgoingTrimmedClosedBandTail (p : OriginalOutgoingTrimmedBand x d n) :
    OriginalOutgoingNativeTail x d n :=
  (p.1,⟨-p.2.val,neg_lt_neg (p.2.property.2.trans_lt (outgoingTrimWidth_lt x d))⟩)

theorem outgoingTrimmedClosedBandTail_continuous :
    Continuous (outgoingTrimmedClosedBandTail x d n) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)

theorem actualOutgoingNativeClosedCoreMap_on_band (p : OriginalOutgoingTrimmedBand x d n) :
    actualOutgoingNativeClosedCoreMap x d n hn (outgoingTrimmedNativeCapBand x d n p) =
      rightInclusion (outgoingActualNativeOverlap x d n hn) (outgoingTrimmedClosedBandTail x d n p) := by
  classical
  let J := outgoingTrimmedNativeCapBand x d n p
  by_cases hz : p.2.val = 0
  · have hJ : J = p.1.val.1 :=
      originalClosedNativeCapFamily_zero x d n (outgoingTrimmedBandIncl x d n p) hz
    have hnmem : J ∉ nativeAuxCapInterior x d n := by
      intro g
      change (capBranchedProjection x d n J).val ∈ ball (0:E4) 1 at g
      rw [hJ] at g
      have he : (capBranchedProjection x d n p.1.val.1).val = p.1.val.2.val := p.1.property
      rw [he,mem_ball_zero_iff] at g
      have hs := mem_sphere_zero_iff_norm.mp p.1.val.2.property
      linarith
    change actualOutgoingNativeClosedCoreMap x d n hn J = _
    unfold actualOutgoingNativeClosedCoreMap
    rw [dif_neg hnmem]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · exact hJ
      · apply Subtype.ext
        change (capBranchedProjection x d n J).val = p.1.val.2.val
        rw [hJ]
        exact p.1.property
    · apply Subtype.ext
      change (0:ℝ) = -p.2.val
      rw [hz,neg_zero]
  · have hs : 0 < p.2.val := lt_of_le_of_ne p.2.property.1 (fun e => hz e.symm)
    have hb : p.2.val < capAttachmentWidth x d := p.2.property.2.trans_lt (outgoingTrimWidth_lt x d)
    let v : boundaryCylinder x d n := (p.1,⟨p.2.val,hs,hb⟩)
    have hJ : J = (outgoingOriginalBoundaryToNativeCap x d n hn v).val :=
      originalClosedNativeCapFamily_same_original x d n hn (outgoingTrimmedBandIncl x d n p) hs hb
    have him : J ∈ nativeAuxCapInterior x d n :=
      hJ.symm ▸ (outgoingOriginalBoundaryToNativeCap x d n hn v).property
    change actualOutgoingNativeClosedCoreMap x d n hn J = _
    unfold actualOutgoingNativeClosedCoreMap
    rw [dif_pos him]
    apply (outgoingActualNative_left_right_iff x d n hn _ _).mpr
    exact ⟨v,Subtype.ext hJ.symm,rfl⟩

theorem actualOutgoingNativeClosedCoreMap_continuous :
    Continuous (actualOutgoingNativeClosedCoreMap x d n hn) := by
  classical
  rw [continuous_iff_continuousAt]
  intro a
  by_cases ha : a ∈ nativeAuxCapInterior x d n
  · have h : Continuous (fun q : nativeAuxCapInterior x d n =>
        actualOutgoingNativeClosedCoreMap x d n hn q.val) := by
      apply (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous.congr
      intro q
      unfold actualOutgoingNativeClosedCoreMap
      rw [dif_pos q.property]
    exact (continuousOn_iff_continuous_restrict.mpr h).continuousAt
      ((nativeAuxCapInterior x d n).isOpen.mem_nhds ha)
  · let O := outgoingActualNativeBoundaryNeighbourhood x d n
    have hop : IsOpen O := outgoingActualNativeBoundaryNeighbourhood_isOpen x d n
    have hm : a ∈ O := outgoingActualNativeBoundaryNeighbourhood_contains x d n a
      (originalCapNotInterior_on_sphere x d n a ha)
    let W := outgoingTrimmedNativeCapBandHomeomorph x d n hn
    let e (b : O) : range (outgoingTrimmedNativeCapBand x d n) :=
      ⟨b.val,outgoingActualNativeBoundaryNeighbourhood_subset_band x d n hn b.property⟩
    have ce : Continuous e := continuous_subtype_val.subtype_mk _
    have h : Continuous (fun b : O => actualOutgoingNativeClosedCoreMap x d n hn b.val) := by
      have hc := (rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).continuous.comp
        ((outgoingTrimmedClosedBandTail_continuous x d n).comp (W.symm.continuous.comp ce))
      apply hc.congr
      intro b
      have he : outgoingTrimmedNativeCapBand x d n (W.symm (e b)) = b.val :=
        congrArg Subtype.val (W.apply_symm_apply (e b))
      exact (actualOutgoingNativeClosedCoreMap_on_band x d n hn (W.symm (e b))).symm.trans
        (congrArg (actualOutgoingNativeClosedCoreMap x d n hn) he)
    exact (continuousOn_iff_continuous_restrict.mpr h).continuousAt (hop.mem_nhds hm)

theorem actualOutgoingNativeClosedCoreMap_injective :
    Injective (actualOutgoingNativeClosedCoreMap x d n hn) := by
  classical
  intro a b h
  by_cases ha : a ∈ nativeAuxCapInterior x d n <;>
    by_cases hb : b ∈ nativeAuxCapInterior x d n
  · unfold actualOutgoingNativeClosedCoreMap at h
    rw [dif_pos ha,dif_pos hb] at h
    exact congrArg Subtype.val ((leftInclusion_isOpenEmbedding
      (outgoingActualNativeOverlap x d n hn)).injective h)
  · unfold actualOutgoingNativeClosedCoreMap at h
    rw [dif_pos ha,dif_neg hb] at h
    exact (outgoingActualNative_true_outward_not_cap x d n hn _ _ (by exact le_refl (0:ℝ)) h).elim
  · unfold actualOutgoingNativeClosedCoreMap at h
    rw [dif_neg ha,dif_pos hb] at h
    exact (outgoingActualNative_true_outward_not_cap x d n hn _ _ (by exact le_refl (0:ℝ)) h.symm).elim
  · unfold actualOutgoingNativeClosedCoreMap at h
    rw [dif_neg ha,dif_neg hb] at h
    have he := (rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective h
    exact congrArg (fun p : OriginalOutgoingNativeTail x d n => p.1.val.1) he

theorem actualOutgoingNativeClosedCoreMap_isClosedEmbedding :
    IsClosedEmbedding (actualOutgoingNativeClosedCoreMap x d n hn) := by
  letI := capFilled_compactSpace x d n hn
  letI := outgoingNativeAuxiliary_hausdorff x d n hn
  exact (actualOutgoingNativeClosedCoreMap_continuous x d n hn).isClosedEmbedding
    (actualOutgoingNativeClosedCoreMap_injective x d n hn)

theorem actualOutgoingNativeClosedCore_compact :
    IsCompact (range (actualOutgoingNativeClosedCoreMap x d n hn)) := by
  letI := capFilled_compactSpace x d n hn
  exact isCompact_range (actualOutgoingNativeClosedCoreMap_continuous x d n hn)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalCapNotInterior_on_sphere
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.originalActualNativeBoundaryPoint
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeZeroClock
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeClosedCoreMap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimmedClosedBandTail
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingTrimmedClosedBandTail_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeClosedCoreMap_on_band
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeClosedCoreMap_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeClosedCoreMap_injective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeClosedCoreMap_isClosedEmbedding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeClosedCore_compact

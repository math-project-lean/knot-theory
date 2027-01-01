import GG40ActualOutgoingNativeClosedCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapFilledHausdorff SourceCapFilledCompact SourceOpenCollarGluing
open SourceCapFullDiskTransition SourceActualCapPositiveDeck SourceCapFilledDeckPeriod
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def outgoingActualPositiveDeckInterior (a : nativeAuxCapInterior x d n) :
    nativeAuxCapInterior x d n :=
  ⟨capFilledPositiveDeck x d n a.val,by
    change (capBranchedProjection x d n (capFilledPositiveDeck x d n a.val)).val ∈ capAttachmentBall x d
    rw [actualFullCapPositiveDeck_projection]
    exact a.property⟩

theorem outgoingActualPositiveDeckInterior_continuous (hn : 0<n) :
    Continuous (outgoingActualPositiveDeckInterior x d n) :=
  ((actualFullCapPositiveDeckHomeomorph x d n hn).continuous.comp continuous_subtype_val).subtype_mk _

def outgoingActualPositiveDeckTail :
    OriginalOutgoingNativeTail x d n ≃ₜ OriginalOutgoingNativeTail x d n :=
  (originalFullBoundaryDeck x d n hn).prodCongr (Homeomorph.refl _)

theorem outgoingActualPositiveDeckTail_time (t : OriginalOutgoingNativeTail x d n) :
    (outgoingActualPositiveDeckTail x d n hn t).2=t.2 := rfl

theorem outgoingActualPositiveDeck_capLeg (p : boundaryCylinder x d n) :
    outgoingActualPositiveDeckInterior x d n (outgoingOriginalBoundaryToNativeCap x d n hn p) =
      outgoingOriginalBoundaryToNativeCap x d n hn (fullCylinderPositiveClock x d n hn p) := by
  have hu := actualFullCollar_clock_powers x d n hn 1 p
  rw [Function.iterate_one,Function.iterate_one] at hu
  apply Subtype.ext
  exact (congrArg (fun z : ActualOutgoingFilledSeam x d n => z.val.2) hu).symm

theorem outgoingActualPositiveDeck_tailLeg (p : boundaryCylinder x d n) :
    outgoingActualPositiveDeckTail x d n hn (outgoingActualNativeTailLeg x d n p) =
      outgoingActualNativeTailLeg x d n (fullCylinderPositiveClock x d n hn p) := rfl

private theorem outgoingActualPositiveDeck_mixed
    (a : nativeAuxCapInterior x d n) (t : OriginalOutgoingNativeTail x d n)
    (he : leftInclusion (outgoingActualNativeOverlap x d n hn) a =
      rightInclusion (outgoingActualNativeOverlap x d n hn) t) :
    leftInclusion (outgoingActualNativeOverlap x d n hn)
      (outgoingActualPositiveDeckInterior x d n a) =
    rightInclusion (outgoingActualNativeOverlap x d n hn)
      (outgoingActualPositiveDeckTail x d n hn t) := by
  obtain ⟨p,rfl,rfl⟩ := (outgoingActualNative_left_right_iff x d n hn a t).mp he
  apply (outgoingActualNative_left_right_iff x d n hn _ _).mpr
  exact ⟨fullCylinderPositiveClock x d n hn p,
    (outgoingActualPositiveDeck_capLeg x d n hn p).symm,
    (outgoingActualPositiveDeck_tailLeg x d n hn p).symm⟩

private abbrev outgoingDeckQuot := collarQuotient (outgoingActualNativeOverlap x d n hn)
private abbrev outgoingDeckSum :=
  Sum.map (outgoingActualPositiveDeckInterior x d n) (outgoingActualPositiveDeckTail x d n hn)

private theorem outgoingActualPositiveDeck_respects
    (p q : nativeAuxCapInterior x d n ⊕ OriginalOutgoingNativeTail x d n)
    (h : outgoingDeckQuot x d n hn p = outgoingDeckQuot x d n hn q) :
    outgoingDeckQuot x d n hn (outgoingDeckSum x d n hn p) =
      outgoingDeckQuot x d n hn (outgoingDeckSum x d n hn q) := by
  rcases p with a|t <;> rcases q with b|s
  · have he := (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective h
    cases he
    rfl
  · exact outgoingActualPositiveDeck_mixed x d n hn a s h
  · exact (outgoingActualPositiveDeck_mixed x d n hn b t h.symm).symm
  · have he := (rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective h
    cases he
    rfl

def outgoingActualPositiveDeck :
    ActualOutgoingAuxiliaryNativeCap x d n hn → ActualOutgoingAuxiliaryNativeCap x d n hn :=
  fun z => outgoingDeckQuot x d n hn
    (outgoingDeckSum x d n hn ((collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) z).choose))

theorem outgoingActualPositiveDeck_on_sum
    (p : nativeAuxCapInterior x d n ⊕ OriginalOutgoingNativeTail x d n) :
    outgoingActualPositiveDeck x d n hn (outgoingDeckQuot x d n hn p) =
      outgoingDeckQuot x d n hn (outgoingDeckSum x d n hn p) :=
  outgoingActualPositiveDeck_respects x d n hn _ _
    (collarQuotient_surjective (outgoingActualNativeOverlap x d n hn)
      (outgoingDeckQuot x d n hn p)).choose_spec

theorem outgoingActualPositiveDeck_on_left (a : nativeAuxCapInterior x d n) :
    outgoingActualPositiveDeck x d n hn (leftInclusion (outgoingActualNativeOverlap x d n hn) a) =
      leftInclusion (outgoingActualNativeOverlap x d n hn)
        (outgoingActualPositiveDeckInterior x d n a) :=
  outgoingActualPositiveDeck_on_sum x d n hn (.inl a)

theorem outgoingActualPositiveDeck_on_tail (t : OriginalOutgoingNativeTail x d n) :
    outgoingActualPositiveDeck x d n hn (rightInclusion (outgoingActualNativeOverlap x d n hn) t) =
      rightInclusion (outgoingActualNativeOverlap x d n hn)
        (outgoingActualPositiveDeckTail x d n hn t) :=
  outgoingActualPositiveDeck_on_sum x d n hn (.inr t)

theorem outgoingActualPositiveDeck_continuous :
    Continuous (outgoingActualPositiveDeck x d n hn) := by
  let hq := collarQuotient_isQuotientMap (outgoingActualNativeOverlap x d n hn)
  apply hq.continuous_iff.mpr
  change Continuous (outgoingActualPositiveDeck x d n hn ∘ outgoingDeckQuot x d n hn)
  have he : outgoingActualPositiveDeck x d n hn ∘ outgoingDeckQuot x d n hn =
      outgoingDeckQuot x d n hn ∘ outgoingDeckSum x d n hn :=
    funext (outgoingActualPositiveDeck_on_sum x d n hn)
  rw [he]
  exact hq.continuous.comp
    (Continuous.sumMap (outgoingActualPositiveDeckInterior_continuous x d n hn)
      (outgoingActualPositiveDeckTail x d n hn).continuous)

private theorem outgoingActualPositiveDeck_coreInterior_iff (a : CapFilledCarrier x d n) :
    capFilledPositiveDeck x d n a ∈ nativeAuxCapInterior x d n ↔
      a ∈ nativeAuxCapInterior x d n := by
  change (capBranchedProjection x d n (capFilledPositiveDeck x d n a)).val ∈ capAttachmentBall x d ↔
    (capBranchedProjection x d n a).val ∈ capAttachmentBall x d
  rw [actualFullCapPositiveDeck_projection]

theorem outgoingActualPositiveDeck_on_closedCore (a : CapFilledCarrier x d n) :
    outgoingActualPositiveDeck x d n hn (actualOutgoingNativeClosedCoreMap x d n hn a) =
      actualOutgoingNativeClosedCoreMap x d n hn (capFilledPositiveDeck x d n a) := by
  classical
  by_cases hi : a ∈ nativeAuxCapInterior x d n
  · have hd := (outgoingActualPositiveDeck_coreInterior_iff x d n a).mpr hi
    unfold actualOutgoingNativeClosedCoreMap
    rw [dif_pos hi,dif_pos hd,outgoingActualPositiveDeck_on_left]
    rfl
  · have hd : capFilledPositiveDeck x d n a ∉ nativeAuxCapInterior x d n :=
      fun h => hi ((outgoingActualPositiveDeck_coreInterior_iff x d n a).mp h)
    unfold actualOutgoingNativeClosedCoreMap
    rw [dif_neg hi,dif_neg hd,outgoingActualPositiveDeck_on_tail]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (capBranchedProjection x d n a).val =
          (capBranchedProjection x d n (capFilledPositiveDeck x d n a)).val
        rw [actualFullCapPositiveDeck_projection]
    · rfl

theorem outgoingActualPositiveDeckTail_iterate_values (k : ℕ) (t : OriginalOutgoingNativeTail x d n) :
    ((outgoingActualPositiveDeckTail x d n hn)^[k] t).1 =
      (originalFullBoundaryDeck x d n hn)^[k] t.1 ∧
    ((outgoingActualPositiveDeckTail x d n hn)^[k] t).2=t.2 := by
  constructor
  · exact (show Function.Semiconj (fun a : OriginalOutgoingNativeTail x d n => a.1)
        (outgoingActualPositiveDeckTail x d n hn) (originalFullBoundaryDeck x d n hn)
      from fun _=>rfl).iterate_right k t
  · simpa using (show Function.Semiconj (fun a : OriginalOutgoingNativeTail x d n => a.2)
        (outgoingActualPositiveDeckTail x d n hn) id
      from fun _=>rfl).iterate_right k t

theorem outgoingActualPositiveDeck_iterate_period
    (z : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    Function.IsPeriodicPt (outgoingActualPositiveDeck x d n hn) n z := by
  have lh (a : nativeAuxCapInterior x d n) :
      (outgoingActualPositiveDeckInterior x d n)^[n] a = a := by
    apply Subtype.ext
    exact ((show Function.Semiconj (fun u : nativeAuxCapInterior x d n => u.val)
        (outgoingActualPositiveDeckInterior x d n) (capFilledPositiveDeck x d n)
      from fun _=>rfl).iterate_right n a).trans
        (capFilledPositiveDeck_iterate_period x d n a.val)
  have ry (y : originalFullBoundary x d n) :
      (originalFullBoundaryDeck x d n hn)^[n] y = y := by
    apply Subtype.ext
    apply Prod.ext
    · exact ((show Function.Semiconj (fun q : originalFullBoundary x d n => q.val.1)
          (originalFullBoundaryDeck x d n hn) (capFilledPositiveDeck x d n)
        from fun _=>rfl).iterate_right n y).trans
          (capFilledPositiveDeck_iterate_period x d n y.val.1)
    · simpa using (show Function.Semiconj (fun q : originalFullBoundary x d n => q.val.2)
          (originalFullBoundaryDeck x d n hn) id
        from fun _=>rfl).iterate_right n y
  have rt (t : OriginalOutgoingNativeTail x d n) :
      (outgoingActualPositiveDeckTail x d n hn)^[n] t = t := by
    obtain ⟨h₁,h₂⟩ := outgoingActualPositiveDeckTail_iterate_values x d n hn n t
    exact Prod.ext (h₁.trans (ry t.1)) h₂
  obtain ⟨p,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) z
  rcases p with a|t
  · change (outgoingActualPositiveDeck x d n hn)^[n]
      (leftInclusion (outgoingActualNativeOverlap x d n hn) a) = _
    have e := (show Function.Semiconj (leftInclusion (outgoingActualNativeOverlap x d n hn))
        (outgoingActualPositiveDeckInterior x d n) (outgoingActualPositiveDeck x d n hn)
      from fun u => (outgoingActualPositiveDeck_on_left x d n hn u).symm).iterate_right n a
    exact e.symm.trans (congrArg (leftInclusion (outgoingActualNativeOverlap x d n hn)) (lh a))
  · change (outgoingActualPositiveDeck x d n hn)^[n]
      (rightInclusion (outgoingActualNativeOverlap x d n hn) t) = _
    have e := (show Function.Semiconj (rightInclusion (outgoingActualNativeOverlap x d n hn))
        (outgoingActualPositiveDeckTail x d n hn) (outgoingActualPositiveDeck x d n hn)
      from fun u => (outgoingActualPositiveDeck_on_tail x d n hn u).symm).iterate_right n t
    exact e.symm.trans (congrArg (rightInclusion (outgoingActualNativeOverlap x d n hn)) (rt t))

def outgoingActualPositiveDeckHomeomorph :
    ActualOutgoingAuxiliaryNativeCap x d n hn ≃ₜ ActualOutgoingAuxiliaryNativeCap x d n hn where
  toFun := outgoingActualPositiveDeck x d n hn
  invFun := (outgoingActualPositiveDeck x d n hn)^[n-1]
  left_inv z := by
    have hs : (n-1).succ = n := by omega
    let f := outgoingActualPositiveDeck x d n hn
    change f^[n-1] (f z) = z
    calc
      f^[n-1] (f z) = f^[(n-1).succ] z := (Function.iterate_succ_apply f (n-1) z).symm
      _ = z := by
        rw [hs]
        exact outgoingActualPositiveDeck_iterate_period x d n hn z
  right_inv z := by
    have hs : (n-1).succ = n := by omega
    let f := outgoingActualPositiveDeck x d n hn
    change f (f^[n-1] z) = z
    calc
      f (f^[n-1] z) = f^[(n-1).succ] z := (Function.iterate_succ_apply' f (n-1) z).symm
      _ = z := by
        rw [hs]
        exact outgoingActualPositiveDeck_iterate_period x d n hn z
  continuous_toFun := outgoingActualPositiveDeck_continuous x d n hn
  continuous_invFun := (outgoingActualPositiveDeck_continuous x d n hn).iterate _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeckInterior
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeckInterior_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeckTail
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeckTail_time
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeck_capLeg
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeck_tailLeg
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeck
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeck_on_sum
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeck_on_left
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeck_on_tail
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeck_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeck_on_closedCore
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeckTail_iterate_values
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeck_iterate_period
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualPositiveDeckHomeomorph

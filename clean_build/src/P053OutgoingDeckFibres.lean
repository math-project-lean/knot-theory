import P053IncomingDeckFibres

/-! The actual outgoing attached cap has exactly the original finite deck
fibres across its cap/tail overlap, including the zero seam and filled axis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Function Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient
open Geometry Geometry.GG25Canonical Geometry.GG41Original
open GG40OutgoingAuxiliary P037OriginalFlat P037ActualNative GG39bActualDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceOpenCollarGluing SourceCapFullDiskTransition
open SourceActualCapPositiveDeck SourceCapFilledDeckPeriod

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem outgoingNegativeRight_isLeft (t : OriginalOutgoingNativeTail x d n)
    (ht : t.2.val < 0) :
    ∃ a : nativeAuxCapInterior x d n,
      leftInclusion (outgoingActualNativeOverlap x d n hn) a =
        rightInclusion (outgoingActualNativeOverlap x d n hn) t := by
  have hm : t ∈ range (outgoingActualNativeTailLeg x d n) := by
    rw [outgoingActualNativeTailLeg_range]
    exact ht
  obtain ⟨p,hp⟩ := hm
  exact ⟨outgoingOriginalBoundaryToNativeCap x d n hn p,
    (outgoingActualNative_left_right_iff x d n hn _ _).mpr ⟨p,rfl,hp⟩⟩

theorem outgoingLeft_fibre (a b : nativeAuxCapInterior x d n)
    (h : outgoingNativeToPhysical x d n hn
        (leftInclusion (outgoingActualNativeOverlap x d n hn) a) =
      outgoingNativeToPhysical x d n hn
        (leftInclusion (outgoingActualNativeOverlap x d n hn) b)) :
    ∃ k : ZMod n, (actualOutgoingAuxiliaryAction x d n hn).act k
        (leftInclusion (outgoingActualNativeOverlap x d n hn) a) =
      leftInclusion (outgoingActualNativeOverlap x d n hn) b := by
  rw [outgoingNativeToPhysical_on_left, outgoingNativeToPhysical_on_left] at h
  have he := (leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).injective h
  have heval : (outgoingNativeInteriorToPhysical x d n b).val =
      (outgoingNativeInteriorToPhysical x d n a).val := congrArg Subtype.val he.symm
  have hb : capBranchedProjection x d n b.val = capBranchedProjection x d n a.val := by
    apply Subtype.ext
    exact heval
  obtain ⟨k,hk⟩ := P026GG28CapAssociated.outgoingAction_fibre x d n hn a.val b.val hb
  refine ⟨k, ?_⟩
  rw [actualOutgoingAuxiliaryAction_left]
  apply congrArg (leftInclusion (outgoingActualNativeOverlap x d n hn))
  apply Subtype.ext
  exact ((show Semiconj (Subtype.val : nativeAuxCapInterior x d n → CapFilledCarrier x d n)
    (outgoingActualPositiveDeckInterior x d n) (capFilledPositiveDeck x d n)
    from fun _ => rfl).iterate_right k.val a).trans hk

theorem outgoingTail_fibre (t s : OriginalOutgoingNativeTail x d n)
    (h : outgoingNativeToPhysical x d n hn
        (rightInclusion (outgoingActualNativeOverlap x d n hn) t) =
      outgoingNativeToPhysical x d n hn
        (rightInclusion (outgoingActualNativeOverlap x d n hn) s)) :
    ∃ k : ZMod n, (actualOutgoingAuxiliaryAction x d n hn).act k
        (rightInclusion (outgoingActualNativeOverlap x d n hn) t) =
      rightInclusion (outgoingActualNativeOverlap x d n hn) s := by
  rw [outgoingNativeToPhysical_on_tail, outgoingNativeToPhysical_on_tail] at h
  have he := (rightInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).injective h
  have hbase : GG39bBoundaryDescent.outgoingProjection x d n t.1 =
      GG39bBoundaryDescent.outgoingProjection x d n s.1 := congrArg Prod.fst he
  have htime0 := congrArg (fun z : UnitS3 × outwardClockDomain x d => z.2) he
  have htime : t.2 = s.2 := htime0
  obtain ⟨j,hj⟩ := GG39bBoundaryDescent.outgoingProjection_fibre x d n hn s.1 t.1 hbase.symm
  have ht : (outgoingActualPositiveDeckTail x d n hn)^[j] t = s := by
    apply Prod.ext
    · exact ((show Semiconj (Prod.fst : OriginalOutgoingNativeTail x d n → OutgoingBoundary x d n)
        (outgoingActualPositiveDeckTail x d n hn) (outgoingPositive x d n hn)
        from fun _ => rfl).iterate_right j t).trans hj
    · have hc := (show Semiconj (Prod.snd : OriginalOutgoingNativeTail x d n → _)
        (outgoingActualPositiveDeckTail x d n hn) id from fun _ => rfl).iterate_right j t
      have hc' : ((outgoingActualPositiveDeckTail x d n hn)^[j] t).2 = t.2 := by simpa using hc
      exact hc'.trans htime
  refine ⟨(j : ZMod n), ?_⟩
  rw [actualOutgoingAuxiliaryAction_natCast]
  exact ((show Semiconj (rightInclusion (outgoingActualNativeOverlap x d n hn))
    (outgoingActualPositiveDeckTail x d n hn) (outgoingActualPositiveDeck x d n hn)
    from fun p => (outgoingActualPositiveDeck_on_tail x d n hn p).symm).iterate_right j t).symm.trans
      (congrArg (rightInclusion (outgoingActualNativeOverlap x d n hn)) ht)

theorem outgoingCap_fibre (p q : ActualOutgoingAuxiliaryNativeCap x d n hn)
    (h : outgoingNativeToPhysical x d n hn p = outgoingNativeToPhysical x d n hn q) :
    ∃ k : ZMod n, (actualOutgoingAuxiliaryAction x d n hn).act k p = q := by
  obtain ⟨a,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) p
  obtain ⟨b,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) q
  rcases a with a | t <;> rcases b with b | s
  · exact outgoingLeft_fibre x d n hn a b h
  · have hphys := h
    change outgoingNativeToPhysical x d n hn (leftInclusion (outgoingActualNativeOverlap x d n hn) a) =
      outgoingNativeToPhysical x d n hn (rightInclusion (outgoingActualNativeOverlap x d n hn) s) at hphys
    rw [outgoingNativeToPhysical_on_left, outgoingNativeToPhysical_on_tail] at hphys
    have hs : s.2.val < 0 := by
      by_contra hs
      exact outgoingAuxiliary_true_outward_not_cap x d _ _ (le_of_not_gt hs) hphys
    obtain ⟨b,hb⟩ := outgoingNegativeRight_isLeft x d n hn s hs
    obtain ⟨k,hk⟩ := outgoingLeft_fibre x d n hn a b
      (h.trans (congrArg (outgoingNativeToPhysical x d n hn) hb.symm))
    exact ⟨k,hk.trans hb⟩
  · have hphys := h.symm
    change outgoingNativeToPhysical x d n hn (leftInclusion (outgoingActualNativeOverlap x d n hn) b) =
      outgoingNativeToPhysical x d n hn (rightInclusion (outgoingActualNativeOverlap x d n hn) t) at hphys
    rw [outgoingNativeToPhysical_on_left, outgoingNativeToPhysical_on_tail] at hphys
    have ht : t.2.val < 0 := by
      by_contra ht
      exact outgoingAuxiliary_true_outward_not_cap x d _ _ (le_of_not_gt ht) hphys
    obtain ⟨a,ha⟩ := outgoingNegativeRight_isLeft x d n hn t ht
    obtain ⟨k,hk⟩ := outgoingLeft_fibre x d n hn a b
      ((congrArg (outgoingNativeToPhysical x d n hn) ha).trans h)
    exact ⟨k,(congrArg ((actualOutgoingAuxiliaryAction x d n hn).act k) ha.symm).trans hk⟩
  · exact outgoingTail_fibre x d n hn t s h

variable [NeZero n]
theorem outgoingCylinder_fibre (p q : OutgoingCylinder x d n)
    (h : Prod.map (GG39bBoundaryDescent.outgoingProjection x d n) (id : ℝ → ℝ) p =
      Prod.map (GG39bBoundaryDescent.outgoingProjection x d n) (id : ℝ → ℝ) q) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ∃ k : ZMod n, outgoingCylinderFiniteDiffeomorph x d n hn k p = q := by
  letI := outgoingBoundaryChartedSpace x d n hn
  have hbase := congrArg Prod.fst h
  have htime0 := congrArg (fun z : UnitS3 × ℝ => z.2) h
  have htime : p.2 = q.2 := htime0
  obtain ⟨j,hj⟩ := GG39bBoundaryDescent.outgoingProjection_fibre x d n hn q.1 p.1 hbase.symm
  refine ⟨(j : ZMod n), ?_⟩
  change nativeFiniteDeck (outgoingCylinderPositive x d n hn) (j : ZMod n) p = q
  rw [finiteDeck_natCast _ (outgoingCylinderPositive_period x d n hn)]
  apply Prod.ext
  · exact ((show Semiconj (Prod.fst : OutgoingCylinder x d n → OutgoingBoundary x d n)
      (outgoingCylinderPositive x d n hn) (outgoingPositive x d n hn)
      from fun _ => rfl).iterate_right j p).trans hj
  · have ht := (show Semiconj (Prod.snd : OutgoingCylinder x d n → ℝ)
      (outgoingCylinderPositive x d n hn) id from fun _ => rfl).iterate_right j p
    have ht' : ((outgoingCylinderPositive x d n hn)^[j] p).2 = p.2 := by simpa using ht
    exact ht'.trans htime

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient.outgoingCap_fibre
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053AuxiliaryQuotient.outgoingCylinder_fibre

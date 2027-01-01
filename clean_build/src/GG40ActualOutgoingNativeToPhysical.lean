import GG40ActualOutgoingOriginalCyclicAction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
open Set Function Filter Topology Metric
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG25Axis Geometry.GG14 Geometry.GG16 Geometry.GG24Overlap
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open SourceCapBranchedTopology SourceCapFilledHausdorff SourceCapFilledCompact SourceCapProjectionMatchingNeighborhood
open SourceCapFullDiskTransition SourceActualCapPositiveDeck SourceCapFilledDeckPeriod SourceActualCapCyclicCover
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open P012Original

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def outgoingNativeInteriorToPhysical (a : nativeAuxCapInterior x d n) : capAttachmentBall x d :=
  ⟨(capBranchedProjection x d n a.val).val,a.property⟩

theorem outgoingNativeInteriorToPhysical_continuous :
    Continuous (outgoingNativeInteriorToPhysical x d n) :=
  (continuous_subtype_val.comp ((capBranchedProjection_continuous x d n).comp continuous_subtype_val)).subtype_mk _

theorem outgoingNativeInteriorToPhysical_surjective :
    Surjective (outgoingNativeInteriorToPhysical x d n) := by
  intro p
  have h : ‖p.val‖ < 1 := mem_ball_zero_iff.mp p.property
  let q : ClosedBall4 := ⟨p.val,by
    simpa only [Metric.mem_closedBall,dist_zero_right] using h.le⟩
  obtain ⟨a,ha⟩ := capBranchedProjection_surjective x d n q
  have hpa : (capBranchedProjection x d n a).val = p.val := congrArg Subtype.val ha
  have hm : a ∈ nativeAuxCapInterior x d n := by
    change (capBranchedProjection x d n a).val ∈ capAttachmentBall x d
    rw [hpa]
    exact p.property
  exact ⟨⟨a,hm⟩,Subtype.ext hpa⟩

def outgoingNativeTailToPhysical (t : OriginalOutgoingNativeTail x d n) :
    OriginalOutgoingExtendedProduct x d :=
  (t.1.val.2,t.2)

theorem outgoingNativeTailToPhysical_continuous :
    Continuous (outgoingNativeTailToPhysical x d n) :=
  (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd

theorem outgoingNativeTailToPhysical_surjective :
    Surjective (outgoingNativeTailToPhysical x d n) := by
  intro t
  obtain ⟨a,ha⟩ := capBranchedProjection_surjective x d n (sphereBall t.1)
  exact ⟨(⟨(a,t.1),congrArg Subtype.val ha⟩,t.2),rfl⟩

private theorem outgoingNativeToPhysical_overlap (p : boundaryCylinder x d n) :
    leftInclusion (outgoingAuxiliaryOverlap x d)
      (outgoingNativeInteriorToPhysical x d n (outgoingOriginalBoundaryToNativeCap x d n hn p)) =
    rightInclusion (outgoingAuxiliaryOverlap x d)
      (outgoingNativeTailToPhysical x d n (outgoingActualNativeTailLeg x d n p)) := by
  let z := actualFullCollarHomeomorph x d n hn p
  change leftInclusion (outgoingAuxiliaryOverlap x d) (nativeCapProjection x d z) =
    rightInclusion (outgoingAuxiliaryOverlap x d) (outgoingProductLeg x d z.val.1)
  exact actual_native_overlap_glues x d z

private abbrev nativeSourceQuotient := collarQuotient (outgoingActualNativeOverlap x d n hn)
private abbrev physicalTargetQuotient := collarQuotient (outgoingAuxiliaryOverlap x d)
private abbrev physicalRepresentatives :=
  Sum.map (outgoingNativeInteriorToPhysical x d n) (outgoingNativeTailToPhysical x d n)

private theorem outgoingNativeToPhysical_wellDefined
    (u v : nativeAuxCapInterior x d n ⊕ OriginalOutgoingNativeTail x d n)
    (h : nativeSourceQuotient x d n hn u = nativeSourceQuotient x d n hn v) :
    physicalTargetQuotient x d (physicalRepresentatives x d n u) =
      physicalTargetQuotient x d (physicalRepresentatives x d n v) := by
  rcases u with a|t <;> rcases v with b|s
  · have e := (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective h
    cases e
    rfl
  · obtain ⟨p,rfl,rfl⟩ := (outgoingActualNative_left_right_iff x d n hn a s).mp h
    exact outgoingNativeToPhysical_overlap x d n hn p
  · obtain ⟨p,rfl,rfl⟩ := (outgoingActualNative_left_right_iff x d n hn b t).mp h.symm
    exact (outgoingNativeToPhysical_overlap x d n hn p).symm
  · have e := (rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective h
    cases e
    rfl

def outgoingNativeToPhysical :
    ActualOutgoingAuxiliaryNativeCap x d n hn → ActualOutgoingAuxiliaryPhysicalCap x d :=
  fun z => physicalTargetQuotient x d
    (physicalRepresentatives x d n ((collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) z).choose))

theorem outgoingNativeToPhysical_on_sum
    (u : nativeAuxCapInterior x d n ⊕ OriginalOutgoingNativeTail x d n) :
    outgoingNativeToPhysical x d n hn (nativeSourceQuotient x d n hn u) =
      physicalTargetQuotient x d (physicalRepresentatives x d n u) :=
  outgoingNativeToPhysical_wellDefined x d n hn _ _
    (collarQuotient_surjective (outgoingActualNativeOverlap x d n hn)
      (nativeSourceQuotient x d n hn u)).choose_spec

theorem outgoingNativeToPhysical_on_left (a : nativeAuxCapInterior x d n) :
    outgoingNativeToPhysical x d n hn (leftInclusion (outgoingActualNativeOverlap x d n hn) a) =
      leftInclusion (outgoingAuxiliaryOverlap x d) (outgoingNativeInteriorToPhysical x d n a) :=
  outgoingNativeToPhysical_on_sum x d n hn (.inl a)

theorem outgoingNativeToPhysical_on_tail (t : OriginalOutgoingNativeTail x d n) :
    outgoingNativeToPhysical x d n hn (rightInclusion (outgoingActualNativeOverlap x d n hn) t) =
      rightInclusion (outgoingAuxiliaryOverlap x d) (outgoingNativeTailToPhysical x d n t) :=
  outgoingNativeToPhysical_on_sum x d n hn (.inr t)

theorem outgoingNativeToPhysical_continuous :
    Continuous (outgoingNativeToPhysical x d n hn) := by
  let hq := collarQuotient_isQuotientMap (outgoingActualNativeOverlap x d n hn)
  apply hq.continuous_iff.mpr
  change Continuous (outgoingNativeToPhysical x d n hn ∘ nativeSourceQuotient x d n hn)
  have he : outgoingNativeToPhysical x d n hn ∘ nativeSourceQuotient x d n hn =
      physicalTargetQuotient x d ∘ physicalRepresentatives x d n :=
    funext (outgoingNativeToPhysical_on_sum x d n hn)
  rw [he]
  exact (collarQuotient_isQuotientMap (outgoingAuxiliaryOverlap x d)).continuous.comp
    (Continuous.sumMap (outgoingNativeInteriorToPhysical_continuous x d n)
      (outgoingNativeTailToPhysical_continuous x d n))

theorem outgoingNativeToPhysical_surjective :
    Surjective (outgoingNativeToPhysical x d n hn) := by
  intro u
  obtain ⟨t,rfl⟩ := collarQuotient_surjective (outgoingAuxiliaryOverlap x d) u
  rcases t with a|s
  · obtain ⟨b,hb⟩ := outgoingNativeInteriorToPhysical_surjective x d n a
    refine ⟨leftInclusion (outgoingActualNativeOverlap x d n hn) b,?_⟩
    rw [outgoingNativeToPhysical_on_left,hb] <;> rfl
  · obtain ⟨t,ht⟩ := outgoingNativeTailToPhysical_surjective x d n s
    refine ⟨rightInclusion (outgoingActualNativeOverlap x d n hn) t,?_⟩
    rw [outgoingNativeToPhysical_on_tail,ht] <;> rfl

theorem outgoingNativeToPhysical_positiveDeck (z : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    outgoingNativeToPhysical x d n hn (outgoingActualPositiveDeck x d n hn z) =
      outgoingNativeToPhysical x d n hn z := by
  obtain ⟨r,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) z
  rcases r with a|t
  · let LN := leftInclusion (outgoingActualNativeOverlap x d n hn)
    let L := leftInclusion (outgoingAuxiliaryOverlap x d)
    let P := outgoingNativeToPhysical x d n hn
    let b := outgoingActualPositiveDeckInterior x d n a
    change P (outgoingActualPositiveDeck x d n hn (LN a)) = P (LN a)
    have e : outgoingNativeInteriorToPhysical x d n b = outgoingNativeInteriorToPhysical x d n a := by
      apply Subtype.ext
      change (capBranchedProjection x d n (capFilledPositiveDeck x d n a.val)).val =
        (capBranchedProjection x d n a.val).val
      exact congrArg (fun q : ClosedBall4 => q.val) (actualFullCapPositiveDeck_projection x d n a.val)
    calc
      _ = P (LN b) := congrArg P (outgoingActualPositiveDeck_on_left x d n hn a)
      _ = L (outgoingNativeInteriorToPhysical x d n b) := outgoingNativeToPhysical_on_left x d n hn b
      _ = L (outgoingNativeInteriorToPhysical x d n a) := congrArg L e
      _ = _ := (outgoingNativeToPhysical_on_left x d n hn a).symm
  · let RN := rightInclusion (outgoingActualNativeOverlap x d n hn)
    let R := rightInclusion (outgoingAuxiliaryOverlap x d)
    let P := outgoingNativeToPhysical x d n hn
    let u := outgoingActualPositiveDeckTail x d n hn t
    change P (outgoingActualPositiveDeck x d n hn (RN t)) = P (RN t)
    have e : outgoingNativeTailToPhysical x d n u = outgoingNativeTailToPhysical x d n t := rfl
    calc
      _ = P (RN u) := congrArg P (outgoingActualPositiveDeck_on_tail x d n hn t)
      _ = R (outgoingNativeTailToPhysical x d n u) := outgoingNativeToPhysical_on_tail x d n hn u
      _ = R (outgoingNativeTailToPhysical x d n t) := congrArg R e
      _ = _ := (outgoingNativeToPhysical_on_tail x d n hn t).symm

theorem outgoingNativeToPhysical_cyclicAction (k : ZMod n) (z : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    outgoingNativeToPhysical x d n hn ((actualOutgoingAuxiliaryAction x d n hn).act k z) =
       outgoingNativeToPhysical x d n hn z := by
  change outgoingNativeToPhysical x d n hn ((outgoingActualPositiveDeck x d n hn)^[k.val] z) = _
  have he : Function.Semiconj (outgoingNativeToPhysical x d n hn)
      (outgoingActualPositiveDeck x d n hn) id := outgoingNativeToPhysical_positiveDeck x d n hn
  simpa using he.iterate_right k.val z

section ActualP012NativePhysicalCall
universe u
variable {x d n}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} [NeZero n]
  {hS : S.GeometryConditions} {hAb : AbelianBoundary S}
  {hPositive : PositiveNormalConvention S} {anchor : Circle}
  {D20 : GG20Data x d S anchor}
  {T : TruePhysicalFrameChart x d S hS hAb anchor}
  {g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ} {β : ℝ}
  (Q : SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β)
  (q₀ : axisBox T.a Q.radius)

theorem actualP012_outgoing_nativeToPhysical (w : GC03.Coord 4)
    (hw : w ∈ Q.nativeSeamTarget q₀) :
    let h : 0<n := NeZero.pos n
    let z := Q.window.L (boxIncl Q.leWindow (Q.nativeSeamCapCoordinate q₀ w))
    let u' := outgoingActualNativeTailLeg x d n ((actualFullCollarHomeomorph x d n h).symm z)
    (Q.nativeSeamChart q₀ w = z.val.2) ∧
    outgoingNativeToPhysical x d n h (leftInclusion (outgoingActualNativeOverlap x d n h)
      (outgoingActualNativeCapLeg x d n z)) =
      leftInclusion (outgoingAuxiliaryOverlap x d) (nativeCapProjection x d z) ∧
    outgoingNativeToPhysical x d n h (rightInclusion (outgoingActualNativeOverlap x d n h) u') =
      rightInclusion (outgoingAuxiliaryOverlap x d) (outgoingProductLeg x d z.val.1) ∧
    actualAttachedTime d.disk (originalCollarAmbient x d S.completion true z.val.1) =
      2 - (outgoingProductLeg x d z.val.1).2.val := by
  dsimp only
  obtain ⟨hnative,hglue⟩ := actualP012_outgoing_GLUE_native Q q₀ w hw
  obtain ⟨hchart,hphysical,htime⟩ := actualP012_outgoing_auxiliary_overlap Q q₀ w hw
  refine ⟨hchart,?_,?_,htime⟩
  · exact outgoingNativeToPhysical_on_left x d n (NeZero.pos n) _
  · rw [← hglue,outgoingNativeToPhysical_on_left]
    exact hphysical

end ActualP012NativePhysicalCall
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary

set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeInteriorToPhysical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeInteriorToPhysical_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeInteriorToPhysical_surjective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeTailToPhysical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeTailToPhysical_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeTailToPhysical_surjective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeToPhysical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeToPhysical_on_sum
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeToPhysical_on_left
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeToPhysical_on_tail
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeToPhysical_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeToPhysical_surjective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeToPhysical_positiveDeck
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeToPhysical_cyclicAction
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualP012_outgoing_nativeToPhysical

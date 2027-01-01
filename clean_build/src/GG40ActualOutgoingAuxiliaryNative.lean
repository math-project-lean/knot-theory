import GG40ActualOutgoingAuxiliaryCarrier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG25Axis Geometry.GG14 Geometry.GG16 Geometry.GG24Overlap
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open SourceCapBranchedTopology SourceCapFilledHausdorff SourceCapProjectionMatchingNeighborhood
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open P012Original

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)

def nativeAuxCapProj (a : CapFilledCarrier x d n) : E4 :=
  (capBranchedProjection x d n a).val

theorem nativeAuxCapProj_continuous : Continuous (nativeAuxCapProj x d n) :=
  continuous_subtype_val.comp (capBranchedProjection_continuous x d n)

/-- Precisely the open original cap interior, not a chosen substitute cover. -/
def nativeAuxCapInterior : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨(nativeAuxCapProj x d n) ⁻¹' (capAttachmentBall x d),
    (capAttachmentBall x d).isOpen.preimage (nativeAuxCapProj_continuous x d n)⟩

def outgoingAmbientCapCollar (p : OriginalOutgoingCollarParam x d) : E4 :=
  (capAttachmentCapPoint x d p).val

theorem outgoingAmbientCapCollar_isOpenEmbedding :
    IsOpenEmbedding (outgoingAmbientCapCollar x d) :=
  (capAttachmentBall x d).isOpen.isOpenEmbedding_subtypeVal.comp
    (capAttachmentCapPoint_isOpenEmbedding x d)

/-- The true open seam image inside the full original cap. -/
def outgoingNativeSeamImage : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨(nativeAuxCapProj x d n) ⁻¹' range (outgoingAmbientCapCollar x d),
    (outgoingAmbientCapCollar_isOpenEmbedding x d).isOpen_range.preimage
      (nativeAuxCapProj_continuous x d n)⟩

private def actualOutCapCollarPartial :
    OpenPartialHomeomorph (OriginalOutgoingCollarParam x d) E4 := by
  letI : Nonempty (OriginalOutgoingCollarParam x d) := ⟨capAttachmentAnchor x d⟩
  exact (outgoingAmbientCapCollar_isOpenEmbedding x d).toOpenPartialHomeomorph
    (outgoingAmbientCapCollar x d)

private theorem actualOutCapCollarPartial_target :
    (actualOutCapCollarPartial x d).target = range (outgoingAmbientCapCollar x d) := by
  simp only [actualOutCapCollarPartial,IsOpenEmbedding.toOpenPartialHomeomorph_target]

private theorem actualOutCapCollarPartial_left
    (p : OriginalOutgoingCollarParam x d) :
    (actualOutCapCollarPartial x d).symm (outgoingAmbientCapCollar x d p) = p := by
  letI : Nonempty (OriginalOutgoingCollarParam x d) := ⟨capAttachmentAnchor x d⟩
  change ((outgoingAmbientCapCollar_isOpenEmbedding x d).toOpenPartialHomeomorph
    (outgoingAmbientCapCollar x d)).symm (outgoingAmbientCapCollar x d p) = p
  rw [(outgoingAmbientCapCollar_isOpenEmbedding x d).toOpenPartialHomeomorph_left_inv]

private theorem actualOutCapCollarPartial_right (a : outgoingNativeSeamImage x d n) :
    outgoingAmbientCapCollar x d
      ((actualOutCapCollarPartial x d).symm (nativeAuxCapProj x d n a.val)) =
      nativeAuxCapProj x d n a.val := by
  have hmem : nativeAuxCapProj x d n a.val ∈ (actualOutCapCollarPartial x d).target := by
    rw [actualOutCapCollarPartial_target]
    exact a.property
  exact (actualOutCapCollarPartial x d).right_inv hmem

/-- Project the literal original pullback to the literal open image;
the inverse uses the actual old open cap leg. -/
def outgoingActualSeamHomeomorph :
    ActualOutgoingFilledSeam x d n ≃ₜ outgoingNativeSeamImage x d n where
  toFun z := ⟨z.val.2,⟨z.val.1,z.property.symm⟩⟩
  invFun a :=
    ⟨((actualOutCapCollarPartial x d).symm (nativeAuxCapProj x d n a.val),a.val),
      (actualOutCapCollarPartial_right x d n a).symm⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change (actualOutCapCollarPartial x d).symm (nativeAuxCapProj x d n z.val.2) = z.val.1
      have h : nativeAuxCapProj x d n z.val.2 = outgoingAmbientCapCollar x d z.val.1 := z.property
      rw [h]
      exact actualOutCapCollarPartial_left x d z.val.1
    · rfl
  right_inv a := Subtype.ext rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have cp : Continuous (fun a : outgoingNativeSeamImage x d n => nativeAuxCapProj x d n a.val) :=
      (nativeAuxCapProj_continuous x d n).comp continuous_subtype_val
    have ct : Continuous (fun a : outgoingNativeSeamImage x d n =>
        (actualOutCapCollarPartial x d).symm (nativeAuxCapProj x d n a.val)) := by
      apply (actualOutCapCollarPartial x d).continuousOn_symm.comp_continuous cp
      intro a
      rw [actualOutCapCollarPartial_target]
      exact a.property
    exact (ct.prodMk continuous_subtype_val).subtype_mk _

def outgoingActualNativeCapLeg (z : ActualOutgoingFilledSeam x d n) :
    nativeAuxCapInterior x d n :=
  ⟨z.val.2,by
    change (capBranchedProjection x d n z.val.2).val ∈ capAttachmentBall x d
    rw [z.property]
    exact (capAttachmentCapPoint x d z.val.1).property⟩

theorem outgoingActualNativeCapLeg_isOpenEmbedding :
    IsOpenEmbedding (outgoingActualNativeCapLeg x d n) := by
  apply IsOpenEmbedding.of_comp (outgoingActualNativeCapLeg x d n)
    (nativeAuxCapInterior x d n).isOpen.isOpenEmbedding_subtypeVal
  exact (outgoingNativeSeamImage x d n).isOpen.isOpenEmbedding_subtypeVal.comp
    (outgoingActualSeamHomeomorph x d n).isOpenEmbedding

abbrev OriginalOutgoingNativeTail := originalFullBoundary x d n × outwardClockDomain x d

private def reflectNativeReal : ℝ ≃ₜ ℝ where
  toFun := fun t => -t
  invFun := fun t => -t
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

def outgoingActualNativeTailLeg (p : boundaryCylinder x d n) :
    OriginalOutgoingNativeTail x d n :=
  (p.1,⟨-p.2.val,neg_lt_neg p.2.property.2⟩)

theorem outgoingActualNativeTailLeg_isOpenEmbedding :
    IsOpenEmbedding (outgoingActualNativeTailLeg x d n) := by
  apply IsOpenEmbedding.of_comp (outgoingActualNativeTailLeg x d n)
    (IsOpenEmbedding.id.prodMap (outwardClockDomain x d).isOpen.isOpenEmbedding_subtypeVal)
  exact IsOpenEmbedding.id.prodMap
    (reflectNativeReal.isOpenEmbedding.comp (capAttachmentTimeOpen x d).isOpen.isOpenEmbedding_subtypeVal)

theorem outgoingActualNativeTailLeg_range :
    range (outgoingActualNativeTailLeg x d n) =
      {q : OriginalOutgoingNativeTail x d n | q.2.val < 0} := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    change -p.2.val < 0
    exact neg_lt_zero.mpr p.2.property.1
  · intro hq
    change q.2.val < 0 at hq
    have hb : -q.2.val < capAttachmentWidth x d := by
      have h := q.2.property
      change -capAttachmentWidth x d < q.2.val at h
      linarith
    refine ⟨(q.1,⟨-q.2.val,neg_pos.mpr hq,hb⟩),?_⟩
    exact Prod.ext rfl (Subtype.ext (neg_neg q.2.val))

theorem actualOriginalBoundaryCylinder_nonempty :
    Nonempty (boundaryCylinder x d n) := by
  let p := capAttachmentAnchor x d
  obtain ⟨a,ha⟩ := capBranchedProjection_surjective x d n (sphereBall p.1)
  exact ⟨(⟨(a,p.1),congrArg Subtype.val ha⟩,p.2)⟩

variable (hn : 0 < n)

def outgoingOriginalBoundaryToNativeCap (p : boundaryCylinder x d n) :
    nativeAuxCapInterior x d n :=
  outgoingActualNativeCapLeg x d n (actualFullCollarHomeomorph x d n hn p)

theorem outgoingOriginalBoundaryToNativeCap_isOpenEmbedding :
    IsOpenEmbedding (outgoingOriginalBoundaryToNativeCap x d n hn) :=
  (outgoingActualNativeCapLeg_isOpenEmbedding x d n).comp
    (actualFullCollarHomeomorph x d n hn).isOpenEmbedding

def outgoingActualNativeOverlap :
    OpenPartialHomeomorph (nativeAuxCapInterior x d n) (OriginalOutgoingNativeTail x d n) := by
  letI : Nonempty (boundaryCylinder x d n) := actualOriginalBoundaryCylinder_nonempty x d n
  exact ((outgoingOriginalBoundaryToNativeCap_isOpenEmbedding x d n hn).toOpenPartialHomeomorph
    (outgoingOriginalBoundaryToNativeCap x d n hn)).symm.trans
    ((outgoingActualNativeTailLeg_isOpenEmbedding x d n).toOpenPartialHomeomorph
      (outgoingActualNativeTailLeg x d n))

theorem outgoingActualNativeOverlap_source :
    (outgoingActualNativeOverlap x d n hn).source =
      range (outgoingOriginalBoundaryToNativeCap x d n hn) := by
  simp only [outgoingActualNativeOverlap,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ]

theorem outgoingActualNativeOverlap_apply (p : boundaryCylinder x d n) :
    outgoingActualNativeOverlap x d n hn (outgoingOriginalBoundaryToNativeCap x d n hn p) =
      outgoingActualNativeTailLeg x d n p := by
  letI : Nonempty (boundaryCylinder x d n) := actualOriginalBoundaryCylinder_nonempty x d n
  change outgoingActualNativeTailLeg x d n
    (((outgoingOriginalBoundaryToNativeCap_isOpenEmbedding x d n hn).toOpenPartialHomeomorph
      (outgoingOriginalBoundaryToNativeCap x d n hn)).symm
      (outgoingOriginalBoundaryToNativeCap x d n hn p)) = _
  rw [(outgoingOriginalBoundaryToNativeCap_isOpenEmbedding x d n hn).toOpenPartialHomeomorph_left_inv]

abbrev ActualOutgoingAuxiliaryNativeCap := GluedCollar (outgoingActualNativeOverlap x d n hn)

theorem outgoingActualNative_left_right_iff (a : nativeAuxCapInterior x d n)
    (t : OriginalOutgoingNativeTail x d n) :
    leftInclusion (outgoingActualNativeOverlap x d n hn) a =
      rightInclusion (outgoingActualNativeOverlap x d n hn) t ↔
      ∃ p : boundaryCylinder x d n, outgoingOriginalBoundaryToNativeCap x d n hn p = a ∧
        outgoingActualNativeTailLeg x d n p = t := by
  rw [left_right_eq_iff,outgoingActualNativeOverlap_source]
  constructor
  · rintro ⟨⟨p,rfl⟩,hp⟩
    exact ⟨p,rfl,(outgoingActualNativeOverlap_apply x d n hn p).symm.trans hp⟩
  · rintro ⟨p,rfl,rfl⟩
    exact ⟨mem_range_self p,outgoingActualNativeOverlap_apply x d n hn p⟩

theorem outgoingActualNative_true_outward_not_cap (a : nativeAuxCapInterior x d n)
    (t : OriginalOutgoingNativeTail x d n) (ht : 0 ≤ t.2.val) :
    leftInclusion (outgoingActualNativeOverlap x d n hn) a ≠
      rightInclusion (outgoingActualNativeOverlap x d n hn) t := by
  intro e
  obtain ⟨p,_,h⟩ := (outgoingActualNative_left_right_iff x d n hn a t).mp e
  have hmem : t ∈ range (outgoingActualNativeTailLeg x d n) := ⟨p,h⟩
  rw [outgoingActualNativeTailLeg_range] at hmem
  exact (not_lt_of_ge ht) hmem

theorem outgoingOriginalNativeSeam_glues (z : ActualOutgoingFilledSeam x d n) :
    leftInclusion (outgoingActualNativeOverlap x d n hn) (outgoingActualNativeCapLeg x d n z) =
      rightInclusion (outgoingActualNativeOverlap x d n hn)
        (outgoingActualNativeTailLeg x d n ((actualFullCollarHomeomorph x d n hn).symm z)) := by
  apply (outgoingActualNative_left_right_iff x d n hn _ _).mpr
  refine ⟨(actualFullCollarHomeomorph x d n hn).symm z,?_,rfl⟩
  unfold outgoingOriginalBoundaryToNativeCap
  rw [Homeomorph.apply_symm_apply]

section P012ActualNativeCall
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

/-- The exact accepted P012 full selected native chart reaches the actual
new outgoing native quotient on both literal legs, including the axis. -/
theorem actualP012_outgoing_GLUE_native (w : GC03.Coord 4)
    (hw : w ∈ Q.nativeSeamTarget q₀) :
    let z := Q.window.L (boxIncl Q.leWindow (Q.nativeSeamCapCoordinate q₀ w))
    (Q.nativeSeamChart q₀ w = (outgoingActualNativeCapLeg x d n z).val) ∧
    leftInclusion (outgoingActualNativeOverlap x d n (NeZero.pos n))
      (outgoingActualNativeCapLeg x d n z) =
    rightInclusion (outgoingActualNativeOverlap x d n (NeZero.pos n))
      (outgoingActualNativeTailLeg x d n ((actualFullCollarHomeomorph x d n (NeZero.pos n)).symm z)) := by
  dsimp only
  exact ⟨Q.native_seam_cap_coordinate_actual q₀ w hw,
    outgoingOriginalNativeSeam_glues x d n (NeZero.pos n) _⟩

end P012ActualNativeCall
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary

set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.nativeAuxCapProj
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.nativeAuxCapProj_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.nativeAuxCapInterior
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAmbientCapCollar
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAmbientCapCollar_isOpenEmbedding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingNativeSeamImage
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualSeamHomeomorph
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeCapLeg
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeCapLeg_isOpenEmbedding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.OriginalOutgoingNativeTail
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeTailLeg
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeTailLeg_isOpenEmbedding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeTailLeg_range
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOriginalBoundaryCylinder_nonempty
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingOriginalBoundaryToNativeCap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingOriginalBoundaryToNativeCap_isOpenEmbedding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeOverlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeOverlap_source
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNativeOverlap_apply
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNative_left_right_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingActualNative_true_outward_not_cap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingOriginalNativeSeam_glues
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualP012_outgoing_GLUE_native

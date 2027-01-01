import P037IncomingCapTopology

/-! The same actual incoming quotient with the tail shortened to the exact
selected uniform product width. The cap chart fills the discarded negative
collar. Every native point remains covered, including the axis and seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingShort
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG41 GG41Original GG41Product
open P037IncomingAuxiliary P037IncomingGeometry P037OpenPartial P037SmoothGluing P037NativeAtlas
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (β : ℝ) (hβ : 0 < β) (hβw : β ≤ capAttachmentWidth x d)

def shortTime : TopologicalSpace.Opens ℝ := ⟨Ioi (-β), isOpen_Ioi⟩
abbrev ShortTail := UnitS3 × shortTime β

include hβ in
private theorem shortTime_nonempty : Nonempty (shortTime β) :=
  ⟨⟨0,neg_lt_zero.mpr hβ⟩⟩
private theorem longTime_nonempty : Nonempty (outwardTime x d) :=
  ⟨⟨0,neg_lt_zero.mpr (capAttachmentWidth_pos x d)⟩⟩
include hβw in
private theorem time_subset : shortTime β ≤ outwardTime x d :=
  fun _ ht => lt_of_le_of_lt (neg_le_neg hβw) ht

def tailInclusion (q : ShortTail β) : ActualIncomingTail x d :=
  (q.1,⟨q.2.val,time_subset x d β hβw q.2.property⟩)

theorem tailInclusion_isOpenEmbedding : IsOpenEmbedding (tailInclusion x d β hβw) := by
  apply IsOpenEmbedding.of_comp (tailInclusion x d β hβw)
    (IsOpenEmbedding.id.prodMap (outwardTime x d).isOpen.isOpenEmbedding_subtypeVal)
  exact IsOpenEmbedding.id.prodMap (shortTime β).isOpen.isOpenEmbedding_subtypeVal

def tailInclusionDiffeomorph : PartialDiffeomorph SphereTimeModel SphereTimeModel
    (ShortTail β) (ActualIncomingTail x d) ∞ :=
  productBetweenOpens (M := UnitS3) (𝓡 3) (shortTime β) (outwardTime x d)
    (shortTime_nonempty β hβ) (longTime_nonempty x d)

include hβw in
theorem tailInclusionDiffeomorph_source :
    (tailInclusionDiffeomorph x d β hβ).source = univ :=
  productBetweenOpens_source _ _ _ _ _ (time_subset x d β hβw)

theorem tailInclusionDiffeomorph_value (q : ShortTail β) :
    tailInclusionDiffeomorph x d β hβ q = tailInclusion x d β hβw q :=
  productBetweenOpens_value _ _ _ _ _ (time_subset x d β hβw) q

def shortTailPoint (q : ShortTail β) : ActualIncomingNativeCap x d :=
  tailPoint x d (tailInclusion x d β hβw q)

theorem shortTailPoint_isOpenEmbedding : IsOpenEmbedding (shortTailPoint x d β hβw) :=
  (tailPoint_isOpenEmbedding x d).comp (tailInclusion_isOpenEmbedding x d β hβw)

include hβ in
theorem cap_shortTail_cover :
    range (capPoint x d) ∪ range (shortTailPoint x d β hβw) = univ := by
  apply eq_univ_iff_forall.mpr
  intro p
  have hp : p ∈ range (capPoint x d) ∪ range (tailPoint x d) := by
    rw [cap_tail_cover]; trivial
  rcases hp with ha | ⟨q,rfl⟩
  · exact Or.inl ha
  · by_cases hq : -β < q.2.val
    · exact Or.inr ⟨(q.1,⟨q.2.val,hq⟩),rfl⟩
    · have hneg : q.2.val < 0 := lt_of_le_of_lt (not_lt.mp hq) (neg_lt_zero.mpr hβ)
      have hm : q ∈ range (productLeg x d) := by
        rw [productLeg_range]; exact hneg
      obtain ⟨z,rfl⟩ := hm
      exact Or.inl ⟨incomingAttachmentCapPoint x d z,
        (cap_tail_exact x d _ _).mpr ⟨z,rfl,rfl⟩⟩

def overlap : PartialDiffeomorph (𝓡 4) SphereTimeModel incomingCapBall (ShortTail β) ∞ :=
  (smoothOverlap x d).trans (tailInclusionDiffeomorph x d β hβ).symm

theorem overlap_bridge (a : incomingCapBall) (b : ShortTail β) :
    capPoint x d a = shortTailPoint x d β hβw b ↔
      a ∈ (overlap x d β hβ).source ∧ overlap x d β hβ a = b := by
  have hb : b ∈ (tailInclusionDiffeomorph x d β hβ).source := by
    rw [tailInclusionDiffeomorph_source x d β hβ hβw]; trivial
  change capPoint x d a = tailPoint x d (tailInclusion x d β hβw b) ↔ _
  rw [smoothOverlap_bridge]
  constructor
  · rintro ⟨ha,he⟩
    have hv : smoothOverlap x d a = tailInclusionDiffeomorph x d β hβ b := by
      rw [tailInclusionDiffeomorph_value x d β hβ hβw]; exact he
    refine ⟨⟨ha, ?_⟩, ?_⟩
    · change smoothOverlap x d a ∈ (tailInclusionDiffeomorph x d β hβ).target
      rw [hv]
      exact (tailInclusionDiffeomorph x d β hβ).map_source hb
    · change (tailInclusionDiffeomorph x d β hβ).symm (smoothOverlap x d a) = b
      rw [hv]
      exact (tailInclusionDiffeomorph x d β hβ).left_inv hb
  · rintro ⟨ha,he⟩
    refine ⟨ha.1, ?_⟩
    rw [←tailInclusionDiffeomorph_value x d β hβ hβw]
    change (tailInclusionDiffeomorph x d β hβ).symm (smoothOverlap x d a) = b at he
    rw [←he]
    exact ((tailInclusionDiffeomorph x d β hβ).right_inv ha.2).symm

def tailChart (ia : IncomingChartIndex × ℝ) :
    PartialDiffeomorph SphereTimeModel (𝓡 4) (ShortTail β) E4 ∞ :=
  (tailInclusionDiffeomorph x d β hβ).trans (P037IncomingGeometry.tailChart x d ia)

include hβw in
theorem tailChart_cover (b : ShortTail β) :
    ∃ i, b ∈ (tailChart x d β hβ i).source := by
  obtain ⟨i,hi⟩ := incomingFixedBoundaryChart_cover b.1
  refine ⟨(i,0), ?_⟩
  change b ∈ (tailInclusionDiffeomorph x d β hβ).source ∧
    tailInclusionDiffeomorph x d β hβ b ∈ (P037IncomingGeometry.tailChart x d (i,0)).source
  constructor
  · rw [tailInclusionDiffeomorph_source x d β hβ hβw]; trivial
  · rw [tailInclusionDiffeomorph_value x d β hβ hβw, P037IncomingGeometry.tailChart_source,
      mem_preimage, P037ActualNative.incomingCylinderChartE4_source]
    exact ⟨hi,mem_univ _⟩

def charts : ChartIndex → OpenPartialHomeomorph (ActualIncomingNativeCap x d) E4
  | .inl _ => ballChart.toOpenPartialHomeomorph.lift_openEmbedding (capPoint_isOpenEmbedding x d)
  | .inr ia => (tailChart x d β hβ ia).toOpenPartialHomeomorph.lift_openEmbedding
      (shortTailPoint_isOpenEmbedding x d β hβw)

theorem charts_cover (p : ActualIncomingNativeCap x d) :
    ∃ i, p ∈ (charts x d β hβ hβw i).source := by
  have hp : p ∈ range (capPoint x d) ∪ range (shortTailPoint x d β hβw) := by
    rw [cap_shortTail_cover x d β hβ hβw]; trivial
  rcases hp with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · exact ⟨.inl (),⟨a,mem_univ a,rfl⟩⟩
  · obtain ⟨i,hi⟩ := tailChart_cover x d β hβ hβw b
    exact ⟨.inr i,⟨b,hi,rfl⟩⟩

theorem charts_smooth (i j : ChartIndex) :
    ContDiffOn ℝ ∞ ((charts x d β hβ hβw i).symm.trans (charts x d β hβ hβw j))
      ((charts x d β hβ hβw i).symm.trans (charts x d β hβ hβw j)).source := by
  rcases i with i | i <;> rcases j with j | j
  · simp only [charts,OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact (ballChart.symm.trans ballChart).contMDiffOn_toFun.contDiffOn
  · exact lifted_cross_smooth (𝓡 4) SphereTimeModel (overlap x d β hβ)
      ballChart (tailChart x d β hβ j) (capPoint x d) (shortTailPoint x d β hβw)
      (capPoint_isOpenEmbedding x d) (shortTailPoint_isOpenEmbedding x d β hβw)
      (overlap_bridge x d β hβ hβw)
  · exact lifted_cross_smooth SphereTimeModel (𝓡 4) (overlap x d β hβ).symm
      (tailChart x d β hβ i) ballChart (shortTailPoint x d β hβw) (capPoint x d)
      (shortTailPoint_isOpenEmbedding x d β hβw) (capPoint_isOpenEmbedding x d)
      (reverse_bridge (overlap x d β hβ).toOpenPartialHomeomorph _ _
        (overlap_bridge x d β hβ hβw))
  · simp only [charts,OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ((tailChart x d β hβ i).symm.trans (tailChart x d β hβ j)).contMDiffOn_toFun.contDiffOn

def chartedSpace : ChartedSpace E4 (ActualIncomingNativeCap x d) :=
  chartedOfCover (charts x d β hβ hβw) (charts_cover x d β hβ hβw)

theorem smoothManifold : letI := chartedSpace x d β hβ hβw
    IsManifold (𝓡 4) ∞ (ActualIncomingNativeCap x d) :=
  manifoldOfCover _ (charts_cover x d β hβ hβw) (charts_smooth x d β hβ hβw)

def nativeAtlas : NativeAtlasData (ActualIncomingNativeCap x d) := by
  letI := chartedSpace x d β hβ hβw
  exact ofDiffeomorphicCover (𝓡 4)
    (coverPartialDiffeomorph (charts x d β hβ hβw) (charts_cover x d β hβ hβw)
      (charts_smooth x d β hβ hβw)) (charts_cover x d β hβ hβw)

#print axioms cap_shortTail_cover
#print axioms overlap_bridge
#print axioms charts_smooth
#print axioms nativeAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingShort

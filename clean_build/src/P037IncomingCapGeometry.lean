import P037IncomingAuxiliaryCarrier
import P037OpenPartialDiffeomorphs
import P037SmoothGluing
import P037ActualCylinderNativeAtlases
import P015IncomingDeckOrientation

/-! The original full native incoming ball attached to its own unbounded
UnitS3 end. The smooth atlas uses the actual ball chart and every original
translated finite sphere-time chart, with the literal original radial seam.
No smoothness, Hausdorffness, or flatness output is taken as a premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry
open Geometry Geometry.GG41 GG41Original GG41Product GG41ProductMeasure
open P037IncomingAuxiliary P037OpenPartial P037SmoothGluing P037ActualNative P037NativeAtlas
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingBallNative001
open SourceActualIncomingMetricDeck001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

private def spherePoint : UnitS3 :=
  ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by
    simp [UnitS3, mem_sphere_zero_iff_norm]⟩

private theorem originalProduct_nonempty : Nonempty (IncomingNativeProduct x d) := by
  refine ⟨(spherePoint, ⟨capAttachmentWidth x d / 2, ?_⟩)⟩
  have h := capAttachmentWidth_pos x d
  constructor <;> linarith

private theorem ball_nonempty : Nonempty incomingCapBall :=
  ⟨⟨0, by change dist (0 : E4) 0 < 1; simp⟩⟩

private theorem annulus_nonempty (x : TargetSpectralPoint) (d : SourceWorkingDisk x) : Nonempty incomingAnnulus := by
  let p := Classical.choice (originalProduct_nonempty x d)
  exact ⟨incomingCollarHomeomorph (capAttachmentWidth x d)
    (capAttachmentWidth_pos x d) p⟩

private theorem annulus_subset_ball : incomingAnnulus ≤ incomingCapBall := by
  intro v hv
  change dist v (0 : E4) ∈ Ioo (1/2 : ℝ) 1 at hv
  exact hv.2

def originalRadialDiffeomorph :
    Diffeomorph SphereTimeModel (𝓡 4) (IncomingNativeProduct x d) incomingAnnulus ∞ where
  toEquiv := (incomingCollarHomeomorph (capAttachmentWidth x d)
    (capAttachmentWidth_pos x d)).toEquiv
  contMDiff_toFun := incomingOriginalCollar_forward_smooth x d
  contMDiff_invFun := incomingOriginalCollar_inverse_smooth x d

def capLeg : PartialDiffeomorph SphereTimeModel (𝓡 4)
    (IncomingNativeProduct x d) incomingCapBall ∞ :=
  (originalRadialDiffeomorph x d).toPartialDiffeomorph.trans
    (betweenOpens (𝓡 4) incomingAnnulus incomingCapBall
      (annulus_nonempty x d) ball_nonempty)

theorem capLeg_source : (capLeg x d).source = univ := by
  ext p
  change (p ∈ univ ∧ originalRadialDiffeomorph x d p ∈
    (betweenOpens (𝓡 4) incomingAnnulus incomingCapBall
      (annulus_nonempty x d) ball_nonempty).source) ↔ p ∈ univ
  rw [betweenOpens_source _ _ _ _ _ annulus_subset_ball]
  simp

theorem capLeg_value (p : IncomingNativeProduct x d) :
    capLeg x d p = incomingAttachmentCapPoint x d p := by
  change betweenOpens (𝓡 4) incomingAnnulus incomingCapBall
      (annulus_nonempty x d) ball_nonempty (originalRadialDiffeomorph x d p) = _
  rw [betweenOpens_value _ _ _ _ _ annulus_subset_ball]
  rfl

def negativeTime : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-capAttachmentWidth x d) 0, isOpen_Ioo⟩

private theorem negativeTime_subset_outward : negativeTime x d ≤ outwardTime x d :=
  fun _ h => h.1

private theorem negativeTime_nonempty : Nonempty (negativeTime x d) := by
  refine ⟨⟨-capAttachmentWidth x d / 2, ?_⟩⟩
  have h := capAttachmentWidth_pos x d
  constructor <;> linarith

private theorem outwardTime_nonempty : Nonempty (outwardTime x d) :=
  ⟨⟨0, neg_neg_of_pos (capAttachmentWidth_pos x d)⟩⟩

def reflectedProduct : Diffeomorph SphereTimeModel SphereTimeModel
    (IncomingNativeProduct x d) (UnitS3 × negativeTime x d) ∞ where
  toFun p := (p.1, ⟨-p.2.val, neg_lt_neg p.2.property.2,
    neg_lt_zero.mpr p.2.property.1⟩)
  invFun p := (p.1, ⟨-p.2.val, neg_pos.mpr p.2.property.2,
    by have h := p.2.property.1; change -capAttachmentWidth x d < p.2.val at h; linarith⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (neg_neg p.2.val))
  right_inv p := Prod.ext rfl (Subtype.ext (neg_neg p.2.val))
  contMDiff_toFun := by
    apply contMDiff_fst.prodMk
    apply (ContMDiff.subtypeVal_comp_iff (negativeTime x d) _).mp
    exact (contMDiff_subtype_val.comp contMDiff_snd).neg
  contMDiff_invFun := by
    apply contMDiff_fst.prodMk
    apply (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp
    exact (contMDiff_subtype_val.comp contMDiff_snd).neg

def tailLeg : PartialDiffeomorph SphereTimeModel SphereTimeModel
    (IncomingNativeProduct x d) (ActualIncomingTail x d) ∞ :=
  (reflectedProduct x d).toPartialDiffeomorph.trans
    (productBetweenOpens (M := UnitS3) (𝓡 3) (negativeTime x d) (outwardTime x d)
      (negativeTime_nonempty x d) (outwardTime_nonempty x d))

theorem tailLeg_source : (tailLeg x d).source = univ := by
  ext p
  change (p ∈ univ ∧ reflectedProduct x d p ∈
    (productBetweenOpens (M := UnitS3) (𝓡 3) (negativeTime x d) (outwardTime x d)
      (negativeTime_nonempty x d) (outwardTime_nonempty x d)).source) ↔ p ∈ univ
  rw [productBetweenOpens_source (𝓡 3) (negativeTime x d) (outwardTime x d)
    (negativeTime_nonempty x d) (outwardTime_nonempty x d) (negativeTime_subset_outward x d)]
  simp

theorem tailLeg_value (p : IncomingNativeProduct x d) :
    tailLeg x d p = productLeg x d p := by
  change productBetweenOpens (M := UnitS3) (𝓡 3) (negativeTime x d) (outwardTime x d)
    (negativeTime_nonempty x d) (outwardTime_nonempty x d)
    (reflectedProduct x d p) = _
  rw [productBetweenOpens_value (𝓡 3) (negativeTime x d) (outwardTime x d)
    (negativeTime_nonempty x d) (outwardTime_nonempty x d) (negativeTime_subset_outward x d)]
  rfl

/-- The actual smooth overlap, with the original radial map and outward clock. -/
def smoothOverlap : PartialDiffeomorph (𝓡 4) SphereTimeModel
    incomingCapBall (ActualIncomingTail x d) ∞ :=
  (capLeg x d).symm.trans (tailLeg x d)

theorem smoothOverlap_bridge (a : incomingCapBall) (b : ActualIncomingTail x d) :
    capPoint x d a = tailPoint x d b ↔
      a ∈ (smoothOverlap x d).source ∧ smoothOverlap x d a = b := by
  rw [cap_tail_exact]
  have h := fullSource_bridge (capLeg x d).toOpenPartialHomeomorph
    (tailLeg x d).toOpenPartialHomeomorph (capLeg_source x d) (tailLeg_source x d) a b
  change (a ∈ (smoothOverlap x d).source ∧ smoothOverlap x d a = b) ↔
    ∃ p, capLeg x d p = a ∧ tailLeg x d p = b at h
  simpa only [capLeg_value, tailLeg_value] using h.symm

def ballChart : PartialDiffeomorph (𝓡 4) (𝓡 4) incomingCapBall E4 ∞ :=
  inclusion (𝓡 4) incomingCapBall ball_nonempty

def tailChart (ia : IncomingChartIndex × ℝ) :
    PartialDiffeomorph SphereTimeModel (𝓡 4) (ActualIncomingTail x d) E4 ∞ :=
  (productOpenInclusion (M := UnitS3) (𝓡 3) (outwardTime x d)
    (outwardTime_nonempty x d)).trans (incomingCylinderChartE4 ia)

theorem tailChart_source (ia : IncomingChartIndex × ℝ) :
    (tailChart x d ia).source =
      (fun p : ActualIncomingTail x d => (p.1,p.2.val)) ⁻¹'
        (incomingCylinderChartE4 ia).source := by
  change (productOpenInclusion (M := UnitS3) (𝓡 3) (outwardTime x d)
    (outwardTime_nonempty x d)).source ∩ _ = _
  rw [productOpenInclusion_source, univ_inter]
  rfl

abbrev ChartIndex := Unit ⊕ (IncomingChartIndex × ℝ)

def actualChart : ChartIndex → OpenPartialHomeomorph (ActualIncomingNativeCap x d) E4
  | .inl _ => ballChart.toOpenPartialHomeomorph.lift_openEmbedding
      (capPoint_isOpenEmbedding x d)
  | .inr ia => (tailChart x d ia).toOpenPartialHomeomorph.lift_openEmbedding
      (tailPoint_isOpenEmbedding x d)

theorem actualChart_cover (p : ActualIncomingNativeCap x d) :
    ∃ i, p ∈ (actualChart x d i).source := by
  have hp : p ∈ range (capPoint x d) ∪ range (tailPoint x d) := by
    rw [cap_tail_cover]; trivial
  rcases hp with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · exact ⟨.inl (), ⟨a, mem_univ a, rfl⟩⟩
  · obtain ⟨i,hi⟩ := incomingFixedBoundaryChart_cover b.1
    refine ⟨.inr (i,0), ⟨b, ?_, rfl⟩⟩
    change b ∈ (tailChart x d (i,0)).source
    rw [tailChart_source, mem_preimage, incomingCylinderChartE4_source]
    exact ⟨hi,mem_univ _⟩

theorem actualChart_overlap_smooth (i j : ChartIndex) :
    ContDiffOn ℝ ∞ ((actualChart x d i).symm.trans (actualChart x d j))
      ((actualChart x d i).symm.trans (actualChart x d j)).source := by
  rcases i with i | i <;> rcases j with j | j
  · simp only [actualChart, OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact (ballChart.symm.trans ballChart).contMDiffOn_toFun.contDiffOn
  · exact lifted_cross_smooth (𝓡 4) SphereTimeModel (smoothOverlap x d)
      ballChart (tailChart x d j) (capPoint x d) (tailPoint x d)
      (capPoint_isOpenEmbedding x d) (tailPoint_isOpenEmbedding x d)
      (smoothOverlap_bridge x d)
  · exact lifted_cross_smooth SphereTimeModel (𝓡 4) (smoothOverlap x d).symm
      (tailChart x d i) ballChart (tailPoint x d) (capPoint x d)
      (tailPoint_isOpenEmbedding x d) (capPoint_isOpenEmbedding x d)
      (reverse_bridge (smoothOverlap x d).toOpenPartialHomeomorph _ _
        (smoothOverlap_bridge x d))
  · simp only [actualChart, OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ((tailChart x d i).symm.trans (tailChart x d j)).contMDiffOn_toFun.contDiffOn

def actualChartedSpace : ChartedSpace E4 (ActualIncomingNativeCap x d) :=
  chartedOfCover (actualChart x d) (actualChart_cover x d)

theorem actualManifold :
    letI := actualChartedSpace x d
    IsManifold (𝓡 4) ∞ (ActualIncomingNativeCap x d) :=
  manifoldOfCover (actualChart x d) (actualChart_cover x d) (actualChart_overlap_smooth x d)

def actualDiffeomorphicChart (i : ChartIndex) :
    letI := actualChartedSpace x d
    PartialDiffeomorph (𝓡 4) (𝓡 4) (ActualIncomingNativeCap x d) E4 ∞ :=
  coverPartialDiffeomorph (actualChart x d) (actualChart_cover x d)
    (actualChart_overlap_smooth x d) i

def nativeAtlas : NativeAtlasData (ActualIncomingNativeCap x d) := by
  letI := actualChartedSpace x d
  exact ofDiffeomorphicCover (𝓡 4) (actualDiffeomorphicChart x d) (actualChart_cover x d)

theorem nativeAtlas_dimension : (nativeAtlas x d).dimension = 4 := rfl

#print axioms smoothOverlap_bridge
#print axioms actualChart_overlap_smooth
#print axioms actualManifold
#print axioms nativeAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingGeometry

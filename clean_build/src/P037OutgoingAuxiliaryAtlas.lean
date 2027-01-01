import GG40ActualOutgoingSignedSmoothZero
import GG40ActualOutgoingNativeProperHeight
import P037OpenPartialDiffeomorphs
import P037SmoothGluing
import P037ActualCylinderNativeAtlases

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingAtlas
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceInteriorEuclideanCharts SourceActualCapInteriorModel SourceActualCapInteriorMembership
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41Product
open Geometry.GG41OutgoingPhysicalMeasure
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037OpenPartial

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

local notation "Y" => OutgoingBoundary x d n
local notation "U" => nativeAuxCapInterior x d n
local notation "W" => outgoingShiftCapOpen x d n hn B.gamma B.gamma_lt_width.le 0
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "Neg" => Y × gg40NegativeTime B.gamma
local notation "Tail" => Y × gg40SignedTailTime B.gamma
local notation "K" => (modelWithCornersEuclideanHalfSpace 4)
local notation "J" => OutgoingNativeProductModel
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "R" => actualGG40SignedTailPosting x d n hn S anchor B

variable [NeZero n]

local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) := capFilledIsManifold x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

include hn in
theorem capInterior_nonempty : Nonempty U := by
  obtain ⟨p⟩ := actualOriginalBoundaryCylinder_nonempty x d n
  exact ⟨outgoingOriginalBoundaryToNativeCap x d n hn p⟩

theorem negativeTime_nonempty : Nonempty (gg40NegativeTime B.gamma) := by
  have h : 0 < B.gamma := B.gamma_pos
  exact ⟨⟨-B.gamma/2,by constructor <;> linarith⟩⟩

theorem signedTime_nonempty : Nonempty (gg40SignedTailTime B.gamma) :=
  ⟨⟨0,neg_lt_zero.mpr B.gamma_pos⟩⟩

theorem negative_nonempty : Nonempty Neg := by
  obtain ⟨p⟩ := actualOriginalBoundaryCylinder_nonempty x d n
  obtain ⟨t⟩ := negativeTime_nonempty x d n hn S anchor B
  exact ⟨(p.1,t)⟩

theorem signedCap_mem (z : Neg) :
    actualGG40SignedNegativeCap x d n hn S anchor B z ∈ U := by
  change (capBranchedProjection x d n
    (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le
      (actualGG40SignedToRaw x d n hn S anchor B z))).val ∈ capAttachmentBall x d
  rw [outgoingAcceptedProductCap_projection]
  exact (capAttachmentCapPoint x d
    (z.1.val.2,outgoingSmallTimeToAttachment x d B.gamma B.gamma_lt_width.le
      (actualGG40SignedToRaw x d n hn S anchor B z).2)).property

include hS in
theorem acceptedOpen_nonempty : Nonempty W := by
  obtain ⟨z⟩ := negative_nonempty x d n hn S anchor B
  exact ⟨actualGG40SignedNegativeCapDiffeomorph x d n hn S anchor B hS z⟩

include hS in
theorem acceptedOpen_subset : W ≤ U := by
  intro a ha
  let D := actualGG40SignedNegativeCapDiffeomorph x d n hn S anchor B hS
  let z := D.symm ⟨a,ha⟩
  have he : actualGG40SignedNegativeCap x d n hn S anchor B z = a :=
    congrArg Subtype.val (D.apply_symm_apply ⟨a,ha⟩)
  rw [←he]
  exact signedCap_mem x d n hn S anchor B z

/-- The original same-B signed collar, landing in the actual cap interior. -/
def negativeCap : PartialDiffeomorph J K Neg U ∞ :=
  (actualGG40SignedNegativeCapDiffeomorph x d n hn S anchor B hS).toPartialDiffeomorph.trans
    (betweenOpens K W U (acceptedOpen_nonempty x d n hn S anchor B hS)
      (capInterior_nonempty x d n hn))

theorem negativeCap_source :
    (negativeCap x d n hn S anchor B hS).source = univ := by
  ext z
  change (z ∈ univ ∧ _ ∈ (betweenOpens K W U _ _).source) ↔ z ∈ univ
  rw [betweenOpens_source K W U _ _ (acceptedOpen_subset x d n hn S anchor B hS)]
  simp

theorem negativeCap_value (z : Neg) :
    (negativeCap x d n hn S anchor B hS z).val =
      actualGG40SignedNegativeCap x d n hn S anchor B z := by
  change (betweenOpens K W U _ _
    (actualGG40SignedNegativeCapDiffeomorph x d n hn S anchor B hS z)).val = _
  rw [betweenOpens_value K W U _ _ (acceptedOpen_subset x d n hn S anchor B hS)]
  rfl

def negativeTail : PartialDiffeomorph J J Neg Tail ∞ :=
  productBetweenOpens 𝓘(ℝ,BoundaryCoord) (gg40NegativeTime B.gamma) (gg40SignedTailTime B.gamma)
    (negativeTime_nonempty x d n hn S anchor B) (signedTime_nonempty x d n hn S anchor B)

theorem negativeTail_source : (negativeTail x d n hn S anchor B).source = univ :=
  productBetweenOpens_source _ _ _ _ _ (fun _ h => h.1)

theorem negativeTail_value (z : Neg) :
    negativeTail x d n hn S anchor B z = (z.1,⟨z.2.val,z.2.property.1⟩) :=
  productBetweenOpens_value 𝓘(ℝ,BoundaryCoord) (gg40NegativeTime B.gamma)
    (gg40SignedTailTime B.gamma) (negativeTime_nonempty x d n hn S anchor B)
    (signedTime_nonempty x d n hn S anchor B)
    (fun t (h : t ∈ gg40NegativeTime B.gamma) => h.1) z

def overlap : PartialDiffeomorph K J U Tail ∞ :=
  (negativeCap x d n hn S anchor B hS).symm.trans (negativeTail x d n hn S anchor B)

theorem overlap_bridge (a : U) (q : Tail) :
    L a = R q ↔ a ∈ (overlap x d n hn S anchor B hS).source ∧
      overlap x d n hn S anchor B hS a = q := by
  rw [show (a ∈ (overlap x d n hn S anchor B hS).source ∧
      overlap x d n hn S anchor B hS a = q) ↔
      ∃ z : Neg, negativeCap x d n hn S anchor B hS z = a ∧
        negativeTail x d n hn S anchor B z = q from
    fullSource_bridge _ _ (negativeCap_source x d n hn S anchor B hS)
      (negativeTail_source x d n hn S anchor B) a q]
  constructor
  · intro h
    have hneg := actualGG40SignedTailPosting_overlap_negative x d n hn S anchor B q a h
    let z : Neg := (q.1,⟨q.2.val,q.2.property,hneg⟩)
    refine ⟨z,?_,?_⟩
    · apply Subtype.ext
      rw [negativeCap_value]
      exact actualGG40SignedTailPosting_overlap_exact x d n hn S anchor B q a h
    · rw [negativeTail_value]
  · rintro ⟨z,rfl,rfl⟩
    have hcore : actualOutgoingNativeClosedCoreMap x d n hn
        (negativeCap x d n hn S anchor B hS z).val = L (negativeCap x d n hn S anchor B hS z) := by
      classical
      unfold actualOutgoingNativeClosedCoreMap
      rw [dif_pos (negativeCap x d n hn S anchor B hS z).property]
    rw [←hcore,negativeCap_value,negativeTail_value]
    exact actualGG40SignedNegativeCap_eq_gluedPoint x d n hn S anchor B z

/-- A genuine Euclidean chart at every point of the old full-native cap interior. -/
def capChart (p : U) : PartialDiffeomorph K 𝓘(ℝ,E4) U E4 ∞ :=
  restrictDomain K 𝓘(ℝ,E4) U (capInterior_nonempty x d n hn) {
    toPartialEquiv := (euclideanChart K p.val).toPartialEquiv
    open_source := (euclideanChart K p.val).open_source
    open_target := (euclideanChart K p.val).open_target
    contMDiffOn_toFun := euclideanChart_smooth K p.val
    contMDiffOn_invFun := euclideanChart_inverse_smooth K p.val }

theorem capChart_cover (p : U) : ∃ i, p ∈ (capChart x d n hn i).source := by
  refine ⟨p,?_⟩
  rw [capChart,restrictDomain_source]
  apply outgoingInterior_mem_euclideanChart x d n hn
  apply capInteriorOpen_of_norm_lt_one x d n hn
  have hp : (capBranchedProjection x d n p.val).val ∈ Metric.ball (0 : E4) 1 := p.property
  simpa only [Metric.mem_ball,dist_zero_right] using hp

def tailChart (ia : OutgoingChartIndex x d n hn × ℝ) :
    PartialDiffeomorph J 𝓘(ℝ,E4) Tail E4 ∞ :=
  (productOpenInclusion 𝓘(ℝ,BoundaryCoord) (gg40SignedTailTime B.gamma)
    (signedTime_nonempty x d n hn S anchor B)).trans
    (P037ActualNative.outgoingCylinderChartE4 x d n hn ia)

theorem tailChart_cover (q : Tail) : ∃ i, q ∈ (tailChart x d n hn S anchor B i).source := by
  obtain ⟨i,hi⟩ := outgoingCylinderChart_cover x d n hn (fun _ => 0) (q.1,q.2.val)
  refine ⟨(i,0),?_⟩
  change q ∈ (productOpenInclusion 𝓘(ℝ,BoundaryCoord) (gg40SignedTailTime B.gamma)
    (signedTime_nonempty x d n hn S anchor B)).source ∧
    (q.1,q.2.val) ∈ (P037ActualNative.outgoingCylinderChartE4 x d n hn (i,0)).source
  constructor
  · rw [productOpenInclusion_source];trivial
  · rw [P037ActualNative.outgoingCylinderChartE4_source]
    exact hi

def charts : U ⊕ (OutgoingChartIndex x d n hn × ℝ) → OpenPartialHomeomorph N E4
  | .inl p => (capChart x d n hn p).toOpenPartialHomeomorph.lift_openEmbedding
      (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn))
  | .inr ia => (tailChart x d n hn S anchor B ia).toOpenPartialHomeomorph.lift_openEmbedding
      (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B)

theorem charts_cover (p : N) : ∃ i, p ∈ (charts x d n hn S anchor B i).source := by
  have hp : p ∈ range L ∪ range R := by
    rw [actualGG40SignedTailPosting_cover];trivial
  rcases hp with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · obtain ⟨i,hi⟩ := capChart_cover x d n hn a
    exact ⟨.inl i,⟨a,hi,rfl⟩⟩
  · obtain ⟨i,hi⟩ := tailChart_cover x d n hn S anchor B q
    exact ⟨.inr i,⟨q,hi,rfl⟩⟩

include hS in
theorem charts_smooth (a b : U ⊕ (OutgoingChartIndex x d n hn × ℝ)) :
    ContDiffOn ℝ ∞ ((charts x d n hn S anchor B a).symm.trans
      (charts x d n hn S anchor B b))
      ((charts x d n hn S anchor B a).symm.trans (charts x d n hn S anchor B b)).source := by
  rcases a with i | i <;> rcases b with j | j
  · simp only [charts,OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ((capChart x d n hn i).symm.trans (capChart x d n hn j)).contMDiffOn_toFun.contDiffOn
  · exact P037SmoothGluing.lifted_cross_smooth K J (overlap x d n hn S anchor B hS)
      (capChart x d n hn i) (tailChart x d n hn S anchor B j) L R
      (leftInclusion_isOpenEmbedding _) (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B)
      (overlap_bridge x d n hn S anchor B hS)
  · exact P037SmoothGluing.lifted_cross_smooth J K (overlap x d n hn S anchor B hS).symm
      (tailChart x d n hn S anchor B i) (capChart x d n hn j) R L
      (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B) (leftInclusion_isOpenEmbedding _)
      (P037SmoothGluing.reverse_bridge _ L R (overlap_bridge x d n hn S anchor B hS))
  · simp only [charts,OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact ((tailChart x d n hn S anchor B i).symm.trans
      (tailChart x d n hn S anchor B j)).contMDiffOn_toFun.contDiffOn

def chartedSpace : ChartedSpace E4 N :=
  P037SmoothGluing.chartedOfCover (charts x d n hn S anchor B) (charts_cover x d n hn S anchor B)

include hS in
theorem smoothManifold : letI := chartedSpace x d n hn S anchor B; IsManifold 𝓘(ℝ,E4) ∞ N :=
  P037SmoothGluing.manifoldOfCover _ (charts_cover x d n hn S anchor B)
    (charts_smooth x d n hn S anchor B hS)

def nativeAtlas : NativeAtlasData N := by
  letI := chartedSpace x d n hn S anchor B
  exact P037NativeAtlas.ofDiffeomorphicCover 𝓘(ℝ,E4)
    (P037SmoothGluing.coverPartialDiffeomorph (charts x d n hn S anchor B)
      (charts_cover x d n hn S anchor B) (charts_smooth x d n hn S anchor B hS))
    (charts_cover x d n hn S anchor B)

#print axioms overlap_bridge
#print axioms charts_smooth
#print axioms nativeAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingAtlas

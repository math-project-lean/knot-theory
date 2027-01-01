import P037ActualPhysicalFlat
import P037OutgoingGlobalCalibration

/-! The original outgoing cap deck acts over the same physical ball point.
In genuine regular-cover charts this gives literal coordinate identity, with
the original physical calibration retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCapDeck
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceInteriorEuclideanCharts SourceActualCapInteriorModel SourceActualCapInteriorMembership
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceCapFullDiskTransition
open SourceCapFilledDeckSmooth
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OpenPartial P037OutgoingAtlas P037OutgoingCalibration P037OriginalFlat P037ActualNative

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "U" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) := capFilledIsManifold x d n (NeZero.pos n)

theorem capChart_self_source (p : U) : p ∈ (capChart x d n hn p).source := by
  rw [capChart,restrictDomain_source]
  apply outgoingInterior_mem_euclideanChart x d n hn
  apply capInteriorOpen_of_norm_lt_one x d n hn
  have hp : (capBranchedProjection x d n p.val).val ∈ Metric.ball (0 : E4) 1 := p.property
  simpa only [Metric.mem_ball,dist_zero_right] using hp

theorem cover_chart_value (e : CapCyclicComplementCover x d n)
    (he : capCoverInclusion x d n e ∈ U) (a : U)
    (ha : a ∈ (capChart x d n hn ⟨capCoverInclusion x d n e,he⟩).source) :
    capChart x d n hn ⟨capCoverInclusion x d n e,he⟩ a =
      (SourceActualBallSmoothAtlas.actualBallAmbientChart (capCoverBallProjection x d n e)).ambient
        (capBranchedProjection x d n a.val).val := by
  let C := capFilledCoverChart x d n e
  have hs : a.val ∈ C.source :=
    capChart_original_source x d n hn ⟨capCoverInclusion x d n e,he⟩ a ha
  have h := GC01.actualCoverChart_model_base_readback x d n e (C a.val) (C.map_source hs)
  rw [C.left_inv hs] at h
  exact h

theorem cover_chart_sign (e : CapCyclicComplementCover x d n)
    (he : capCoverInclusion x d n e ∈ U) (a : U)
    (ha : a ∈ (capChart x d n hn ⟨capCoverInclusion x d n e,he⟩).source) :
    capSign x d n ⟨capCoverInclusion x d n e,he⟩
        (capChart x d n hn ⟨capCoverInclusion x d n e,he⟩ a) =
      -GC01.actualBallChartCalibration (capCoverBallProjection x d n e)
        (capBranchedProjection x d n a.val).val := by
  let C := capFilledCoverChart x d n e
  have hs : a.val ∈ C.source :=
    capChart_original_source x d n hn ⟨capCoverInclusion x d n e,he⟩ a ha
  change -GC01.actualCoverChartCalibration x d n e (C.symm ((K).symm (K (C a.val)))) = _
  rw [(K).left_inv,C.left_inv hs]
  rfl

def capIterate (r : ℕ) (a : U) : U := (outgoingActualPositiveDeckInterior x d n)^[r] a

theorem capIterate_projection (r : ℕ) (a : U) :
    capBranchedProjection x d n (capIterate x d n r a).val = capBranchedProjection x d n a.val := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change capBranchedProjection x d n ((outgoingActualPositiveDeckInterior x d n)^[r+1] a).val = _
    rw [Function.iterate_succ_apply']
    exact (capFilledPositiveDeck_projection x d n _).trans ih

theorem capIterate_regular (r : ℕ) (a : U)
    (ha : a.val ∈ range (capCoverInclusion x d n)) :
    (capIterate x d n r a).val ∈ range (capCoverInclusion x d n) := by
  have step (b : U) (hb : b.val ∈ range (capCoverInclusion x d n)) :
      (outgoingActualPositiveDeckInterior x d n b).val ∈ range (capCoverInclusion x d n) := by
    rcases hb with ⟨e,he⟩
    change capFilledPositiveDeck x d n b.val ∈ range (capCoverInclusion x d n)
    rw [←he]
    exact ⟨_,rfl⟩
  induction r with
  | zero => exact ha
  | succ r ih =>
    change ((outgoingActualPositiveDeckInterior x d n)^[r+1] a).val ∈ _
    rw [Function.iterate_succ_apply']
    exact step _ ih

theorem finite_cap_posting (k : ZMod n) (a : U) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    outgoingCapFiniteDiffeomorph x d S hS anchor hn B k (L a) = L (capIterate x d n k.val a) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have hc : Semiconj L (outgoingActualPositiveDeckInterior x d n)
      (outgoingActualPositiveDeckHomeomorph x d n hn) :=
    fun a => (outgoingActualPositiveDeck_on_left x d n hn a).symm
  change nativeIterateHomeomorph (outgoingActualPositiveDeckHomeomorph x d n hn) k.val (L a) = _
  rw [nativeIterateHomeomorph_apply,←hc.iterate_right k.val a]
  rfl

theorem chart_cap_value (p a : U) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    outgoingMatchedCharts x d S hS anchor hn B (.inl p) (L a) = capChart x d n hn p a := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  exact OpenPartialHomeomorph.lift_openEmbedding_apply (capChart x d n hn p).toOpenPartialHomeomorph
    (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn))

theorem chart_cap_inverse (p : U) (z : E4) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    (outgoingMatchedCharts x d S hS anchor hn B (.inl p)).symm z = L ((capChart x d n hn p).symm z) := rfl

theorem chart_cap_source_iff (p a : U) :
    letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
    L a ∈ (outgoingMatchedCharts x d S hS anchor hn B (.inl p)).source ↔
      a ∈ (capChart x d n hn p).source := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  change L a ∈ L '' (capChart x d n hn p).source ↔ _
  constructor
  · rintro ⟨b,hb,he⟩
    exact (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective he ▸ hb
  · intro ha
    exact ⟨a,ha,rfl⟩

#print axioms cover_chart_value
#print axioms cover_chart_sign
#print axioms capIterate_projection
#print axioms finite_cap_posting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCapDeck

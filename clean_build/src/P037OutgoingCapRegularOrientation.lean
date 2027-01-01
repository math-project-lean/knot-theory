import P037OutgoingCapDeckReadback
import P037CalibratedActionCharts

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
open SourceActualCapCyclicCover
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OutgoingAtlas P037OutgoingCalibration P037OriginalFlat P037ActualNative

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

def capChange (k : ZMod n) (p q : U) :=
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  globalDeckChange 𝓘(ℝ,E4) (outgoingMatchedCharts x d S hS anchor hn B)
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn B) k (.inl p) (.inl q)

theorem capChange_source (k : ZMod n) (p q : U) (z : E4)
    (hz : z ∈ (capChange x d n hn S anchor B hS k p q).source) :
    z ∈ (capChart x d n hn p).target ∧
      capIterate x d n k.val ((capChart x d n hn p).symm z) ∈ (capChart x d n hn q).source := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  refine ⟨hz.1.1,?_⟩
  have hq := hz.2
  change outgoingCapFiniteDiffeomorph x d S hS anchor hn B k
    (L ((capChart x d n hn p).symm z)) ∈
      (outgoingMatchedCharts x d S hS anchor hn B (.inl q)).source at hq
  rw [finite_cap_posting] at hq
  exact (chart_cap_source_iff x d n hn S anchor B hS q _).mp hq

theorem capChange_value (k : ZMod n) (p q : U) (z : E4) :
    capChange x d n hn S anchor B hS k p q z =
      capChart x d n hn q (capIterate x d n k.val ((capChart x d n hn p).symm z)) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  change outgoingMatchedCharts x d S hS anchor hn B (.inl q)
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k
      (L ((capChart x d n hn p).symm z))) = _
  rw [finite_cap_posting,chart_cap_value]

theorem regular_change_identity (k : ZMod n)
    (e f : CapCyclicComplementCover x d n)
    (he : capCoverInclusion x d n e ∈ U) (hf : capCoverInclusion x d n f ∈ U)
    (hbase : capCoverBallProjection x d n f = capCoverBallProjection x d n e)
    (z : E4) (hz : z ∈ (capChange x d n hn S anchor B hS k
      ⟨capCoverInclusion x d n e,he⟩ ⟨capCoverInclusion x d n f,hf⟩).source) :
    capChange x d n hn S anchor B hS k
      ⟨capCoverInclusion x d n e,he⟩ ⟨capCoverInclusion x d n f,hf⟩ z = z := by
  let p : U := ⟨capCoverInclusion x d n e,he⟩
  let q : U := ⟨capCoverInclusion x d n f,hf⟩
  let a := (capChart x d n hn p).symm z
  have hs := capChange_source x d n hn S anchor B hS k p q z hz
  rw [capChange_value,cover_chart_value x d n hn f hf _ hs.2,
    capIterate_projection,hbase]
  exact (cover_chart_value x d n hn e he a ((capChart x d n hn p).map_target hs.1)).symm.trans
    ((capChart x d n hn p).right_inv hs.1)

theorem regular_change_sign (k : ZMod n)
    (e f : CapCyclicComplementCover x d n)
    (he : capCoverInclusion x d n e ∈ U) (hf : capCoverInclusion x d n f ∈ U)
    (hbase : capCoverBallProjection x d n f = capCoverBallProjection x d n e)
    (z : E4) (hz : z ∈ (capChange x d n hn S anchor B hS k
      ⟨capCoverInclusion x d n e,he⟩ ⟨capCoverInclusion x d n f,hf⟩).source) :
    capSign x d n ⟨capCoverInclusion x d n f,hf⟩
      (capChange x d n hn S anchor B hS k
        ⟨capCoverInclusion x d n e,he⟩ ⟨capCoverInclusion x d n f,hf⟩ z) =
      capSign x d n ⟨capCoverInclusion x d n e,he⟩ z := by
  let p : U := ⟨capCoverInclusion x d n e,he⟩
  let q : U := ⟨capCoverInclusion x d n f,hf⟩
  let a := (capChart x d n hn p).symm z
  have hs := capChange_source x d n hn S anchor B hS k p q z hz
  rw [capChange_value,cover_chart_sign x d n hn f hf _ hs.2,capIterate_projection,hbase]
  have hp := cover_chart_sign x d n hn e he a ((capChart x d n hn p).map_target hs.1)
  exact hp.symm.trans (congrArg (capSign x d n p) ((capChart x d n hn p).right_inv hs.1))

theorem regular_change_positive (k : ZMod n)
    (e f : CapCyclicComplementCover x d n)
    (he : capCoverInclusion x d n e ∈ U) (hf : capCoverInclusion x d n f ∈ U)
    (hbase : capCoverBallProjection x d n f = capCoverBallProjection x d n e)
    (z : E4) (hz : z ∈ (capChange x d n hn S anchor B hS k
      ⟨capCoverInclusion x d n e,he⟩ ⟨capCoverInclusion x d n f,hf⟩).source) :
    let G := capChange x d n hn S anchor B hS k
      ⟨capCoverInclusion x d n e,he⟩ ⟨capCoverInclusion x d n f,hf⟩
    0 < capSign x d n ⟨capCoverInclusion x d n f,hf⟩ (G z) *
      (fderiv ℝ G z).det * capSign x d n ⟨capCoverInclusion x d n e,he⟩ z := by
  let G := capChange x d n hn S anchor B hS k
      ⟨capCoverInclusion x d n e,he⟩ ⟨capCoverInclusion x d n f,hf⟩
  have hd : fderiv ℝ G z = ContinuousLinearMap.id ℝ E4 := by
    have h : (G : E4 → E4) =ᶠ[𝓝 z] id := by
      filter_upwards [G.open_source.mem_nhds hz] with a ha
      exact regular_change_identity x d n hn S anchor B hS k e f he hf hbase a ha
    exact h.fderiv_eq.trans fderiv_id
  change 0 < capSign x d n ⟨capCoverInclusion x d n f,hf⟩ (G z) *
    (fderiv ℝ G z).det * capSign x d n ⟨capCoverInclusion x d n e,he⟩ z
  rw [regular_change_sign x d n hn S anchor B hS k e f he hf hbase z hz,hd]
  have hs := capSign_square x d n ⟨capCoverInclusion x d n e,he⟩ z
  change 0 < _ * (LinearMap.id : E4 →ₗ[ℝ] E4).det * _
  rw [LinearMap.det_id,mul_one,←sq,hs]
  norm_num

#print axioms regular_change_identity
#print axioms regular_change_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCapDeck

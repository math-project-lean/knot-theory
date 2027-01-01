import P037OutgoingCapRegularOrientation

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
open P037OutgoingAtlas P037OutgoingCalibration P037OriginalFlat P037ActualNative P037Calibration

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

theorem center_change_positive (k : ZMod n) (a : U)
    (ha : a.val ∈ range (capCoverInclusion x d n))
    (z : E4) (hz : z ∈ (capChange x d n hn S anchor B hS k a (capIterate x d n k.val a)).source) :
    let G := capChange x d n hn S anchor B hS k a (capIterate x d n k.val a)
    0 < capSign x d n (capIterate x d n k.val a) (G z) *
      (fderiv ℝ G z).det * capSign x d n a z := by
  rcases ha with ⟨e,he⟩
  have heU : capCoverInclusion x d n e ∈ U := by rw [he];exact a.property
  let ea : U := ⟨capCoverInclusion x d n e,heU⟩
  have hea : ea = a := Subtype.ext he
  rcases capIterate_regular x d n k.val a ⟨e,he⟩ with ⟨f,hf⟩
  have hfU : capCoverInclusion x d n f ∈ U := by rw [hf];exact (capIterate x d n k.val a).property
  let fb : U := ⟨capCoverInclusion x d n f,hfU⟩
  have hfb : fb = capIterate x d n k.val a := Subtype.ext hf
  have hbase : capCoverBallProjection x d n f = capCoverBallProjection x d n e := by
    change capBranchedProjection x d n (capCoverInclusion x d n f) =
      capBranchedProjection x d n (capCoverInclusion x d n e)
    rw [hf,he]
    exact capIterate_projection x d n k.val a
  have hz' : z ∈ (capChange x d n hn S anchor B hS k ea fb).source := by rw [hea,hfb];exact hz
  have H := regular_change_positive x d n hn S anchor B hS k e f heU hfU hbase z hz'
  change 0 < capSign x d n fb (capChange x d n hn S anchor B hS k ea fb z) *
    (fderiv ℝ (capChange x d n hn S anchor B hS k ea fb) z).det * capSign x d n ea z at H
  rw [hea,hfb] at H
  exact H

theorem cap_change_regular_positive (k : ZMod n) (p q : U) (z : E4)
    (hz : z ∈ (capChange x d n hn S anchor B hS k p q).source)
    (hreg : ((capChart x d n hn p).symm z).val ∈ range (capCoverInclusion x d n)) :
    let G := capChange x d n hn S anchor B hS k p q
    0 < capSign x d n q (G z) * (fderiv ℝ G z).det * capSign x d n p z := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  let C := outgoingMatchedCharts x d S hS anchor hn B
  let F := outgoingCapFiniteDiffeomorph x d S hS anchor hn B k
  let a := (capChart x d n hn p).symm z
  let b := capIterate x d n k.val a
  have hpoint : F ((C (.inl p)).symm z) = L b := finite_cap_posting x d n hn S anchor B hS k a
  have ha : (C (.inl p)).symm z ∈ (C (.inl a)).source :=
    (chart_cap_source_iff x d n hn S anchor B hS a a).mpr (capChart_self_source x d n hn a)
  have hb : F ((C (.inl p)).symm z) ∈ (C (.inl b)).source := by
    rw [hpoint]
    exact (chart_cap_source_iff x d n hn S anchor B hS b b).mpr (capChart_self_source x d n hn b)
  have hself : capChart x d n hn a a ∈ (capChange x d n hn S anchor B hS k a b).source := by
    refine ⟨⟨(capChart x d n hn a).map_source (capChart_self_source x d n hn a),mem_univ _⟩,?_⟩
    change F (L ((capChart x d n hn a).symm (capChart x d n hn a a))) ∈ (C (.inl b)).source
    exact (congrArg (fun t : U => F (L t) ∈ (C (.inl b)).source)
      ((capChart x d n hn a).left_inv (capChart_self_source x d n hn a))).mpr hb
  have hp := center_change_positive x d n hn S anchor B hS k a hreg (capChart x d n hn a a) hself
  have hcenter : capChange x d n hn S anchor B hS k a b (capChart x d n hn a a) = capChart x d n hn b b := by
    rw [capChange_value]
    exact congrArg (fun t : U => capChart x d n hn b (capIterate x d n k.val t))
      ((capChart x d n hn a).left_inv (capChart_self_source x d n hn a))
  dsimp only at hp
  rw [hcenter] at hp
  apply action_positive_of_one_pair 𝓘(ℝ,E4) C (coordinateSign x d n hn)
    (fun i z _ => coordinateSign_square x d n hn i z)
    (coordinateSign_positive x d n hn S anchor B hS) F (.inl p) (.inl q) (.inl a) (.inl b) z hz ha hb
  change 0 < capSign x d n b (C (.inl b) (F (L a))) *
    (fderiv ℝ (capChange x d n hn S anchor B hS k a b) (C (.inl a) (L a))).det *
      capSign x d n a (C (.inl a) (L a))
  rw [finite_cap_posting,chart_cap_value,chart_cap_value]
  exact hp

#print axioms center_change_positive
#print axioms cap_change_regular_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCapDeck

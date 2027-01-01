import P037OutgoingAuxiliaryMetric
import KnotHolonomy.ContractRevision20261109.SourceMetricHodgeNaturality
import P037CalibratedOrientation
import P015OutgoingFullOrientation

/-! Literal original physical outgoing calibration. The cap carries -GC01,
and the signed tail carries minus the original boundary/time-last sign.
The raw-u cylinder keeps its original sign; t=-u is counted once. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCalibration
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceInteriorEuclideanCharts SourceActualCapInteriorModel SourceActualCapInteriorMembership
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG41Original Geometry.GG41Product
open Geometry.GG41ProductMeasure
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OpenPartial P037OutgoingAtlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]
local notation "Y" => OutgoingBoundary x d n
local notation "U" => nativeAuxCapInterior x d n
local notation "Tail" => Y × gg40SignedTailTime B.gamma
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "J" => OutgoingNativeProductModel
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : IsManifold K ∞ (CapFilledCarrier x d n) := capFilledIsManifold x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)

/-- The literal original positive GC01 sign, before the physical outgoing minus. -/
def capPositiveSign (p : U) (z : E4) : ℝ :=
  GC01.actualFilledCoordinateCalibration x d n p.val ((K).symm z)

/-- The prescribed outgoing physical orientation, exactly one minus. -/
def capSign (p : U) (z : E4) : ℝ := -capPositiveSign x d n p z

def tailSign (i : OutgoingChartIndex x d n hn × ℝ) (z : E4) : ℝ :=
  -outgoingCylinderOrientation x d n hn i.1 (originalProductCoordinates z)

theorem capSign_square (p : U) (z : E4) : capSign x d n p z ^ 2 = 1 := by
  simpa only [capSign,capPositiveSign,neg_sq] using GC01.actualFilledCoordinateCalibration_sq x d n p.val ((K).symm z)

theorem tailSign_square (i : OutgoingChartIndex x d n hn × ℝ) (z : E4) :
    tailSign x d n hn i z ^ 2 = 1 := by
  simpa only [tailSign,neg_sq] using outgoingCylinderOrientation_sq x d n hn i.1 (originalProductCoordinates z)

theorem capChart_value (p q : U) :
    capChart x d n hn p q = K (capFilledChartAt x d n hn p.val q.val) := rfl

theorem capChart_original_source (p q : U) (hq : q ∈ (capChart x d n hn p).source) :
    q.val ∈ (capFilledChartAt x d n hn p.val).source := by
  rw [capChart,restrictDomain_source] at hq
  change q.val ∈ (euclideanChart K p.val).source at hq
  rw [euclideanChart_source] at hq
  exact hq.1

theorem capChart_half_target (p : U) (z : E4) (hz : z ∈ (capChart x d n hn p).target) :
    (K).symm z ∈ (capFilledChartAt x d n hn p.val).target := by
  let e := capChart x d n hn p
  let q := e.symm z
  have hq := capChart_original_source x d n hn p q (e.map_target hz)
  have he : K (capFilledChartAt x d n hn p.val q.val) = z :=
    (capChart_value x d n hn p q).symm.trans (e.right_inv hz)
  rw [←he,(K).left_inv]
  exact (capFilledChartAt x d n hn p.val).map_source hq

theorem capSign_locallyConstant (p : U) (z : E4) (hz : z ∈ (capChart x d n hn p).target) :
    ∀ᶠ w in 𝓝 z, capSign x d n p w = capSign x d n p z := by
  have h := (K).continuousAt_symm.eventually
    (GC01.actualFilledCoordinateCalibration_locallyConstant x d n hn p.val
      ((K).symm z) (capChart_half_target x d n hn p z hz))
  filter_upwards [h] with w hw
  exact congrArg Neg.neg hw

theorem capChart_height_pos (p q : U) (hq : q ∈ (capChart x d n hn p).source) :
    0 < (capFilledChartAt x d n hn p.val q.val).val.ofLp 0 := by
  have hs := capChart_original_source x d n hn p q hq
  have hqint : q.val ∈ capInteriorOpen x d n hn := by
    apply capInteriorOpen_of_norm_lt_one x d n hn
    have hqball : (capBranchedProjection x d n q.val).val ∈ Metric.ball (0 : E4) 1 := q.property
    simpa only [Metric.mem_ball,dist_zero_right] using hqball
  have hi := (capInteriorOpen_mem x d n hn q.val).mp hqint
  have he := (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := K) (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 4) p.val) hs).mp hi
  have hsub : ((capFilledChartAt x d n hn p.val).extend K).target ⊆ range K := by
    rw [OpenPartialHomeomorph.extend_target]
    exact inter_subset_right
  have H := interior_mono hsub he
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at H
  exact H

/-- Every actual cap-cap transition retains the prescribed original sign. -/
theorem cap_transition_positive (p q : U) (z : E4)
    (hz : z ∈ ((capChart x d n hn p).symm.trans (capChart x d n hn q)).source) :
    let T := (capChart x d n hn p).symm.trans (capChart x d n hn q)
    0 < capSign x d n q (T z) * (fderiv ℝ T z).det * capSign x d n p z := by
  let e := capChart x d n hn p
  let f := capChart x d n hn q
  let T := e.symm.trans f
  let C := capFilledChartAt x d n hn p.val
  let D := capFilledChartAt x d n hn q.val
  let A := GC01.actualOriginalEuclideanTransition x d n hn p.val q.val
  have heq (v : E4) (hv : v ∈ T.source) : T v = A v := by
    let r := e.symm v
    have hrs : r.val ∈ C.source := capChart_original_source x d n hn p r (e.map_target hv.1)
    have hE : e r = v := e.right_inv hv.1
    have hE' : (K).symm v = C r.val := by
      rw [←hE,capChart_value,(K).left_inv]
    change f r = K (D (C.symm ((K).symm v)))
    rw [hE',C.left_inv hrs]
    exact capChart_value x d n hn q r
  have hd : fderiv ℝ T z = fderiv ℝ A z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [T.open_source.mem_nhds hz] with v hv
    exact heq v hv
  let r := e.symm z
  have hrp := e.map_target hz.1
  have hrq : r ∈ f.source := hz.2
  have hs := capChart_original_source x d n hn p r hrp
  have ht := capChart_original_source x d n hn q r hrq
  have hpos := capChart_height_pos x d n hn p r hrp
  have H := GC01.actualOriginalInteriorTransition_point_positive x d n hn p.val q.val r.val hs ht hpos
  have hz' : K (C r.val) = z := (capChart_value x d n hn p r).symm.trans (e.right_inv hz.1)
  have ht' : K (D r.val) = T z := (capChart_value x d n hn q r).symm
  change 0 < GC01.actualFilledCoordinateCalibration x d n q.val (D r.val) *
    (fderiv ℝ A (K (C r.val))).det * GC01.actualFilledCoordinateCalibration x d n p.val (C r.val) at H
  change 0 < capSign x d n q (T z) * (fderiv ℝ T z).det * capSign x d n p z
  rw [hd,←ht',←hz']
  simpa only [capSign,capPositiveSign,(K).left_inv,neg_mul,mul_neg,neg_neg] using H

theorem tailChart_value (i : OutgoingChartIndex x d n hn × ℝ) (q : Tail) :
    tailChart x d n hn S anchor B i q =
      originalProductCoordinates.symm (outgoingFixedBoundaryChart x d n hn i.1 q.1,q.2.val+i.2) := rfl

theorem tailChart_original_source (i : OutgoingChartIndex x d n hn × ℝ) (q : Tail)
    (hq : q ∈ (tailChart x d n hn S anchor B i).source) :
    q.1 ∈ (outgoingFixedBoundaryChart x d n hn i.1).source := by
  change q ∈ (productOpenInclusion 𝓘(ℝ,BoundaryCoord) (gg40SignedTailTime B.gamma) _).source ∧
    (q.1,q.2.val) ∈ (P037ActualNative.outgoingCylinderChartE4 x d n hn i).source at hq
  have h := hq.2
  rw [P037ActualNative.outgoingCylinderChartE4_source] at h
  exact h.1

theorem tailChart_boundary_target (i : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (tailChart x d n hn S anchor B i).target) :
    (originalProductCoordinates z).1 ∈ (outgoingFixedBoundaryChart x d n hn i.1).target := by
  let e := tailChart x d n hn S anchor B i
  let q := e.symm z
  have hq := tailChart_original_source x d n hn S anchor B i q (e.map_target hz)
  have he : originalProductCoordinates.symm
      (outgoingFixedBoundaryChart x d n hn i.1 q.1,q.2.val+i.2) = z :=
    (tailChart_value x d n hn S anchor B i q).symm.trans (e.right_inv hz)
  rw [←he,ContinuousLinearEquiv.apply_symm_apply]
  exact (outgoingFixedBoundaryChart x d n hn i.1).map_source hq

theorem tailSign_locallyConstant (i : OutgoingChartIndex x d n hn × ℝ) (z : E4)
    (hz : z ∈ (tailChart x d n hn S anchor B i).target) :
    ∀ᶠ w in 𝓝 z, tailSign x d n hn i w = tailSign x d n hn i z := by
  have hz' := tailChart_boundary_target x d n hn S anchor B i z hz
  change (originalProductCoordinates z).1 ∈ (outgoingBoundaryChart x d n hn i.1.val).target at hz'
  rw [outgoingBoundaryChart_target] at hz'
  have hc : Continuous (fun z : E4 => (originalProductCoordinates z).1) :=
    continuous_fst.comp originalProductCoordinates.continuous
  have he := hc.continuousAt.eventually
    (GC01.actualBoundaryCoordinateCalibration_locallyConstant x d n hn i.1.val
      (originalProductCoordinates z).1 hz')
  filter_upwards [he] with w hw
  exact congrArg Neg.neg hw

#print axioms capSign_square
#print axioms capSign_locallyConstant
#print axioms cap_transition_positive
#print axioms tailSign_locallyConstant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingCalibration

#check KnotHolonomy.ContractRevision20261109.SourceMetricHodgeNaturality.metricHodge
#check KnotHolonomy.ContractRevision20261109.SourceMetricHodgeNaturality.metricHodge_eq_in_actual_basis
#check KnotHolonomy.ContractRevision20261109.SourceMetricHodgeNaturality.metricHodge_pullback
#check KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel.orientedHodge_pullback

import Actual916Consumer
import Outgoing911ActualChartDensityV4
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Native911
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceInteriorEuclideanCharts
open GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => capInteriorOpen x d n hn
local notation "Ih" => modelWithCornersEuclideanHalfSpace 4
theorem sc02ChartHeight_pos (p q : M) (hq : q ∈ (sc02Chart x d n hn p).source) :
    0 < (sc02Chart x d n hn p q).ofLp 0 := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  let e := chartAt (EuclideanHalfSpace 4) p.val
  have hs : q.val ∈ e.source := sc02Chart_mem_original_source x d n hn p q hq
  have hi := (capInteriorOpen_mem x d n hn q.val).mp q.property
  have he := (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := Ih) (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 4) p.val) hs).mp hi
  have hsub : (e.extend Ih).target ⊆ range Ih := by
    rw [OpenPartialHomeomorph.extend_target]
    exact inter_subset_right
  have H := interior_mono hsub he
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at H
  exact H

theorem sc02ChartTransition_calibrated (p q : M) (z : E4) :
    let T := (sc02Chart x d n hn p).symm.trans (sc02Chart x d n hn q)
    z ∈ T.source →
    0 < sc02ChartSign x d n hn q (T z) * (fderiv ℝ T z).det * sc02ChartSign x d n hn p z := by
  let := capFilledChartedSpace x d n hn
  let e := sc02Chart x d n hn p
  let f := sc02Chart x d n hn q
  let T := e.symm.trans f
  let C := capFilledChartAt x d n hn p.val
  let D := capFilledChartAt x d n hn q.val
  let A := actualOriginalEuclideanTransition x d n hn p.val q.val
  change z ∈ T.source → _
  intro hz
  have heq (v : E4) (hv : v ∈ T.source) : T v = A v := by
    let r := e.symm v
    have hrs : r.val ∈ C.source := sc02Chart_mem_original_source x d n hn p r (e.map_target hv.1)
    have hE : e r = v := e.right_inv hv.1
    have hE' : (Ih).symm v = C r.val := by
      rw [←hE,sc02Chart_val,(Ih).left_inv]
    change f r = Ih (D (C.symm ((Ih).symm v)))
    rw [hE',C.left_inv hrs]
    exact sc02Chart_val x d n hn q r
  have hd : fderiv ℝ T z = fderiv ℝ A z := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [T.open_source.mem_nhds hz] with v hv
    exact heq v hv
  let r := e.symm z
  have hrp := e.map_target hz.1
  have hrq : r ∈ f.source := hz.2
  have hs : r.val ∈ C.source := sc02Chart_mem_original_source x d n hn p r hrp
  have ht : r.val ∈ D.source := sc02Chart_mem_original_source x d n hn q r hrq
  have hpos : 0 < (C r.val).val.ofLp 0 := sc02ChartHeight_pos x d n hn p r hrp
  have H := actualOriginalInteriorTransition_point_positive x d n hn p.val q.val r.val hs ht hpos
  have hz' : Ih (C r.val) = z := (sc02Chart_val x d n hn p r).symm.trans (e.right_inv hz.1)
  have ht' : Ih (D r.val) = T z := (sc02Chart_val x d n hn q r).symm
  change 0 < actualFilledCoordinateCalibration x d n q.val (D r.val) *
    (fderiv ℝ A (Ih (C r.val))).det * actualFilledCoordinateCalibration x d n p.val (C r.val) at H
  change 0 < sc02ChartSign x d n hn q (T z) * (fderiv ℝ T z).det *
    sc02ChartSign x d n hn p z
  rw [hd,←ht',←hz',sc02ChartSign,sc02ChartSign,(Ih).left_inv,(Ih).left_inv]
  exact H


#print axioms sc02ChartHeight_pos
#print axioms sc02ChartTransition_calibrated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Native911

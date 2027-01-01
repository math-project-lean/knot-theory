import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualChartCalibrationFamily
import Outgoing911CurrentGate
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
open GC03
set_option linter.style.haveILetI false
open GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => capInteriorOpen x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "Ih" => modelWithCornersEuclideanHalfSpace 4

def sc02Chart (p : M) : OpenPartialHomeomorph M E4 := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact chartAt E4 p

def sc02ChartSign (p : M) (z : E4) : ℝ :=
  actualFilledCoordinateCalibration x d n p.val ((Ih).symm z)

theorem sc02ChartSign_square (p : M) (z : E4) :
    sc02ChartSign x d n hn p z ^ 2 = 1 :=
  actualFilledCoordinateCalibration_sq x d n p.val ((Ih).symm z)

theorem sc02Chart_val (p q : M) :
    sc02Chart x d n hn p q = Ih (capFilledChartAt x d n hn p.val q.val) := by
  rfl

theorem sc02Chart_mem_original_source (p q : M) (h : q ∈ (sc02Chart x d n hn p).source) :
    q.val ∈ (capFilledChartAt x d n hn p.val).source := by
  have h' := h.1
  rw [OpenPartialHomeomorph.symm_target] at h'
  change q ∈ ((capFilledChartAt x d n hn p.val).subtypeRestr ⟨p⟩).source at h'
  rw [OpenPartialHomeomorph.subtypeRestr_source] at h'
  exact h' 

theorem sc02Chart_original_half_target (p : M) (z : E4) (h : z ∈ (sc02Chart x d n hn p).target) :
    (Ih).symm z ∈ (capFilledChartAt x d n hn p.val).target := by
  let e := sc02Chart x d n hn p
  let r := e.symm z
  have hr := sc02Chart_mem_original_source x d n hn p r (e.map_target h)
  have he : Ih (capFilledChartAt x d n hn p.val r.val) = z :=
    (sc02Chart_val x d n hn p r).symm.trans (e.right_inv h)
  rw [←he,(Ih).left_inv]
  exact (capFilledChartAt x d n hn p.val).map_source hr

theorem sc02ChartSign_continuous (p : M) :
    ContinuousOn (sc02ChartSign x d n hn p) (sc02Chart x d n hn p).target := by
  intro z hz
  have hnloc := actualFilledCoordinateCalibration_locallyConstant x d n hn p.val
    ((Ih).symm z) (sc02Chart_original_half_target x d n hn p z hz)
  have hcont : ContinuousWithinAt (Ih).symm (range Ih) z := (Ih).continuousOn_symm z
    (by
      let e := sc02Chart x d n hn p
      refine ⟨capFilledChartAt x d n hn p.val (e.symm z).val,?_⟩
      exact (sc02Chart_val x d n hn p (e.symm z)).symm.trans (e.right_inv hz))
  have ht : (sc02Chart x d n hn p).target ⊆ range Ih := by
    intro y hy
    let e := sc02Chart x d n hn p
    exact ⟨capFilledChartAt x d n hn p.val (e.symm y).val,
      (sc02Chart_val x d n hn p (e.symm y)).symm.trans (e.right_inv hy)⟩
  have H := (hcont.mono ht).eventually hnloc
  have hc : ContinuousWithinAt (fun _ : E4 => sc02ChartSign x d n hn p z)
      (sc02Chart x d n hn p).target z := continuousWithinAt_const
  exact hc.congr_of_eventuallyEq H rfl


/-- The original SC02 target sign is read on the same chart and fixed
cap point, not chosen from the derivative of the seam. The minus is the
original outgoing cap calibration, including at axis chart centres. -/
theorem outgoing911_minus_density (r : M) (e:Coord 4 ≃L[ℝ] E4) :
  let j := outgoing877CoordinateChart x d n hn r e
  let w := fun z:Coord 4 => -(sc02ChartSign x d n hn r (e z))
  ContinuousOn w j.source ∧ ∀ z∈j.source, w z≠0 :=by
 letI:=capInteriorEuclideanChartedSpace x d n hn
 intro j w
 constructor
 · apply ContinuousOn.neg
   apply (sc02ChartSign_continuous x d n hn r).comp e.continuous.continuousOn
   intro z hz
   have h:e z∈(outgoing870InverseChartPartial x d n hn r).source:=hz.2
   rw [outgoing870_inverse_chart_source] at h
   let R:=outgoing870ChartPartial x d n hn r
   have hh:=R.map_target h
   change R.symm (e z)∈(extChartAt 𝓘(ℝ,E4) r).source at hh
   rw [extChartAt_source] at hh
   have hit:sc02Chart x d n hn r (R.symm (e z))∈(sc02Chart x d n hn r).target:=(sc02Chart x d n hn r).map_source hh
   change R (R.symm (e z))∈(sc02Chart x d n hn r).target at hit
   have eqR : R (R.symm (e z))=e z := R.right_inv h
   exact eqR ▸ hit
 · intro z _ hz
   have eq:=sc02ChartSign_square x d n hn r (e z)
   change -(sc02ChartSign x d n hn r (e z))=0 at hz
   rw [neg_eq_zero.mp hz] at eq
   norm_num at eq
#print axioms outgoing911_minus_density
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Native911

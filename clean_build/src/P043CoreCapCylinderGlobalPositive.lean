import P043RotationAugmentedMetric
import P043OrientedMetricRechart
import P043RotationNativePullback
import P037GlobalCoordinateCalibration
import P037RefinedHodgeReadout

/-! The actual positive refinement of a globally calibrated native cover
has positive Jacobian into the original global coordinate and pulls back
its unchanged metric. This applies on every native chart, including the
full attached tail. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderGlobalPositive
open P037NativeAtlas P037OrientedCharts P037OrientedMetric P037MetricGluing P037GlobalCalibration P037RefinedHodge
open P043RotationNativeCoordinates
universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {ι : Type u}
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (cal : P037OrientedGeometry.CalibrationData I C)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (g : NativeMetricData (ofDiffeomorphicCover I C covers))
  (L : Diffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
local notation "D" => P037OrientedGeometry.charts I C cal
local notation "cv" => P037OrientedGeometry.charts_cover I C cal covers
local notation "gd" => P037OrientedGeometry.metric I C cal covers g
local notation "R" => localToGlobal I D L


theorem derivative (i : ι×Bool) (z : NativeE 4) (hz : z∈(D i).target) :
    fderiv ℝ (R i) z=(fderiv ℝ (chartGlobal I C L i.1)
      ((signEquiv (m:=4) i.2).symm z)).comp (signEquiv (m:=4) i.2).symm.toContinuousLinearMap := by
  have hr := refined_target_raw I C cal.sign cal.locally_constant i z hz
  have hd := (chartGlobal_smoothAt I C L i.1 _ hr).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp z (signEquiv (m:=4) i.2).symm.hasFDerivAt).fderiv

variable (hsign : ∀i (p : (C i).source),cal.sign i p=sourceSign I C L i p)


include hsign in
theorem positive (i : ι×Bool) (z : NativeE 4) (hz : z∈(D i).target) :
    0 < (fderiv ℝ (R i) z).det := by
  have hi := P037RefinedHodge.refined_target_sign I C cal.sign cal.locally_constant
    (coordinateSign I C L) hsign i z hz
  have hp := coordinateSign_jacobian_pos I C L i.1 ((signEquiv (m:=4) i.2).symm z)
    (refined_target_raw I C cal.sign cal.locally_constant i z hz)
  rw [hi] at hp
  rw [derivative I C cal L i z hz]
  change 0 < ((fderiv ℝ (chartGlobal I C L i.1) ((signEquiv (m:=4) i.2).symm z)).toLinearMap.comp
    (signEquiv (m:=4) i.2).symm.toLinearEquiv.toLinearMap).det
  rw [LinearMap.det_comp,signEquiv_symm_det]
  change 0 < signValue i.2 * (fderiv ℝ (chartGlobal I C L i.1)
    ((signEquiv (m:=4) i.2).symm z)).det at hp
  simpa only [mul_comm] using hp


def tangent (i : ι×Bool) (z : NativeE 4) (hz : z∈(D i).target) :
    NativeE 4≃L[ℝ]NativeE 4 :=
  ((R i).isLocalDiffeomorphAt 𝓘(ℝ,NativeE 4) 𝓘(ℝ,NativeE 4) ∞
    ⟨hz,mem_univ _⟩).mfderivToContinuousLinearEquiv (by simp)

theorem tangent_read (i : ι×Bool) (z : NativeE 4) (hz : z∈(D i).target) :
    (tangent I C cal L i z hz).toContinuousLinearMap=fderiv ℝ (R i) z := by
  rw [tangent,IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe,mfderiv_eq_fderiv]
  rfl

include hsign in
theorem tangent_positive (i : ι×Bool) (z : NativeE 4) (hz : z∈(D i).target) :
    0 < (tangent I C cal L i z hz).toLinearMap.det := by
  change 0 < (tangent I C cal L i z hz).toContinuousLinearMap.det
  rw [tangent_read]
  exact positive I C cal L hsign i z hz


theorem metric (i : ι×Bool) (z : NativeE 4) (hz : z∈(D i).target) (v w : NativeE 4) :
    P043PartialMetricRechart.tensor I C covers g L.toPartialDiffeomorph (R i z)
      (tangent I C cal L i z hz v) (tangent I C cal L i z hz w)=(gd).tensor i z v w := by
  have hh := P043RotationAugmentedMetric.tensor_covariant I D cv gd L
    (.inl i) (.inr ()) z ⟨hz,mem_univ _⟩ v w
  change P043PartialMetricRechart.tensor I D cv gd L.toPartialDiffeomorph (R i z)
    (fderiv ℝ (R i) z v) (fderiv ℝ (R i) z w)=(gd).tensor i z v w at hh
  rw [P043OrientedMetricRechart.chartTensor_read I C cal covers g] at hh
  have hv : tangent I C cal L i z hz v=fderiv ℝ (R i) z v := by
    change (tangent I C cal L i z hz).toContinuousLinearMap v=_
    exact congrArg (fun T : NativeE 4→L[ℝ]NativeE 4=>T v) (tangent_read I C cal L i z hz)
  have hw : tangent I C cal L i z hz w=fderiv ℝ (R i) z w := by
    change (tangent I C cal L i z hz).toContinuousLinearMap w=_
    exact congrArg (fun T : NativeE 4→L[ℝ]NativeE 4=>T w) (tangent_read I C cal L i z hz)
  have he := congrArg₂
    (fun (a b : NativeE 4)=>P043PartialMetricRechart.tensor I C covers g L.toPartialDiffeomorph (R i z) a b)
    hv hw
  exact he.trans hh

#print axioms positive
#print axioms metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderGlobalPositive

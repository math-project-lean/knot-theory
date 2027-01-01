import P053NativeLCIsometry
import P037OrientedGeometry

/-! The actual raw and sign-refined metrics have the same Levi-Civita
connection after the prescribed constant linear sign change. This is
proved from their metric tensors, including the full coordinate law. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set Function Filter Matrix Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedLC
open P037NativeAtlas P037OrientedCharts P037OrientedMetric P037OrientedGeometry
open GC03 GC04 P026LC P053NativeLCIsometry
universe u v w
variable {M ι : Type u} [TopologicalSpace M]
  {EM : Type v} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type w} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM) {m : ℕ} [NeZero m]
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
  (cal : CalibrationData I C)
local notation "Raw" => ofDiffeomorphicCover I C cover
local notation "Plus" => P037OrientedGeometry.atlas I C cal cover
variable (g : NativeMetricData (ofDiffeomorphicCover I C cover))
include g
local notation "G" => P037OrientedGeometry.metric I C cal cover g

 theorem coordinate_covariance (a : ι × Bool) (q : Coord m)
    (hq : (coordinates Plus).symm q ∈ (Plus).domain a) (v w : Coord m) :
    coordinateTensor Raw g a.1 (coordinateMap Plus (signEquiv (m:=m) a.2).symm q)
      (fderiv ℝ (coordinateMap Plus (signEquiv (m:=m) a.2).symm) q v)
      (fderiv ℝ (coordinateMap Plus (signEquiv (m:=m) a.2).symm) q w) =
      coordinateTensor Plus G a q v w := by
  change (g).tensor a.1 ((coordinates Raw).symm (coordinateMap Plus (signEquiv (m:=m) a.2).symm q))
    ((coordinates Raw).symm (fderiv ℝ (coordinateMap Plus (signEquiv (m:=m) a.2).symm) q v))
    ((coordinates Raw).symm (fderiv ℝ (coordinateMap Plus (signEquiv (m:=m) a.2).symm) q w)) = _
  rw [coordinateMap_fderiv Plus ((Plus).domain a) ((Plus).domain_open a)
    (signEquiv (m:=m) a.2).symm (signEquiv (m:=m) a.2).symm.contDiff.contDiffOn q hq]
  simp only [coordinateMap,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [(signEquiv (m:=m) a.2).symm.hasFDerivAt.fderiv]
  rfl

 omit g in
 theorem target_coordinates (a : ι × Bool) (q : Coord m)
    (hq : (coordinates Plus).symm q ∈ (Plus).domain a) :
    (coordinates Raw).symm (coordinateMap Plus (signEquiv (m:=m) a.2).symm q) ∈ (Raw).domain a.1 := by
  change (coordinates Plus).symm (coordinateMap Plus (signEquiv (m:=m) a.2).symm q) ∈ (Raw).domain a.1
  simp only [coordinateMap,ContinuousLinearEquiv.symm_apply_apply]
  exact refined_target_raw I C cal.sign cal.locally_constant a _ hq

 def metricOverlap (a : ι × Bool) (q : Coord m)
    (hq : (coordinates Plus).symm q ∈ (Plus).domain a) :
    MetricOverlapAt (coordinateMetric Plus G a) (coordinateMetric Raw g a.1)
      (coordinateMap Plus (signEquiv (m:=m) a.2).symm) q where
  smooth := coordinateMap_smoothAt Plus ((Plus).domain a) ((Plus).domain_open a)
    (signEquiv (m:=m) a.2).symm (signEquiv (m:=m) a.2).symm.contDiff.contDiffOn q hq
  source_entries := fun b c => (coordinateMetric_smoothAt Plus G a q hq b c).differentiableAt (by simp)
  target_entries := fun b c => (coordinateMetric_smoothAt Raw g a.1 _
    (target_coordinates I C cover cal a q hq) b c).differentiableAt (by simp)
  source_det := (coordinateMetric_posDef Plus G a q hq).det_pos.ne'
  target_det := (coordinateMetric_posDef Raw g a.1 _ (target_coordinates I C cover cal a q hq)).det_pos.ne'
  target_symmetric := by
    have hn := (coordinates Raw).symm.continuousAt.preimage_mem_nhds
      (((Raw).domain_open a.1).mem_nhds (target_coordinates I C cover cal a q hq))
    filter_upwards [hn] with y hy
    exact coordinateMetric_symmetric Raw g a.1 y hy
  pull := by
    have hn := (coordinates Plus).symm.continuousAt.preimage_mem_nhds (((Plus).domain_open a).mem_nhds hq)
    filter_upwards [hn] with y hy
    exact (tensorMatrix_covariant _ _ _ (coordinate_covariance I C cover cal g a y hy)).symm

 theorem nativeLC_change (a : ι × Bool) (z : NativeE m) (hz : z ∈ (Plus).domain a)
    (v w : NativeE m) :
    fderiv ℝ (signEquiv (m:=m) a.2).symm z (nativeLC Plus G a z v w) =
      fderiv ℝ (fderiv ℝ (signEquiv (m:=m) a.2).symm) z v w +
        (show NativeE m from nativeLC Raw g a.1 ((signEquiv (m:=m) a.2).symm z)
          (fderiv ℝ (signEquiv (m:=m) a.2).symm z v)
          (fderiv ℝ (signEquiv (m:=m) a.2).symm z w)) := by
  have hz' : (coordinates Plus).symm (coordinates Plus z) ∈ (Plus).domain a := by simpa using hz
  have h := coordinateLC_change (metricOverlap I C cover cal g a (coordinates Plus z) hz')
    (coordinates Plus v) (coordinates Plus w)
  have he : coordinateLC (coordinateMetric Plus G a) (coordinates Plus z)
      (coordinates Plus v) (coordinates Plus w) = coordinates Plus (nativeLC Plus G a z v w) := by
    rw [nativeLC_apply,ContinuousLinearEquiv.apply_symm_apply]
  rw [he,coordinateMap_fderiv_apply Plus ((Plus).domain a) ((Plus).domain_open a)
      (signEquiv (m:=m) a.2).symm (signEquiv (m:=m) a.2).symm.contDiff.contDiffOn _ hz',
    coordinateMap_hessian Plus ((Plus).domain a) ((Plus).domain_open a)
      (signEquiv (m:=m) a.2).symm (signEquiv (m:=m) a.2).symm.contDiff.contDiffOn _ hz',
    coordinateMap_fderiv_apply Plus ((Plus).domain a) ((Plus).domain_open a)
      (signEquiv (m:=m) a.2).symm (signEquiv (m:=m) a.2).symm.contDiff.contDiffOn _ hz',
    coordinateMap_fderiv_apply Plus ((Plus).domain a) ((Plus).domain_open a)
      (signEquiv (m:=m) a.2).symm (signEquiv (m:=m) a.2).symm.contDiff.contDiffOn _ hz'] at h
  have hraw (p u v : NativeE m) :
      coordinateLC (coordinateMetric Raw g a.1) (coordinates Plus p)
        (coordinates Plus u) (coordinates Plus v) =
        coordinates Plus (nativeLC Raw g a.1 p u v) := by
    change coordinateLC (coordinateMetric Raw g a.1) (coordinates Raw p)
      (coordinates Raw u) (coordinates Raw v) = coordinates Raw (nativeLC Raw g a.1 p u v)
    rw [nativeLC_apply,ContinuousLinearEquiv.apply_symm_apply]
  simp only [coordinateMap,ContinuousLinearEquiv.symm_apply_apply] at h
  erw [hraw,← map_add] at h
  exact (coordinates Plus).injective h

 theorem nativeLC_sign (a : ι × Bool) (z : NativeE m) (hz : z ∈ (Plus).domain a)
    (v w : NativeE m) :
    (signEquiv (m:=m) a.2).symm (nativeLC Plus G a z v w) =
      nativeLC Raw g a.1 ((signEquiv (m:=m) a.2).symm z)
        ((signEquiv (m:=m) a.2).symm v) ((signEquiv (m:=m) a.2).symm w) := by
  have h := nativeLC_change I C cover cal g a z hz v w
  have hd : fderiv ℝ (signEquiv (m:=m) a.2).symm =
      fun _ => (signEquiv (m:=m) a.2).symm.toContinuousLinearMap :=
    funext fun _ => (signEquiv (m:=m) a.2).symm.hasFDerivAt.fderiv
  have hdd : fderiv ℝ (fderiv ℝ ((signEquiv (m:=m) a.2).symm : NativeE m → NativeE m)) z = 0 := by
    rw [hd]
    exact (hasFDerivAt_const (signEquiv (m:=m) a.2).symm.toContinuousLinearMap z).fderiv
  erw [hdd] at h
  simpa only [hd,ContinuousLinearEquiv.coe_coe,_root_.zero_apply,zero_add] using h

#print axioms coordinate_covariance
#print axioms metricOverlap
#print axioms nativeLC_change
#print axioms nativeLC_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedLC
end

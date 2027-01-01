import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02CurvePolygonLength
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02SegmentLength
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem coordinateMetricSpeed_smul (g : CoordinateMetric) (x v : Model 4) (q : ℝ) :
    coordinateMetricSpeed g (x,q • v)=|q| * coordinateMetricSpeed g (x,v) := by
  have hq : g x (q • v) (q • v)=q^2*(g x v v) := by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  change Real.sqrt (g x (q • v) (q • v))=|q| * Real.sqrt (g x v v)
  rw [hq,Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq_eq_abs]

theorem segmentMetricLength_interval (g : CoordinateMetric) (x y : Model 4) :
    segmentMetricLength g x y=∫t in (0:ℝ)..1,coordinateMetricSpeed g (nativeSegment x y t,y-x) := by
  unfold segmentMetricLength coordinateMetricLength
  rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]

theorem affineCurveCell_rescale (f : ℝ→Model 4) (a b u : ℝ) (hab : a<b) :
    affineCurveCell f a b ((b-a)*u+a)=nativeSegment (f a) (f b) u := by
  rw [affineCurveCell_nativeSegment]
  have h : (((b-a)*u+a)-a)/(b-a)=u := by field_simp [ne_of_gt (sub_pos.mpr hab)]
    <;> ring
  rw [h]

/-- The true time-rescaling factor cancels exactly. The actual metric is
unchanged and no unit-Jacobian claim is made. -/
theorem actualCell_integral_length (g : CoordinateMetric) (f : ℝ→Model 4) (a b : ℝ)
    (hab : a<b) :
    (∫s in a..b,coordinateMetricSpeed g (affineCurveCell f a b s,actualChordVelocity f a b)) =
      segmentMetricLength g (f a) (f b) := by
  let F : ℝ→ℝ := fun s=>coordinateMetricSpeed g (affineCurveCell f a b s,actualChordVelocity f a b)
  have hd : b-a≠0 := ne_of_gt (sub_pos.mpr hab)
  have h := intervalIntegral.integral_comp_mul_add (a:=0) (b:=1) (c:=b-a) F hd a
  have hread (u : ℝ) : F ((b-a)*u+a)=
      (b-a)⁻¹*coordinateMetricSpeed g (nativeSegment (f a) (f b) u,f b-f a) := by
    dsimp [F]
    rw [affineCurveCell_rescale f a b u hab]
    change coordinateMetricSpeed g (_, (b-a)⁻¹ • (f b-f a))=_
    rw [coordinateMetricSpeed_smul,abs_of_pos (inv_pos.mpr (sub_pos.mpr hab))]
  simp only [hread,mul_zero,zero_add,mul_one,sub_add_cancel,smul_eq_mul] at h
  rw [intervalIntegral.integral_const_mul,←segmentMetricLength_interval] at h
  exact (mul_left_cancel₀ (inv_ne_zero hd) h).symm

theorem actualMeshPosition_initial (f : ℝ→Model 4) (n : ℕ) : actualMeshPosition f n 0=f 0 := by
  simp [actualMeshPosition,affineCurveCell,meshLeft]

theorem actualMeshPosition_terminal (f : ℝ→Model 4) (n : ℕ) : actualMeshPosition f n 1=f 1 := by
  have h : meshLeft n 1=1 := by
    simp [meshLeft,ne_of_gt (show (0:ℝ)<(n:ℝ)+1 by positivity)]
  simp [actualMeshPosition,affineCurveCell,h]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualCell_integral_length
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualMeshPosition_terminal

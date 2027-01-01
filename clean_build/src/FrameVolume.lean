import KnotHolonomy.ContractRevision20261109.SourceMetricDensityPullback
import ChartPulse

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000

open scoped Matrix

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram SourceMetricDensityPullback

private abbrev e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

theorem frame_det_read (R : Frame4) :
    (e.toMatrix (fun i => R (e i))).det = LinearMap.det R.toLinearEquiv.toLinearMap := by
  have hMatrix : e.toMatrix (fun i => R (e i)) =
      LinearMap.toMatrix e e R.toLinearEquiv.toLinearMap := by
    ext j k
    rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply] <;> rfl
  exact (congrArg Matrix.det hMatrix).trans (LinearMap.det_toMatrix e R.toLinearEquiv.toLinearMap)

theorem pull_volume (G : Plane →L[ℝ] Plane →L[ℝ] ℝ) (L : Frame4) :
    Real.sqrt (Matrix.of (fun j k : Fin 4 => G (L (e j)) (L (e k)))).det =
      |LinearMap.det L.toLinearEquiv.toLinearMap| * Real.sqrt (metricGram e G).det := by
  have hGram : metricGram e (metricLinearPullback L.toContinuousLinearMap G) =
      Matrix.of (fun j k : Fin 4 => G (L (e j)) (L (e k))) := rfl
  have hBasis : metricBasisMatrix e L.toContinuousLinearMap = e.toMatrix (fun i => L (e i)) := by
    ext j k
    rw [Module.Basis.toMatrix_apply] <;> rfl
  have hDet := metricGram_linearPullback_det e L.toContinuousLinearMap G
  rw [hGram, hBasis, frame_det_read L] at hDet
  rw [hDet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem volume_frame (G : Plane →L[ℝ] Plane →L[ℝ] ℝ) (R : Frame4)
    (h : ∀ v w, inner ℝ (R.symm v) (R.symm w) = G v w) :
    volumeFactor R = Real.sqrt (metricGram e G).det := by
  have hGram : Matrix.of (fun j k : Fin 4 => G (R (e j)) (R (e k))) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext j k
    change G (R (e j)) (R (e k)) = (1 : Matrix (Fin 4) (Fin 4) ℝ) j k
    calc
      _ = inner ℝ (e j) (e k) := by
        simpa only [R.symm_apply_apply] using (h (R (e j)) (R (e k))).symm
      _ = _ := by
        rw [Matrix.one_apply]
        exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal) j k
  have hVolume := pull_volume G R
  rw [hGram, Matrix.det_one, Real.sqrt_one] at hVolume
  let r := |LinearMap.det R.toLinearEquiv.toLinearMap|
  have hr : r ≠ 0 := abs_ne_zero.mpr R.toLinearEquiv.isUnit_det'.ne_zero
  change r⁻¹ = Real.sqrt (metricGram e G).det
  calc
    _ = r⁻¹ * 1 := (mul_one _).symm
    _ = r⁻¹ * (r * Real.sqrt (metricGram e G).det) :=
      congrArg (fun c : ℝ => r⁻¹ * c) hVolume
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]

#print axioms volume_frame
#print axioms frame_det_read
#print axioms pull_volume

end Knot036.Chart
end

import MetricDen036
import CapFrames036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Knot036.Tail

open scoped Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261109
open SourcePositiveMetricGram
open SourceMetricDensityPullback

local notation "bb" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

private theorem orthonormal_density (G : Metric4) (A : Plane →L[ℝ] Plane)
    (h : ∀ i j, G (A (unit i)) (A (unit j)) = if i = j then 1 else 0) :
    |A.det| * density4 G = 1 := by
  have hGram : SourcePositiveMetricGram.metricGram bb (metricLinearPullback A G) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change G (A (bb i)) (A (bb j)) = _
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact h i j
  have hDensity : density4 (metricLinearPullback A G) = 1 := by
    unfold density4 metricDensity
    rw [hGram, Matrix.det_one, Real.sqrt_one]
  rw [density4_pull A _ G (fun _ _ => rfl)] at hDensity
  exact hDensity

/-- The densities determined by two orthonormal frame readings differ
by the absolute determinant of their linear coordinate change. -/
theorem frame_density (G : Metric4) (R S : Frame4) (L : Plane →L[ℝ] Plane)
    (h : ∀ i j, G (frameVector S i) (frameVector S j) = if i = j then 1 else 0)
    (k : ∀ i j, G (L (frameVector R i)) (L (frameVector R j)) = if i = j then 1 else 0)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hr' : r * R.toContinuousLinearMap.det = 1) (hs' : s * S.toContinuousLinearMap.det = 1) :
    r = |L.det| * s := by
  have hRdet : 0 < R.toContinuousLinearMap.det := by
    have hq : R.toContinuousLinearMap.det = 1 / r :=
      (eq_div_iff hr.ne').mpr (by rw [mul_comm]; exact hr')
    rw [hq]
    exact div_pos zero_lt_one hr
  have hSdet : 0 < S.toContinuousLinearMap.det := by
    have hq : S.toContinuousLinearMap.det = 1 / s :=
      (eq_div_iff hs.ne').mpr (by rw [mul_comm]; exact hs')
    rw [hq]
    exact div_pos zero_lt_one hs
  have hSvol := orthonormal_density G S.toContinuousLinearMap h
  rw [abs_of_pos hSdet] at hSvol
  have hsDensity : density4 G = s := by
    apply mul_right_cancel₀ hSdet.ne'
    calc
      _ = S.toContinuousLinearMap.det * density4 G := mul_comm _ _
      _ = 1 := hSvol
      _ = _ := hs'.symm
  have hLvol := orthonormal_density G (L.comp R.toContinuousLinearMap) k
  have hcomp : (L.comp R.toContinuousLinearMap).det = L.det * R.toContinuousLinearMap.det :=
    LinearMap.det_comp L.toLinearMap R.toContinuousLinearMap.toLinearMap
  rw [hcomp, abs_mul, abs_of_pos hRdet, hsDensity] at hLvol
  apply mul_right_cancel₀ hRdet.ne'
  calc
    _ = 1 := hr'
    _ = (|L.det| * R.toContinuousLinearMap.det) * s := hLvol.symm
    _ = _ := by ring

#print axioms frame_density

end Knot036.Tail

import NativeSites036
import SheetPartition036
import PositiveZero036
import GlueSurface036
import ActualSourcePieces036
import SheetFrame036
import SourceHue036
import SelectedSign036
import OrientationScalar036
import RegularizedBoundary036
import TargetRealize
import NeutralFourier036
import AtlasFrame036
import RawDensity036

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem inverse_read (P W : Axis2 → Axis2) (x : Axis2)
    (hP : ContinuousAt P x) (hW : ContDiffAt ℝ ∞ W (P x))
    (hi : Function.Bijective (fderiv ℝ W (P x)))
    (hw : ∀ᶠ y in 𝓝 x, W (P y) = y) :
    ContDiffAt ℝ ∞ P x ∧ Function.Bijective (fderiv ℝ P x) ∧
      (fderiv ℝ W (P x)).comp (fderiv ℝ P x) = ContinuousLinearMap.id ℝ Axis2 := by
  let L : Axis2 ≃L[ℝ] Axis2 :=
    (LinearEquiv.ofBijective (fderiv ℝ W (P x)).toLinearMap hi).toContinuousLinearEquiv
  have hWD : HasFDerivAt W L.toContinuousLinearMap (P x) := by
    change HasFDerivAt W (fderiv ℝ W (P x)) (P x)
    exact (hW.differentiableAt (by simp)).hasFDerivAt
  have hN : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hStrict : HasStrictFDerivAt W L.toContinuousLinearMap (P x) :=
    hW.hasStrictFDerivAt' hWD hN
  let F := hStrict.localInverse W L (P x)
  have hwx : W (P x) = x := hw.self_of_nhds
  have hLeft : ∀ᶠ y in 𝓝 (P x), F (W y) = y := hStrict.eventually_left_inverse
  have hGerm : P =ᶠ[𝓝 x] F := by
    filter_upwards [hP.tendsto.eventually hLeft, hw] with y hy hy'
    rw [hy'] at hy
    exact hy.symm
  have hF : ContDiffAt ℝ ∞ F x := by
    have h : ContDiffAt ℝ ∞ F (W (P x)) := hW.to_localInverse hWD hN
    simpa only [hwx] using h
  have hFD : HasFDerivAt F L.symm.toContinuousLinearMap x := by
    have h : HasFDerivAt F L.symm.toContinuousLinearMap (W (P x)) :=
      hStrict.to_localInverse.hasFDerivAt
    simpa only [hwx] using h
  have hDerivative : fderiv ℝ P x = L.symm.toContinuousLinearMap :=
    (hGerm.fderiv_eq (𝕜 := ℝ)).trans hFD.fderiv
  refine ⟨hF.congr_of_eventuallyEq hGerm, ?_, ?_⟩
  · rw [hDerivative]
    exact L.symm.bijective
  · rw [hDerivative]
    apply ContinuousLinearMap.ext
    intro u
    exact L.apply_symm_apply u

theorem tangent_read (f g P W : Axis2 → Axis2) (R : Plane → Frame4) (x : Axis2) (a : ℝ)
    (hR : ContDiffAt ℝ ∞ (frameInv R) (axisBase x))
    (ha : axisFrame (R (axisBase x)) a) (hj : 0 < axisDet (R (axisBase x)))
    (hg : ContDiffAt ℝ ∞ g (P x)) (hP : ContinuousAt P x)
    (hW : ContDiffAt ℝ ∞ W (P x)) (hi : Function.Bijective (fderiv ℝ W (P x)))
    (hw : ∀ᶠ y in 𝓝 x, W (P y) = y)
    (he : ∀ᶠ y in 𝓝 x, f y = axisCoframe (R (axisBase y)) (fderiv ℝ W (P y) (g (P y))))
    (hr : g (P x) = 0 → Function.Bijective (fderiv ℝ g (P x))) :
    ContDiffAt ℝ ∞ f x ∧ (f x = 0 ↔ g (P x) = 0) ∧
      (f x = 0 → Function.Bijective (fderiv ℝ f x) ∧ jacSign f x = jacSign g (P x)) := by
  obtain ⟨hPs, hPd, hWInv⟩ := inverse_read P W x hP hW hi hw
  let C (y : Axis2) := axisCoframe (R (axisBase y))
  let B (y : Axis2) := fderiv ℝ W (P y)
  let A (y : Axis2) := (C y).comp (B y)
  have hC : ContDiffAt ℝ ∞ C x := axis_coframe_smooth R x hR
  have hWD : ContDiffAt ℝ ∞ (fderiv ℝ W) (P x) := hW.fderiv_right (m := ∞) (by simp)
  have hB : ContDiffAt ℝ ∞ B x := hWD.comp x hPs
  have hA : ContDiffAt ℝ ∞ A x := hC.clm_comp hB
  have hPos : 0 < (C x).det := axis_coframe_pos (R (axisBase x)) a ha hj
  have hCBij : Function.Bijective (C x) :=
    (Module.End.isUnit_iff (C x).toLinearMap).mp
      ((LinearMap.isUnit_iff_isUnit_det (C x).toLinearMap).mpr (isUnit_iff_ne_zero.mpr hPos.ne'))
  have hABij : Function.Bijective (A x) := hCBij.comp hi
  have hWDdet : (B x).det * (fderiv ℝ P x).det = 1 := by
    calc
      _ = ((B x).comp (fderiv ℝ P x)).det :=
        (LinearMap.det_comp (B x).toLinearMap (fderiv ℝ P x).toLinearMap).symm
      _ = _ := (congrArg (fun L : Axis2 →L[ℝ] Axis2 => L.det) hWInv).trans LinearMap.det_id
  have hADet : (A x).det = (C x).det * (B x).det :=
    LinearMap.det_comp (C x).toLinearMap (B x).toLinearMap
  have hJ : 0 < (A x).det * (fderiv ℝ P x).det := by
    rw [hADet, mul_assoc, hWDdet, mul_one]
    exact hPos
  exact positive_zero_change f g P A x hg hPs hA he hABij hPd hJ hr

#print axioms inverse_read
#print axioms tangent_read

end Knot036.Chart

end


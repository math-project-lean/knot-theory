import RegularRoot036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open Filter
open Topology
open scoped ContDiff

namespace Knot036.Chart

theorem positive_zero_change (f g P : Axis2 → Axis2)
    (Q : Axis2 → Axis2 →L[ℝ] Axis2) (x : Axis2)
    (hg : ContDiffAt ℝ ∞ g (P x)) (hP : ContDiffAt ℝ ∞ P x)
    (hQ : ContDiffAt ℝ ∞ Q x)
    (he : ∀ᶠ y in 𝓝 x, f y = Q y (g (P y)))
    (hi : Function.Bijective (Q x)) (hp : Function.Bijective (fderiv ℝ P x))
    (hs : 0 < (Q x).det * (fderiv ℝ P x).det)
    (hr : g (P x) = 0 → Function.Bijective (fderiv ℝ g (P x))) :
    ContDiffAt ℝ ∞ f x ∧ (f x = 0 ↔ g (P x) = 0) ∧
      (f x = 0 → Function.Bijective (fderiv ℝ f x) ∧ jacSign f x = jacSign g (P x)) := by
  let G (y : Axis2) := g (P y)
  let H (y : Axis2) := Q y (G y)
  have hGerm : f =ᶠ[𝓝 x] H := he
  have hH : ContDiffAt ℝ ∞ H x := hQ.clm_apply (hg.comp x hP)
  have hZero : f x = 0 ↔ g (P x) = 0 := by
    have hValue : f x = Q x (g (P x)) := hGerm.eq_of_nhds
    rw [hValue]
    constructor
    · intro hz
      exact hi.1 (hz.trans (map_zero (Q x)).symm)
    · intro hz
      rw [hz, map_zero]
  refine ⟨hH.congr_of_eventuallyEq hGerm, hZero, ?_⟩
  intro hRoot
  have hRootG := hZero.mp hRoot
  let A := fderiv ℝ P x
  let B := fderiv ℝ g (P x)
  have hInner : HasFDerivAt G (B.comp A) x :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp x
      (hP.differentiableAt (by simp)).hasFDerivAt
  have hOuter : HasFDerivAt H ((Q x).comp (B.comp A) + (fderiv ℝ Q x).flip (G x)) x :=
    (hQ.differentiableAt (by simp)).hasFDerivAt.clm_apply hInner
  have hDG : G x = 0 := hRootG
  have hD : fderiv ℝ f x = (Q x).comp (B.comp A) := by
    simpa only [hDG, map_zero, add_zero] using
      (hGerm.fderiv_eq (𝕜 := ℝ)).trans hOuter.fderiv
  constructor
  · rw [hD]
    exact hi.comp ((hr hRootG).comp hp)
  · have hDet : (fderiv ℝ f x).det = ((Q x).det * A.det) * B.det := by
      rw [hD]
      change LinearMap.det ((Q x).toLinearMap.comp (B.toLinearMap.comp A.toLinearMap)) = _
      rw [LinearMap.det_comp, LinearMap.det_comp]
      change (Q x).det * (B.det * A.det) = ((Q x).det * A.det) * B.det
      ring
    have hPos : 0 < (fderiv ℝ f x).det ↔ 0 < (fderiv ℝ g (P x)).det := by
      rw [hDet]
      exact mul_pos_iff_of_pos_left hs
    simp only [jacSign, hPos]

#print axioms positive_zero_change

end Knot036.Chart

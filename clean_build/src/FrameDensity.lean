import FramePull
import DetCurve
import PlaneEntries

noncomputable section

open Filter
open Topology
open scoped Matrix

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

theorem half_trace (Γ : Connection Plane) (R : Plane → Frame4) (z : Plane)
    (hR : DifferentiableAt ℝ (frameMap R) z)
    (hs : ∀ v, (frameConn Γ R z v).adjoint = -(frameConn Γ R z v))
    (h : Plane → ℝ) (hd : DifferentiableAt ℝ h z) (h0 : h z ≠ 0) (c : ℝ) (hc : c ≠ 0)
    (he : ∀ᶠ y in 𝓝 z, h y ^ 2 * (planeMatrix (frameMap R y)).det = c) (v : Plane) :
    2 * fderiv ℝ h z v = h z * (planeMatrix (Γ z v)).trace := by
  let q : ℝ → Plane := fun t => z + t • v
  let F := planeMatrix (frameMap R z)
  let B := planeMatrix (frameConn Γ R z v)
  let G := planeMatrix (Γ z v)
  let M : ℝ → Spin := fun t => planeMatrix (frameMap R (q t))
  have hLine : HasDerivAt q v 0 := by
    simpa only [q, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hLine0 : q 0 = z := by simp [q]
  have hM0 : M 0 = F := by simp only [M, hLine0, F]
  have hInv : frameMap R z * frameInv R z = 1 := by
    apply ContinuousLinearMap.ext
    intro w
    exact (R z).apply_symm_apply w
  have hCompat : frameMap R z * frameConn Γ R z v =
      fderiv ℝ (frameMap R) z v + Γ z v * frameMap R z := by
    rw [frameConn_apply, ← mul_assoc, hInv, one_mul]
  have hFrame : fderiv ℝ (frameMap R) z v = frameMap R z * frameConn Γ R z v -
      Γ z v * frameMap R z := eq_sub_of_add_eq hCompat.symm
  have hMatrix : planeMatrix (fderiv ℝ (frameMap R) z v) = F * B - G * F := by
    simp only [hFrame, planeMatrix_sub, planeMatrix_mul, F, B, G]
  have hAlong : HasDerivAt (fun t => frameMap R (q t)) (fderiv ℝ (frameMap R) z v) 0 :=
    hR.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hLine0.symm
  have hEntry (i j : Fin 4) :
      HasDerivAt (fun t => M t i j) ((F * B - G * F) i j) 0 := by
    let L : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Plane (unit j))
    have hRead : L (fderiv ℝ (frameMap R) z v) = (F * B - G * F) i j :=
      congrArg (fun X : Spin => X i j) hMatrix
    exact (L.hasFDerivAt.comp_hasDerivAt 0 hAlong).congr_deriv hRead
  have hJac := jacobi_curve M F B G hM0 hEntry
  have hSkew : Bᵀ = -B := by
    dsimp only [B]
    rw [← planeMatrix_adjoint, hs v, planeMatrix_neg]
  have hTrace : B.trace = 0 := by
    have hNeg : B.trace = -B.trace := by
      calc
        _ = (Bᵀ).trace := (Matrix.trace_transpose B).symm
        _ = _ := by rw [hSkew, Matrix.trace_neg]
    linarith only [hNeg]
  have he' : (fun y => h y ^ 2 * (planeMatrix (frameMap R y)).det) =ᶠ[𝓝 z]
      (fun _ => c) := he
  have hValue : h z ^ 2 * F.det = c := he'.eq_of_nhds
  have hDet : F.det ≠ 0 := by
    intro hZero
    exact hc (by simpa only [hZero, mul_zero] using hValue.symm)
  have hQ : Tendsto q (𝓝 (0 : ℝ)) (𝓝 z) := by
    simpa only [hLine0] using hLine.continuousAt.tendsto
  have hConst : HasDerivAt (fun t => h (q t) ^ 2 * (M t).det) 0 0 :=
    (hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq (hQ.eventually he)
  have hTime : HasDerivAt (fun t => h (q t)) (fderiv ℝ h z v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hLine0.symm
  have hProd := (hTime.fun_pow 2).fun_mul hJac
  have hZero : (2 * h z * fderiv ℝ h z v) * F.det + h z ^ 2 * (F.det * (0 - G.trace)) = 0 := by
    simpa only [hLine0, hM0, hTrace, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one] using
      hProd.deriv.symm.trans hConst.deriv
  have hFactor : (h z * F.det) * (2 * fderiv ℝ h z v - h z * G.trace) = 0 := by
    calc
      _ = (2 * h z * fderiv ℝ h z v) * F.det + h z ^ 2 * (F.det * (0 - G.trace)) := by ring
      _ = _ := hZero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_left (mul_ne_zero h0 hDet))

#print axioms half_trace

end Knot036.Chart
end

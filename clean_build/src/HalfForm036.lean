import NativeKoszul
import FixedColour
import ActualJacobian
import FrameDensity
import TwinConnection

noncomputable section

open Set
open Filter
open Topology
open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

def logHalf (h : Plane → ℝ) : ScalarForm :=
  fun z => (-((h z)⁻¹ : ℝ)) • fderiv ℝ h z

private theorem logHalf_read (h : Plane → ℝ) (z : Plane) (hd : DifferentiableAt ℝ h z)
    (h0 : h z ≠ 0) : logHalf h z = fderiv ℝ (fun y => -Real.log (h y)) z := by
  unfold logHalf
  rw [neg_smul]
  exact ((hd.hasFDerivAt.log h0).neg.fderiv).symm

private theorem logHalf_germ (h : Plane → ℝ) (U : Set Plane) (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) (h0 : ∀ z ∈ U, h z ≠ 0) (z : Plane) (hz : z ∈ U) :
    logHalf h =ᶠ[𝓝 z] fderiv ℝ (fun y => -Real.log (h y)) :=
  (hU.eventually_mem hz).mono (fun y hy => logHalf_read h y
    ((hh.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) (h0 y hy))

theorem logHalf_smooth (h : Plane → ℝ) (U : Set Plane) (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) (h0 : ∀ z ∈ U, h z ≠ 0) :
    ContDiffOn ℝ ∞ (logHalf h) U := by
  have hF : ContDiffOn ℝ ∞ (fun y => -Real.log (h y)) U := (hh.log h0).neg
  intro z hz
  have hDeriv := (hF.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
  exact (hDeriv.congr_of_eventuallyEq (logHalf_germ h U hU hh h0 z hz)).contDiffWithinAt

theorem logHalf_flat (h : Plane → ℝ) (U : Set Plane) (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) (h0 : ∀ z ∈ U, h z ≠ 0) : flatScalar (logHalf h) U := by
  have hF : ContDiffOn ℝ ∞ (fun y => -Real.log (h y)) U := (hh.log h0).neg
  intro z hz v w
  rw [(logHalf_germ h U hU hh h0 z hz).fderiv_eq (𝕜 := ℝ)]
  exact (hF.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp) v w

theorem frame_half (Γ : Connection Plane) (R : Plane → Frame4) (h : Plane → ℝ)
    (U : Set Plane) (hU : IsOpen U) (hR : ContDiffOn ℝ ∞ (frameMap R) U)
    (hs : ∀ z ∈ U, ∀ v, (frameConn Γ R z v).adjoint = -(frameConn Γ R z v))
    (hd : ContDiffOn ℝ ∞ h U) (h0 : ∀ z ∈ U, h z ≠ 0) (c : ℝ) (hc : c ≠ 0)
    (he : ∀ z ∈ U, h z ^ 2 * (planeMatrix (frameMap R z)).det = c) :
    halfCorrection Γ (logHalf h) U := by
  intro z hz v
  have hNear := hU.mem_nhds hz
  have hEvent : ∀ᶠ y in 𝓝 z, h y ^ 2 * (planeMatrix (frameMap R y)).det = c :=
    (hU.eventually_mem hz).mono (fun y hy => he y hy)
  have hTrace := half_trace Γ R z ((hR.contDiffAt hNear).differentiableAt (by simp))
    (hs z hz) h ((hd.contDiffAt hNear).differentiableAt (by simp)) (h0 z hz) c hc hEvent v
  change 2 * (logHalf h z) v = -(planeMatrix (Γ z v)).trace
  calc
    _ = -(h z)⁻¹ * (2 * fderiv ℝ h z v) := by
      simp only [logHalf, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      rw [hTrace, ← mul_assoc, neg_mul, inv_mul_cancel₀ (h0 z hz), neg_one_mul]

#print axioms logHalf
#print axioms logHalf_smooth
#print axioms logHalf_flat
#print axioms frame_half

end Knot036.Chart
end

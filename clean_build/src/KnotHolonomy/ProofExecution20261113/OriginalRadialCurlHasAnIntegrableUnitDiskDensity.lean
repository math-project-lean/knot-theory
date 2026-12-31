import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set MeasureTheory Filter
open scoped _root_.Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient

namespace KnotHolonomy.ProofExecution20261113.OriginalRadialCurlHasAnIntegrableUnitDiskDensity

universe u

theorem the_actual_radial_curl_has_an_integrable_unit_disk_density :
  ∀ (ψ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ ψ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ t = 0) →
    0 < R → ψ R = 1 →
    let D := Metric.closedBall (0 : ℂ) 1
    let k := fun z : ℂ => R ^ 2 * (deriv ψ (R * ‖z‖) / (R * ‖z‖))
    Continuous k ∧ (∀ᶠ z in 𝓝 (0 : ℂ), k z = 0) ∧
      (∀ z z' : ℂ, ‖z'‖ = ‖z‖ → k z' = k z) ∧
      IntegrableOn k D volume ∧ (∫ z in D, k z) = 2 * Real.pi := by
  intro ψ R hψ hzero hR htop D k
  have h0 : ψ 0 = 0 := hzero.self_of_nhds
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), deriv ψ t = 0 := by
    filter_upwards [hzero.eventually_nhds] with t ht
    have he : ψ =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := ht
    exact he.deriv_eq.trans (deriv_const _ _)
  have hr : Continuous (fun z : ℂ => R * ‖z‖) := continuous_const.mul continuous_norm
  have hz : ∀ᶠ z in 𝓝 (0 : ℂ), k z = 0 := by
    have ht : Tendsto (fun z : ℂ => R * ‖z‖) (𝓝 0) (𝓝 0) := by
      simpa using hr.tendsto 0
    filter_upwards [ht.eventually hd] with z h
    simp only [k,h,zero_div,mul_zero]
  have hc : Continuous k := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z = 0
    · subst z
      exact (continuousAt_const (y := (0 : ℝ))).congr
        (show (fun _ => (0 : ℝ)) =ᶠ[𝓝 (0 : ℂ)] k from EventuallyEq.symm hz)
    · exact continuousAt_const.mul
        (((hψ.continuous_deriv (by simp)).comp hr).continuousAt.div hr.continuousAt
          (mul_ne_zero hR.ne' (norm_ne_zero_iff.mpr h)))
  refine ⟨hc,hz,?_,hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _),?_⟩
  · intro z z' he
    simp only [k,he]
  · exact (scaled_normal_disk_integral_of_radial_curl ψ hψ R hR).trans
      (by rw [htop,h0,sub_zero,mul_one])

private theorem checkedExpected :
  ∀ (ψ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ ψ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ t = 0) →
    0 < R → ψ R = 1 →
    let D := Metric.closedBall (0 : ℂ) 1
    let k := fun z : ℂ => R ^ 2 * (deriv ψ (R * ‖z‖) / (R * ‖z‖))
    Continuous k ∧ (∀ᶠ z in 𝓝 (0 : ℂ), k z = 0) ∧
      (∀ z z' : ℂ, ‖z'‖ = ‖z‖ → k z' = k z) ∧
      IntegrableOn k D volume ∧ (∫ z in D, k z) = 2 * Real.pi := the_actual_radial_curl_has_an_integrable_unit_disk_density

end KnotHolonomy.ProofExecution20261113.OriginalRadialCurlHasAnIntegrableUnitDiskDensity

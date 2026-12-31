import KnotHolonomy.ProofExecution20261113.OriginalRadialCurlHasAnIntegrableUnitDiskDensity
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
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
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalRadialCurlHasAnIntegrableUnitDiskDensity
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalRadialCurlPairsWithTheProperSourceMeasure

universe u

private theorem product_density {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (ν : Measure ℂ) [SFinite ν]
    (f : X → ℝ) (omega : ℝ) (k : ℂ → ℝ) (hf : Integrable f μ) (hk : Integrable k ν)
    (hval : (∫ z, k z ∂ν) = 2 * Real.pi)
    (hsym : ∀ z z' : ℂ, ‖z'‖ = ‖z‖ → k z' = k z) :
    let F := fun x : X × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    (∀ p (z z' : ℂ), ‖z'‖ = ‖z‖ → F (p,z') = F (p,z)) ∧
    (∀ O : X → ℂ ≃ₗᵢ[ℝ] ℂ, ∀ p z, F (p,O p z) = F (p,z)) ∧
    (∀ p, Integrable (fun z => F (p,z)) ν ∧
      (∫ z, F (p,z) ∂ν) = omega / (2 * Real.pi) * f p) ∧
    Integrable F (μ.prod ν) ∧
    (∫ x, F x ∂μ.prod ν) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
    ∀ P : ℝ, (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * P →
      -(∫ x, F x ∂μ.prod ν) = 4 * P * omega ^ 2 := by
  intro F
  have hpt (p : X) : Integrable (fun z => F (p,z)) ν ∧
      (∫ z, F (p,z) ∂ν) = omega / (2 * Real.pi) * f p := by
    refine ⟨hk.const_mul (f p * omega / (4 * Real.pi ^ 2)),?_⟩
    change (∫ z, f p * omega / (4 * Real.pi ^ 2) * k z ∂ν) = _
    rw [integral_const_mul,hval]
    field_simp [Real.pi_ne_zero]
    ring
  have hprod : Integrable F (μ.prod ν) :=
    ((hf.mul_const omega).div_const (4 * Real.pi ^ 2)).mul_prod hk
  have hi : (∫ x, F x ∂μ.prod ν) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) := by
    rw [integral_prod F hprod]
    simp_rw [fun p => (hpt p).2]
    exact integral_const_mul _ _
  have hrot (p : X) (z z' : ℂ) (he : ‖z'‖ = ‖z‖) : F (p,z') = F (p,z) := by
    simp only [F,hsym z z' he]
  refine ⟨hrot,fun O p z => hrot p z _ ((O p).norm_map z),hpt,hprod,hi,?_⟩
  intro P h
  rw [hi,h]
  field_simp [Real.pi_ne_zero]
  ring

theorem the_radial_curl_pairs_with_the_actual_proper_source_measure :
  ∀ {K : Representative} (d : ImmersedDisk K)
      (f : PuncturedSource d → ℝ) (omega : ℝ) (ψ : ℝ → ℝ) (R : ℝ),
    Integrable f (properSourceAreaMeasure d) → ContDiff ℝ ∞ ψ →
    (∀ᶠ t in 𝓝 (0 : ℝ), ψ t = 0) → 0 < R → ψ R = 1 →
    let μ := properSourceAreaMeasure d
    let D := Metric.closedBall (0 : ℂ) 1
    let ν := (volume : Measure ℂ).restrict D
    let k := fun z : ℂ => R ^ 2 * (deriv ψ (R * ‖z‖) / (R * ‖z‖))
    let F := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    (∀ p (z z' : ℂ), ‖z'‖ = ‖z‖ → F (p,z') = F (p,z)) ∧
    (∀ O : PuncturedSource d → ℂ ≃ₗᵢ[ℝ] ℂ, ∀ p z, F (p,O p z) = F (p,z)) ∧
    (∀ p, Integrable (fun z => F (p,z)) ν ∧
      (∫ z, F (p,z) ∂ν) = omega / (2 * Real.pi) * f p) ∧
    Integrable F (μ.prod ν) ∧
    (∫ x, F x ∂μ.prod ν) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
    ∀ P : ℝ, (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * P →
      -(∫ x, F x ∂μ.prod ν) = 4 * P * omega ^ 2 := by
  intro K d f omega ψ R hf hψ hzero hR htop μ D ν k
  have : SigmaFinite μ := by
    apply SigmaFinite.of_map μ
      (measurable_subtype_coe.aemeasurable : AEMeasurable (Subtype.val : PuncturedSource d → E2) μ)
    rw [show μ = properSourceAreaMeasure d from rfl,
      actual_current_source_measure_pushes_to_its_literal_punctured_plane d]
    infer_instance
  obtain ⟨_,_,hsym,hk,hval⟩ :=
    the_actual_radial_curl_has_an_integrable_unit_disk_density ψ R hψ hzero hR htop
  exact product_density μ ν f omega k hf hk hval hsym

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K)
      (f : PuncturedSource d → ℝ) (omega : ℝ) (ψ : ℝ → ℝ) (R : ℝ),
    Integrable f (properSourceAreaMeasure d) → ContDiff ℝ ∞ ψ →
    (∀ᶠ t in 𝓝 (0 : ℝ), ψ t = 0) → 0 < R → ψ R = 1 →
    let μ := properSourceAreaMeasure d
    let D := Metric.closedBall (0 : ℂ) 1
    let ν := (volume : Measure ℂ).restrict D
    let k := fun z : ℂ => R ^ 2 * (deriv ψ (R * ‖z‖) / (R * ‖z‖))
    let F := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    (∀ p (z z' : ℂ), ‖z'‖ = ‖z‖ → F (p,z') = F (p,z)) ∧
    (∀ O : PuncturedSource d → ℂ ≃ₗᵢ[ℝ] ℂ, ∀ p z, F (p,O p z) = F (p,z)) ∧
    (∀ p, Integrable (fun z => F (p,z)) ν ∧
      (∫ z, F (p,z) ∂ν) = omega / (2 * Real.pi) * f p) ∧
    Integrable F (μ.prod ν) ∧
    (∫ x, F x ∂μ.prod ν) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
    ∀ P : ℝ, (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * P →
      -(∫ x, F x ∂μ.prod ν) = 4 * P * omega ^ 2 := the_radial_curl_pairs_with_the_actual_proper_source_measure

end KnotHolonomy.ProofExecution20261113.OriginalRadialCurlPairsWithTheProperSourceMeasure

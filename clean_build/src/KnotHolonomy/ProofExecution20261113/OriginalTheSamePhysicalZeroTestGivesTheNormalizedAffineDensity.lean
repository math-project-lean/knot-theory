import KnotHolonomy.ProofExecution20261113.OriginalOneAffineWindowCarriesTheFullSignedDeckSum

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3000000

open Set MeasureTheory
open scoped ENNReal BigOperators
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
local notation "E4" => AffineSpace4
open KnotHolonomy.ProofExecution20261113.OriginalOneAffineWindowCarriesTheFullSignedDeckSum

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalZeroTestGivesTheNormalizedAffineDensity

private theorem chart_integrability
    (Γ : Type) [Fintype Γ] (V : Set E4)
    (a : Γ → E4 → ℝ) (f : E4 → ℝ)
    (hi : ∀ δ, IntegrableOn (fun z => a δ z * f z) V) :
    IntegrableOn (fun z => (∑ δ, a δ z) * f z) V := by
  let q : Γ → E4 → ℝ := fun δ z => a δ z * f z
  have hq : ∀ δ ∈ (Finset.univ : Finset Γ), Integrable (q δ) (volume.restrict V) :=
    fun δ _ => hi δ
  have heq : (fun z => (∑ δ, a δ z) * f z) = fun z => ∑ δ, q δ z := by
    funext z
    dsimp only [q]
    rw [Finset.sum_mul]
  rw [heq]
  exact integrable_finsetSum Finset.univ hq

/-- Cancel the physical scale on the original restricted measure. -/
private theorem physical_integral_vanishes
    (Ω : Set E4) (F Z : E4 → ℝ) (t : ℝ) (ht : 0 < t)
    (ha : ∀ᵐ y ∂volume.restrict Ω, Z y = (t ^ 2)⁻¹ * F y)
    (hz : (∫ y in Ω, Z y) = 0) :
    (∫ y in Ω, F y) = 0 := by
  have he : Z =ᵐ[volume.restrict Ω] (fun y => (t ^ 2)⁻¹ * F y) := ha
  rw [integral_congr_ae he, integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (pow_ne_zero 2 ht.ne'))

/-- Retain the normalization at the actual origin when passing to the
signed test on the affine source. -/
private theorem normalized_test
    (V : Set E4) (D f : E4 → ℝ) (_hD : 0 < D 0)
    (hi : IntegrableOn (fun z => D z * f z) V)
    (hz : (∫ z in V, D z * f z) = 0) :
    IntegrableOn (fun z => D z / D 0 * f z) V ∧
    (∫ z in V, D z / D 0 * f z) = 0 := by
  have he : (fun z => D z / D 0 * f z) = fun z => (D 0)⁻¹ * (D z * f z) := by
    funext z
    rw [div_eq_mul_inv, mul_comm (D z), mul_assoc]
  rw [he]
  have hi' : Integrable (fun z => D z * f z) (volume.restrict V) := hi
  refine ⟨hi'.const_mul (D 0)⁻¹, ?_⟩
  rw [integral_const_mul, hz, mul_zero]

/-- The same zero equation yields a signed integrable test with the actual
normalized deck density. -/
theorem the_same_physical_zero_test_gives_the_normalized_affine_density :
    ∀ (Γ : Type) [Fintype Γ] (b : E4) (L : E4 ≃L[ℝ] E4)
      (Ω V : Set E4) (O : Γ → E4 ≃ₜ E4) (d l : E4 → ℝ),
    let α := actualAffineCoordinateEquiv b L
    let D := fun z => ∑ δ, d ((O δ).symm (α z))
    α '' V ⊆ Ω →
    (∀ δ, MeasurePreserving (O δ) volume volume) →
    (∀ δ, (O δ) '' Ω = Ω) →
    (∀ y, y ∉ α '' V → l y = 0) →
    (∀ δ, IntegrableOn (fun z => d ((O δ).symm (α z)) * l (α z)) V) →
    ∀ (t : ℝ) (Z : E4 → ℝ), 0 < t → 0 < D 0 →
    (∀ᵐ y ∂volume.restrict Ω, Z y = (t ^ 2)⁻¹ * (d y * ∑ δ, l (O δ y))) →
    (∫ y in Ω, Z y) = 0 →
    IntegrableOn (fun z => D z / D 0 * l (α z)) V ∧
    (∫ z in V, D z / D 0 * l (α z)) = 0 := by
  intro Γ inst b L Ω V O d l α D hsub hp ho hz hi t Z ht hD ha hzero
  have htransport := one_affine_window_carries_the_full_signed_deck_sum
    Γ b L Ω V O d l hsub hp ho hz hi
  have hphysical := physical_integral_vanishes Ω
    (fun y => d y * ∑ δ, l (O δ y)) Z t ht ha hzero
  have hJ : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hchart : (∫ z in V, D z * l (α z)) = 0 :=
    (mul_eq_zero.mp (htransport.2.symm.trans hphysical)).resolve_left hJ.ne'
  have hiChart : IntegrableOn (fun z => D z * l (α z)) V :=
    chart_integrability Γ V (fun δ z => d ((O δ).symm (α z))) (fun z => l (α z)) hi
  exact normalized_test V D (fun z => l (α z)) hD hiChart hchart

private theorem checkedExpected :
  ∀ (Γ : Type) [Fintype Γ] (b : E4) (L : E4 ≃L[ℝ] E4)
      (Ω V : Set E4) (O : Γ → E4 ≃ₜ E4) (d l : E4 → ℝ),
    let α := actualAffineCoordinateEquiv b L
    let D := fun z => ∑ δ, d ((O δ).symm (α z))
    α '' V ⊆ Ω →
    (∀ δ, MeasurePreserving (O δ) volume volume) →
    (∀ δ, (O δ) '' Ω = Ω) →
    (∀ y, y ∉ α '' V → l y = 0) →
    (∀ δ, IntegrableOn (fun z => d ((O δ).symm (α z)) * l (α z)) V) →
    ∀ (t : ℝ) (Z : E4 → ℝ), 0 < t → 0 < D 0 →
    (∀ᵐ y ∂volume.restrict Ω, Z y = (t ^ 2)⁻¹ * (d y * ∑ δ, l (O δ y))) →
    (∫ y in Ω, Z y) = 0 →
    IntegrableOn (fun z => D z / D 0 * l (α z)) V ∧
    (∫ z in V, D z / D 0 * l (α z)) = 0 := the_same_physical_zero_test_gives_the_normalized_affine_density

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalZeroTestGivesTheNormalizedAffineDensity

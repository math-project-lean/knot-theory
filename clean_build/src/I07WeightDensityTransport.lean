import I07FirstOrderTransport

/-! Scalar weight and exact sqrt-density bookkeeping for the same pointwise
localizations as I06. This module supplies no replacement frame. All maps
below receive the original frame or inverse-frame map as an explicit input.
The coordinate input/output spaces remain independent.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped BigOperators

namespace I07FirstOrderTransport

universe u₁ u₂ u₃ u₄
variable {d : ℕ}
variable {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type u₂} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type u₃} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H : Type u₄} [NormedAddCommGroup H] [NormedSpace ℝ H]

def densityFactor (ρ : Point d → ℝ) (x : Point d) : ℝ := Real.sqrt (ρ x)

def localizeCLM (ρ : ℝ) (frame : E ≃L[ℝ] F) : E →L[ℝ] F :=
  Real.sqrt ρ • frame.toContinuousLinearMap

def unlocalizeCLM (ρ : ℝ) (frame : E ≃L[ℝ] F) : F →L[ℝ] E :=
  (Real.sqrt ρ)⁻¹ • frame.symm.toContinuousLinearMap

theorem localizeCLM_apply (ρ : ℝ) (frame : E ≃L[ℝ] F) (v : E) :
    localizeCLM ρ frame v = Real.sqrt ρ • frame v := rfl

theorem unlocalizeCLM_apply (ρ : ℝ) (frame : E ≃L[ℝ] F) (v : F) :
    unlocalizeCLM ρ frame v = frame.symm ((Real.sqrt ρ)⁻¹ • v) := by
  simp [unlocalizeCLM]

/-- The combined output scalar contains phi and sqrt-density exactly once. -/
theorem weightedOutput_compose_scalars (φ s : Point d → ℝ)
    (L : Point d → F →L[ℝ] H) (x : Point d) :
    weightedOutput φ (weightedOutput s L) x =
      weightedOutput (fun y ↦ φ y * s y) L x := by
  simp [weightedOutput, smul_smul]

/-- The complete input inverse has the inverse combined scalar, exactly once. -/
theorem weightedInverseInput_compose_scalars (φ s : Point d → ℝ)
    (R : Point d → G →L[ℝ] E) (x : Point d) :
    weightedInverseInput φ (weightedInverseInput s R) x =
      weightedInverseInput (fun y ↦ φ y * s y) R x := by
  simp [weightedInverseInput, smul_smul, mul_comm]

theorem density_weight_leading_eq
    (φ ρ : Point d → ℝ) (L : Point d → F →L[ℝ] H)
    (C : Fin d → Point d → E →L[ℝ] F) (R : Point d → G →L[ℝ] E)
    (j : Fin d) (x : Point d) (hφ : φ x ≠ 0) (hρ : 0 < ρ x) :
    leading (weightedOutput φ (weightedOutput (densityFactor ρ) L)) C
      (weightedInverseInput φ (weightedInverseInput (densityFactor ρ) R)) j x =
      leading L C R j x := by
  rw [weighted_leading_eq φ _ C _ j x hφ]
  exact weighted_leading_eq (densityFactor ρ) L C R j x
    (ne_of_gt (Real.sqrt_pos.mpr hρ))

/-- The complete lower coefficient has the input inverse-frame derivative,
one density logarithmic derivative, and one original weight logarithmic
derivative. No derivative of the output frame is introduced. -/
theorem density_weight_zeroOrder_eq
    (φ ρ : Point d → ℝ) (L : Point d → F →L[ℝ] H)
    (C : Fin d → Point d → E →L[ℝ] F) (C₀ : Point d → E →L[ℝ] F)
    (R : Point d → G →L[ℝ] E) (x : Point d)
    (hφ : DifferentiableAt ℝ φ x) (hφne : φ x ≠ 0)
    (hs : DifferentiableAt ℝ (densityFactor ρ) x) (hρ : 0 < ρ x)
    (hR : DifferentiableAt ℝ R x) :
    zeroOrder (weightedOutput φ (weightedOutput (densityFactor ρ) L)) C C₀
      (weightedInverseInput φ (weightedInverseInput (densityFactor ρ) R)) x =
      zeroOrder L C C₀ R x -
        (∑ j, ((densityFactor ρ x)⁻¹ * coordinateDerivative (densityFactor ρ) j x) •
          leading L C R j x) -
        ∑ j, ((φ x)⁻¹ * coordinateDerivative φ j x) • leading L C R j x := by
  have hsne : densityFactor ρ x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hρ)
  have hRi := weightedInverseInput_differentiableAt (densityFactor ρ) R x hs hsne hR
  rw [weighted_zeroOrder_eq φ (weightedOutput (densityFactor ρ) L) C C₀
    (weightedInverseInput (densityFactor ρ) R) x hφ hφne hRi]
  rw [weighted_zeroOrder_eq (densityFactor ρ) L C C₀ R x hs hsne hR]
  simp_rw [weighted_leading_eq (densityFactor ρ) L C R _ x hsne]

/-- Complete pointwise expression before collecting the scalar terms.
The single fderiv in zeroOrder differentiates the full inverse target map. -/
theorem density_weight_differential_localization
    (φ ρ : Point d → ℝ) (L : Point d → F →L[ℝ] H)
    (C : Fin d → Point d → E →L[ℝ] F) (C₀ : Point d → E →L[ℝ] F)
    (R : Point d → G →L[ℝ] E) (u : Point d → G) (x : Point d)
    (hφ : DifferentiableAt ℝ φ x) (hφne : φ x ≠ 0)
    (hs : DifferentiableAt ℝ (densityFactor ρ) x) (hρ : 0 < ρ x)
    (hR : DifferentiableAt ℝ R x) (hu : DifferentiableAt ℝ u x) :
    (densityFactor ρ x) • L x (φ x • differential C C₀
      (fun y ↦ (φ y)⁻¹ • ((densityFactor ρ y)⁻¹ • R y (u y))) x) =
      differential
        (leading (weightedOutput φ (weightedOutput (densityFactor ρ) L)) C
          (weightedInverseInput φ (weightedInverseInput (densityFactor ρ) R)))
        (zeroOrder (weightedOutput φ (weightedOutput (densityFactor ρ) L)) C C₀
          (weightedInverseInput φ (weightedInverseInput (densityFactor ρ) R))) u x := by
  have hsne : densityFactor ρ x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hρ)
  simpa only [weightedOutput, weightedInverseInput, smul_apply] using
    weighted_differential_localization φ (weightedOutput (densityFactor ρ) L) C C₀
      (weightedInverseInput (densityFactor ρ) R) u x hφ hφne
      (weightedInverseInput_differentiableAt (densityFactor ρ) R x hs hsne hR) hu

end I07FirstOrderTransport

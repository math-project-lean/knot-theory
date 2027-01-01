import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
Pointwise coefficient transport for the I07 follow-up. All input/output
coefficient spaces are independent. The only differentiation hypotheses in
the transport theorem concern the supplied inverse input localization and
the actual test function. No coefficient identity, adjoint identity, analytic
estimate, or geometric-frame identification is assumed as a field.

For the actual adjoint direction use L = source localization and
R = inverse target localization. Only R is differentiated.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped BigOperators

namespace I07FirstOrderTransport

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

universe u₁ u₂ u₃ u₄
variable {d : ℕ}
variable {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type u₂} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type u₃} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H : Type u₄} [NormedAddCommGroup H] [NormedSpace ℝ H]

def coordinateDerivative (u : Point d → E) (j : Fin d) (x : Point d) : E :=
  fderiv ℝ u x (EuclideanSpace.single j 1)

/-- A first-order expression from explicit leading and zero-order maps. -/
def differential (C : Fin d → Point d → E →L[ℝ] F)
    (C₀ : Point d → E →L[ℝ] F) (u : Point d → E) (x : Point d) : F :=
  (∑ j, C j x (coordinateDerivative u j x)) + C₀ x (u x)

def leading (L : Point d → F →L[ℝ] H)
    (C : Fin d → Point d → E →L[ℝ] F) (R : Point d → G →L[ℝ] E)
    (j : Fin d) (x : Point d) : G →L[ℝ] H :=
  (L x).comp ((C j x).comp (R x))

def zeroOrder (L : Point d → F →L[ℝ] H)
    (C : Fin d → Point d → E →L[ℝ] F) (C₀ : Point d → E →L[ℝ] F)
    (R : Point d → G →L[ℝ] E) (x : Point d) : G →L[ℝ] H :=
  (L x).comp ((C₀ x).comp (R x) +
    ∑ j, (C j x).comp (coordinateDerivative R j x))

theorem partial_apply_localization (R : Point d → G →L[ℝ] E)
    (u : Point d → G) (x : Point d)
    (hR : DifferentiableAt ℝ R x) (hu : DifferentiableAt ℝ u x) (j : Fin d) :
    coordinateDerivative (fun y ↦ R y (u y)) j x =
      R x (coordinateDerivative u j x) + coordinateDerivative R j x (u x) := by
  rw [coordinateDerivative, fderiv_clm_apply hR hu]
  rfl

/-- Direct product-rule transport. No derivative of the output localization
is introduced, and the input and output spaces need not have equal rank. -/
theorem differential_localization (L : Point d → F →L[ℝ] H)
    (C : Fin d → Point d → E →L[ℝ] F) (C₀ : Point d → E →L[ℝ] F)
    (R : Point d → G →L[ℝ] E) (u : Point d → G) (x : Point d)
    (hR : DifferentiableAt ℝ R x) (hu : DifferentiableAt ℝ u x) :
    L x (differential C C₀ (fun y ↦ R y (u y)) x) =
      differential (leading L C R) (zeroOrder L C C₀ R) u x := by
  unfold differential leading zeroOrder
  simp_rw [partial_apply_localization R u x hR hu]
  simp only [map_add, map_sum, ContinuousLinearMap.comp_apply, add_apply, sum_apply,
    Finset.sum_add_distrib]
  abel

theorem leading_readback (L : Point d → F →L[ℝ] H)
    (C : Fin d → Point d → E →L[ℝ] F) (R : Point d → G →L[ℝ] E)
    (j : Fin d) (x : Point d) :
    leading L C R j x = (L x).comp ((C j x).comp (R x)) := rfl

theorem zeroOrder_readback (L : Point d → F →L[ℝ] H)
    (C : Fin d → Point d → E →L[ℝ] F) (C₀ : Point d → E →L[ℝ] F)
    (R : Point d → G →L[ℝ] E) (x : Point d) :
    zeroOrder L C C₀ R x =
      (L x).comp ((C₀ x).comp (R x) +
        ∑ j, (C j x).comp (fderiv ℝ R x (EuclideanSpace.single j 1))) := rfl

/-- Original adjoint weight direction: Q_phi = phi Q_0 phi^{-1}.
Output weight is included once here. -/
def weightedOutput (φ : Point d → ℝ) (L : Point d → F →L[ℝ] H)
    (x : Point d) : F →L[ℝ] H := φ x • L x

/-- Input inverse weight is included once here, before differentiating the
complete inverse input localization. -/
def weightedInverseInput (φ : Point d → ℝ) (R : Point d → G →L[ℝ] E)
    (x : Point d) : G →L[ℝ] E := (φ x)⁻¹ • R x

theorem weightedInverseInput_differentiableAt
    (φ : Point d → ℝ) (R : Point d → G →L[ℝ] E) (x : Point d)
    (hφ : DifferentiableAt ℝ φ x) (hne : φ x ≠ 0)
    (hR : DifferentiableAt ℝ R x) :
    DifferentiableAt ℝ (weightedInverseInput φ R) x :=
  (hφ.inv hne).smul hR

theorem weighted_differential_localization
    (φ : Point d → ℝ) (L : Point d → F →L[ℝ] H)
    (C : Fin d → Point d → E →L[ℝ] F) (C₀ : Point d → E →L[ℝ] F)
    (R : Point d → G →L[ℝ] E) (u : Point d → G) (x : Point d)
    (hφ : DifferentiableAt ℝ φ x) (hne : φ x ≠ 0)
    (hR : DifferentiableAt ℝ R x) (hu : DifferentiableAt ℝ u x) :
    L x (φ x • differential C C₀ (fun y ↦ (φ y)⁻¹ • R y (u y)) x) =
      differential
        (leading (weightedOutput φ L) C (weightedInverseInput φ R))
        (zeroOrder (weightedOutput φ L) C C₀ (weightedInverseInput φ R)) u x := by
  simpa only [weightedOutput, weightedInverseInput, smul_apply, map_smul] using
    differential_localization (weightedOutput φ L) C C₀ (weightedInverseInput φ R) u x
      (weightedInverseInput_differentiableAt φ R x hφ hne hR) hu

/-- The two original weight factors cancel in the principal coefficients. -/
theorem weighted_leading_eq
    (φ : Point d → ℝ) (L : Point d → F →L[ℝ] H)
    (C : Fin d → Point d → E →L[ℝ] F) (R : Point d → G →L[ℝ] E)
    (j : Fin d) (x : Point d) (hne : φ x ≠ 0) :
    leading (weightedOutput φ L) C (weightedInverseInput φ R) j x =
      leading L C R j x := by
  ext u
  simp [leading, weightedOutput, weightedInverseInput, smul_smul, hne]

theorem partial_weightedInverseInput
    (φ : Point d → ℝ) (R : Point d → G →L[ℝ] E) (x : Point d)
    (hφ : DifferentiableAt ℝ φ x) (hne : φ x ≠ 0)
    (hR : DifferentiableAt ℝ R x) (j : Fin d) :
    coordinateDerivative (weightedInverseInput φ R) j x =
      (φ x)⁻¹ • coordinateDerivative R j x + coordinateDerivative (fun y ↦ (φ y)⁻¹) j x • R x := by
  unfold coordinateDerivative weightedInverseInput
  change fderiv ℝ (fun y ↦ φ⁻¹ y • R y) x (EuclideanSpace.single j 1) = _
  rw [fderiv_fun_smul (hφ.inv hne) hR]
  rfl

theorem inverse_weight_log_derivative
    (φ : Point d → ℝ) (x : Point d)
    (hφ : DifferentiableAt ℝ φ x) (hne : φ x ≠ 0) (j : Fin d) :
    φ x * coordinateDerivative (fun y ↦ (φ y)⁻¹) j x =
      -((φ x)⁻¹ * coordinateDerivative φ j x) := by
  have h := (hasFDerivAt_inv hne).comp x hφ.hasFDerivAt
  unfold coordinateDerivative
  change φ x * fderiv ℝ ((fun t : ℝ ↦ t⁻¹) ∘ φ) x (EuclideanSpace.single j 1) = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  field_simp

/-- Expanded lower-order formula: the derivative of the inverse input frame
remains present and the original weight supplies exactly one logarithmic term. -/
theorem weighted_zeroOrder_eq
    (φ : Point d → ℝ) (L : Point d → F →L[ℝ] H)
    (C : Fin d → Point d → E →L[ℝ] F) (C₀ : Point d → E →L[ℝ] F)
    (R : Point d → G →L[ℝ] E) (x : Point d)
    (hφ : DifferentiableAt ℝ φ x) (hne : φ x ≠ 0)
    (hR : DifferentiableAt ℝ R x) :
    zeroOrder (weightedOutput φ L) C C₀ (weightedInverseInput φ R) x =
      zeroOrder L C C₀ R x -
        ∑ j, ((φ x)⁻¹ * coordinateDerivative φ j x) • leading L C R j x := by
  ext u
  simp only [zeroOrder, leading, ContinuousLinearMap.comp_apply, add_apply, sum_apply,
    sub_apply, smul_apply, map_add, map_sum, weightedOutput, weightedInverseInput]
  simp_rw [partial_weightedInverseInput φ R x hφ hne hR]
  simp only [add_apply, smul_apply, map_add, map_smul, smul_add,
    Finset.sum_add_distrib, smul_smul, mul_inv_cancel₀ hne, one_smul]
  simp_rw [inverse_weight_log_derivative φ x hφ hne]
  simp only [neg_smul, Finset.sum_neg_distrib]
  abel

end I07FirstOrderTransport

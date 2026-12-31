import KnotHolonomy.Dots.Development.RepresentationDeformation.FamilyPresentation

/-! Actual meridional cocycle restriction, coboundary normalization, and the
first-order trace consequence of the actual C-family conjugacy relation.
No vanishing of a parabolic quotient is assumed or asserted in this file. -/

noncomputable section
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
namespace KnotHolonomy.Dots.Development.RepresentationDeformation
attribute [local instance] LieRing.ofAssociativeRing

variable {G : Type} [Group G]

def cocycleEvaluation (ρ : G →* SU2) (g : G) :
    groupCohomology.cocycles₁ (adjointRep ρ) →ₗ[ℝ] su2 where
  toFun τ := τ g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual preimage of image(Adμ-1), inside Mathlib's actual cocycle module. -/
def meridionalCocycles (ρ : G →* SU2) (μ : G) :
    Submodule ℝ (groupCohomology.cocycles₁ (adjointRep ρ)) :=
  (LinearMap.range (adjointDifference (ρ μ))).comap (cocycleEvaluation ρ μ)

@[simp] theorem mem_meridionalCocycles (ρ : G →* SU2) (μ : G)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) :
    τ ∈ meridionalCocycles ρ μ ↔ τ μ ∈ LinearMap.range (adjointDifference (ρ μ)) := Iff.rfl

/-- The existing coboundary differential, viewed as an actual Mathlib cocycle. -/
def coboundaryCocycle (ρ : G →* SU2) (X : su2) :
    groupCohomology.cocycles₁ (adjointRep ρ) :=
  ⟨groupCohomology.d₀₁ (adjointRep ρ) X,
    groupCohomology.d₀₁_apply_mem_cocycles₁ (A := adjointRep ρ) X⟩

@[simp] theorem coboundaryCocycle_apply (ρ : G →* SU2) (X : su2) (g : G) :
    coboundaryCocycle ρ X g = adjointDifference (ρ g) X := rfl

theorem coboundaryCocycle_mem_meridional (ρ : G →* SU2) (μ : G) (X : su2) :
    coboundaryCocycle ρ X ∈ meridionalCocycles ρ μ := ⟨X, rfl⟩

theorem coboundaryCocycle_H1_zero (ρ : G →* SU2) (X : su2) :
    groupCohomology.H1π (adjointRep ρ) (coboundaryCocycle ρ X) = 0 := by
  apply (groupCohomology.H1π_eq_zero_iff _).mpr
  exact ⟨X, rfl⟩

/-- Subtract a genuine coboundary to kill the meridian velocity without changing
the actual ordinary H1 class. This does not assert that the remaining class vanishes. -/
theorem exists_meridional_normalization (ρ : G →* SU2) (μ : G)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (hτ : τ ∈ meridionalCocycles ρ μ) :
    ∃ X : su2, (τ - coboundaryCocycle ρ X) μ = 0 ∧
      groupCohomology.H1π (adjointRep ρ) (τ - coboundaryCocycle ρ X) =
        groupCohomology.H1π (adjointRep ρ) τ := by
  obtain ⟨X, hX⟩ := hτ
  change adjointDifference (ρ μ) X = τ μ at hX
  refine ⟨X, ?_, ?_⟩
  · change τ μ - adjointDifference (ρ μ) X = 0
    rw [hX, sub_self]
  · rw [map_sub, coboundaryCocycle_H1_zero, sub_zero]

theorem cocycle_mul (ρ : G →* SU2) (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (g h : G) :
    τ (g * h) = τ g + adjointLinear (ρ g) (τ h) := by
  have hh := (groupCohomology.mem_cocycles₁_iff τ).mp τ.property g h
  change τ (g * h) = adjointLinear (ρ g) (τ h) + τ g at hh
  exact hh.trans (add_comm _ _)

theorem cocycle_inv (ρ : G →* SU2) (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (g : G) :
    τ g⁻¹ = -adjointLinear (ρ g⁻¹) (τ g) := by
  have hh := groupCohomology.cocycles₁_map_inv τ g⁻¹
  simp only [inv_inv] at hh
  change adjointLinear (ρ g⁻¹) (τ g) = -τ g⁻¹ at hh
  simpa only [neg_neg] using (congrArg Neg.neg hh).symm

/-- First-order conjugation formula for every actual cocycle; no integrating curve. -/
theorem cocycle_conjugate (ρ : G →* SU2) (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (h g : G) :
    τ (h * g * h⁻¹) = adjointLinear (ρ h) (τ g) -
      adjointDifference (ρ (h * g * h⁻¹)) (τ h) := by
  rw [cocycle_mul, cocycle_mul, cocycle_inv, map_neg]
  have hcomp : adjointLinear (ρ (h * g)) (adjointLinear (ρ h⁻¹) (τ h)) =
      adjointLinear (ρ (h * g * h⁻¹)) (τ h) := by
    change (adjointLinear (ρ (h * g)) * adjointLinear (ρ h⁻¹)) (τ h) = _
    rw [← adjointLinear_mul, ← ρ.map_mul]
  rw [hcomp]
  change τ h + adjointLinear (ρ h) (τ g) -
      adjointLinear (ρ (h * g * h⁻¹)) (τ h) =
    adjointLinear (ρ h) (τ g) - (adjointLinear (ρ (h * g * h⁻¹)) (τ h) - τ h)
  abel

theorem matrix_trace_conjugation (U : SU2) (Z : Matrix2) :
    Matrix.trace ((U : Matrix2) * Z * ((U⁻¹ : SU2) : Matrix2)) = Matrix.trace Z := by
  rw [Matrix.trace_mul_cycle]
  have hi : ((U⁻¹ : SU2) : Matrix2) * (U : Matrix2) = 1 := by
    change ((U⁻¹ * U : SU2) : Matrix2) = 1
    simp
  rw [hi, one_mul]

/-- The genuine first-order derivative of trace is a conjugacy class function
on every cocycle, including cocycles not known to integrate. -/
theorem cocycle_trace_conjugate (ρ : G →* SU2)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (h g : G) :
    Matrix.trace ((τ (h * g * h⁻¹) : Matrix2) * (ρ (h * g * h⁻¹) : Matrix2)) =
      Matrix.trace ((τ g : Matrix2) * (ρ g : Matrix2)) := by
  rw [cocycle_conjugate]
  change Matrix.trace (((adjointLinear (ρ h) (τ g) : Matrix2) -
    (adjointDifference (ρ (h * g * h⁻¹)) (τ h) : Matrix2)) *
    (ρ (h * g * h⁻¹) : Matrix2)) = _
  rw [sub_mul, Matrix.trace_sub, adjointDifference_trace_constraint, sub_zero]
  have hi : (((ρ h)⁻¹ : SU2) : Matrix2) * (ρ h : Matrix2) = 1 := by
    change (((ρ h)⁻¹ * ρ h : SU2) : Matrix2) = 1
    simp
  have hcancel (Z : Matrix2) : (((ρ h)⁻¹ : SU2) : Matrix2) * ((ρ h : Matrix2) * Z) = Z := by
    rw [← mul_assoc, hi, one_mul]
  rw [adjointLinear_apply, map_mul, map_mul, map_inv]
  simp only [Submonoid.coe_mul, mul_assoc, hcancel]
  simpa only [mul_assoc] using matrix_trace_conjugation (ρ h) ((τ g : Matrix2) * (ρ g : Matrix2))

/-- The actual C relation forces equality of the two first-order generator traces. -/
theorem family_cocycle_generator_trace_eq (m : ℕ) (ρ : Family.CPresentation.Presented m →* SU2)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) :
    Matrix.trace ((τ (Family.CPresentation.secondGenerator m) : Matrix2) *
      (ρ (Family.CPresentation.secondGenerator m) : Matrix2)) =
    Matrix.trace ((τ (Family.CPresentation.meridian m) : Matrix2) *
      (ρ (Family.CPresentation.meridian m) : Matrix2)) := by
  let W := (Family.CPresentation.presentedWord m) ^ m
  have hr : Family.CPresentation.meridian m * W = W * Family.CPresentation.secondGenerator m :=
    Family.CPresentation.relation m
  have hc : W⁻¹ * Family.CPresentation.meridian m * W = Family.CPresentation.secondGenerator m := by
    rw [mul_assoc, hr]
    simp
  simpa only [inv_inv, hc] using cocycle_trace_conjugate ρ τ W⁻¹ (Family.CPresentation.meridian m)

theorem family_cocycle_second_trace_zero (m : ℕ) (ρ : Family.CPresentation.Presented m →* SU2)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (hτ : τ (Family.CPresentation.meridian m) = 0) :
    Matrix.trace ((τ (Family.CPresentation.secondGenerator m) : Matrix2) *
      (ρ (Family.CPresentation.secondGenerator m) : Matrix2)) = 0 := by
  rw [family_cocycle_generator_trace_eq, hτ]
  change Matrix.trace ((0 : Matrix2) * _) = 0
  simp

end KnotHolonomy.Dots.Development.RepresentationDeformation

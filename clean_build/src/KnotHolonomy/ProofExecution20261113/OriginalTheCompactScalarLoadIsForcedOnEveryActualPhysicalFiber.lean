import KnotHolonomy.ProofExecution20261113.OriginalTheOrthogonalAxisCoefficientRealizesTheEntireCommutingLoad

noncomputable section

open MeasureTheory Filter
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.OriginalTheOrthogonalAxisCoefficientRealizesTheEntireCommutingLoad
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 8000000

local notation "H" => HilbertSU2

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCompactScalarLoadIsForcedOnEveryActualPhysicalFiber

universe u

/-- The coefficient is defined even on the exceptional set. Only its
norm bound and the transported matrix equation require the axis hypotheses. -/
theorem the_compact_scalar_load_is_forced_on_every_actual_physical_fiber :
    ∀ (P : Type) [MeasurableSpace P] (μ : Measure P)
      (V : P → Type) [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
      (W : P → Type u) [∀ q, NormedAddCommGroup (W q)] [∀ q, InnerProductSpace ℝ (W q)]
      (I : ∀ q, W q ≃ₗ[ℝ] H) (j : ∀ q, W q)
      (F : ∀ q, V q [⋀^Fin 2]→L[ℝ] W q) (φ η ξ : P → ℝ),
      (∀ᵐ q ∂μ, toMatrix (I q (j q)) * toMatrix (I q (j q)) = -1 ∧
        ∀ b, ⟪I q (j q),I q b⟫_ℝ = ⟪j q,b⟫_ℝ) →
      ∃ γ : ∀ q, V q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ q v, γ q v = -(φ q * (η q ^ 2 * ξ q)) * ⟪j q,F q v⟫_ℝ) ∧
        (∀ q, η q = 0 → γ q = 0) ∧
        (∀ᵐ q ∂μ, ∀ v, ‖γ q v‖ ≤ |φ q * (η q ^ 2 * ξ q)| * ‖F q v‖) ∧
        ∀ᵐ q ∂μ,
          let j₀ := I q (j q)
          let C := fun (b c : H) => adjoint (toActual b) c
          let K := fun b : H => (1 / 2 : ℝ) • C j₀ b
          let Q := fun b : H => -K (K b)
          ∀ x w, γ q ![x,w] • j₀ =
            -(φ q * (η q ^ 2 * ξ q)) • (I q (F q ![x,w]) - Q (I q (F q ![x,w]))) := by
  intro P _ μ V _ _ W _ _ I j F φ η ξ h
  let γ : ∀ q, V q [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    (-(φ q * (η q ^ 2 * ξ q))) • (innerSL ℝ (j q)).compContinuousAlternatingMap (F q)
  have evalγ : ∀ q v, γ q v = -(φ q * (η q ^ 2 * ξ q)) * ⟪j q,F q v⟫_ℝ := by
    intro q v
    rfl
  refine ⟨γ, evalγ, ?_, ?_⟩
  · intro q hη
    simp [γ, hη]
  · apply Filter.eventually_and.mp
    filter_upwards [h] with q hq
    obtain ⟨δ, hδ, _⟩ :=
      the_orthogonal_axis_coefficient_realizes_the_entire_commuting_load.2
        (V q) (W q) (I q) (j q) (F q) (φ q) (η q) (ξ q) hq.1 hq.2
    have he : γ q = δ := by
      apply ContinuousAlternatingMap.ext
      intro v
      have hv : (![v 0,v 1] : Fin 2 → V q) = v := by
        funext i
        fin_cases i <;> rfl
      have hp := (evalγ q ![v 0,v 1]).trans (hδ.2.1 ![v 0,v 1]).symm
      rw [hv] at hp
      exact hp
    rw [he]
    exact ⟨hδ.2.2.2, hδ.1⟩

private theorem checkedExpected :
  ∀ (P : Type) [MeasurableSpace P] (μ : Measure P)
      (V : P → Type) [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
      (W : P → Type u) [∀ q, NormedAddCommGroup (W q)] [∀ q, InnerProductSpace ℝ (W q)]
      (I : ∀ q, W q ≃ₗ[ℝ] H) (j : ∀ q, W q)
      (F : ∀ q, V q [⋀^Fin 2]→L[ℝ] W q) (φ η ξ : P → ℝ),
      (∀ᵐ q ∂μ, toMatrix (I q (j q)) * toMatrix (I q (j q)) = -1 ∧
        ∀ b, ⟪I q (j q),I q b⟫_ℝ = ⟪j q,b⟫_ℝ) →
      ∃ γ : ∀ q, V q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ q v, γ q v = -(φ q * (η q ^ 2 * ξ q)) * ⟪j q,F q v⟫_ℝ) ∧
        (∀ q, η q = 0 → γ q = 0) ∧
        (∀ᵐ q ∂μ, ∀ v, ‖γ q v‖ ≤ |φ q * (η q ^ 2 * ξ q)| * ‖F q v‖) ∧
        ∀ᵐ q ∂μ,
          let j₀ := I q (j q)
          let C := fun (b c : H) => adjoint (toActual b) c
          let K := fun b : H => (1 / 2 : ℝ) • C j₀ b
          let Q := fun b : H => -K (K b)
          ∀ x w, γ q ![x,w] • j₀ =
            -(φ q * (η q ^ 2 * ξ q)) • (I q (F q ![x,w]) - Q (I q (F q ![x,w]))) := the_compact_scalar_load_is_forced_on_every_actual_physical_fiber.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCompactScalarLoadIsForcedOnEveryActualPhysicalFiber

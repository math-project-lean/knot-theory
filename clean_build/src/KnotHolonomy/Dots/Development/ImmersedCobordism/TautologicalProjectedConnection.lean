import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalTotalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-! # The actual projector covariant derivative on genuine bundle sections -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def tautologicalProjectedDerivative (σ : ∀ s : BlowupSphere, tautologicalFiber s) (s : BlowupSphere) :
    TangentSpace 𝓘(ℝ, ℂ) s →L[ℝ] tautologicalFiber s :=
  ((tautologicalProjectionToFiber s).restrictScalars ℝ).comp
    (mvfderiv 𝓘(ℝ, ℂ) (tautologicalSectionValue σ) s)

theorem tautologicalProjectedDerivative_value (σ : ∀ s : BlowupSphere, tautologicalFiber s)
    (s : BlowupSphere) (v : TangentSpace 𝓘(ℝ, ℂ) s) :
    (tautologicalProjectedDerivative σ s v).val =
      tautologicalProjection s (mvfderiv 𝓘(ℝ, ℂ) (tautologicalSectionValue σ) s v) := rfl

theorem tautologicalProjectedDerivative_add (σ τ : ∀ s : BlowupSphere, tautologicalFiber s)
    (s : BlowupSphere)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (tautologicalSectionValue σ) s)
    (hτ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (tautologicalSectionValue τ) s) :
    tautologicalProjectedDerivative (σ + τ) s =
      tautologicalProjectedDerivative σ s + tautologicalProjectedDerivative τ s := by
  unfold tautologicalProjectedDerivative
  change ((tautologicalProjectionToFiber s).restrictScalars ℝ).comp
    (mvfderiv 𝓘(ℝ, ℂ) (tautologicalSectionValue σ + tautologicalSectionValue τ) s) = _
  rw [mvfderiv_add hσ hτ]
  apply ContinuousLinearMap.ext
  intro v
  exact map_add ((tautologicalProjectionToFiber s).restrictScalars ℝ) _ _

theorem tautologicalProjectedDerivative_leibniz (σ : ∀ s : BlowupSphere, tautologicalFiber s)
    (g : BlowupSphere → ℝ) (s : BlowupSphere)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (tautologicalSectionValue σ) s)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g s) :
    tautologicalProjectedDerivative (g • σ) s = g s • tautologicalProjectedDerivative σ s +
      (mvfderiv 𝓘(ℝ, ℂ) g s).smulRight (σ s) := by
  unfold tautologicalProjectedDerivative
  change ((tautologicalProjectionToFiber s).restrictScalars ℝ).comp
    (mvfderiv 𝓘(ℝ, ℂ) (g • tautologicalSectionValue σ) s) = _
  rw [mvfderiv_smul hg hσ]
  apply ContinuousLinearMap.ext
  intro v
  change ((tautologicalProjectionToFiber s).restrictScalars ℝ)
      (g s • mvfderiv 𝓘(ℝ, ℂ) (tautologicalSectionValue σ) s v +
        (mvfderiv 𝓘(ℝ, ℂ) g s v) • (σ s).val) =
    g s • ((tautologicalProjectionToFiber s).restrictScalars ℝ)
      (mvfderiv 𝓘(ℝ, ℂ) (tautologicalSectionValue σ) s v) +
      (mvfderiv 𝓘(ℝ, ℂ) g s v) • σ s
  rw [map_add, map_smul, map_smul]
  have hp : ((tautologicalProjectionToFiber s).restrictScalars ℝ) (σ s).val = σ s :=
    tautologicalProjectionToFiber_fixed s (σ s)
  rw [hp]

/-- A genuine library covariant derivative; its laws use actual bundle differentiability. -/
def tautologicalConnection :
    CovariantDerivative 𝓘(ℝ, ℂ) ℂ (fun s : BlowupSphere => tautologicalFiber s) where
  toFun := tautologicalProjectedDerivative
  isCovariantDerivativeOnUniv :=
    { add := fun {σ τ s} hσ hτ _ => tautologicalProjectedDerivative_add σ τ s
        (tautologicalSectionValue_mdifferentiableAt σ s hσ)
        (tautologicalSectionValue_mdifferentiableAt τ s hτ)
      leibniz := fun {σ g s} hσ hg _ => tautologicalProjectedDerivative_leibniz σ g s
        (tautologicalSectionValue_mdifferentiableAt σ s hσ) hg }

end KnotHolonomy.Dots.Development.ImmersedCobordism

import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupTautologicalPullback
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-! # The genuine projector connection on the actual pullback line -/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupLineProjectionToFiber (s : LocalBlowup) : (ℂ × ℂ) →L[ℂ] BlowupLineFiber s :=
  tautologicalProjectionToFiber (localBlowupSphere s)

def blowupLineProjectedDerivative (σ : ∀ s : LocalBlowup, BlowupLineFiber s) (s : LocalBlowup) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ) s →L[ℝ] BlowupLineFiber s :=
  ((blowupLineProjectionToFiber s).restrictScalars ℝ).comp
    (mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) s)

theorem blowupLineProjectedDerivative_value (σ : ∀ s : LocalBlowup, BlowupLineFiber s)
    (s : LocalBlowup) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) s) :
    (blowupLineProjectedDerivative σ s v).val =
      tautologicalProjection (localBlowupSphere s) (mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) s v) := rfl

theorem blowupLineProjectedDerivative_add (σ τ : ∀ s : LocalBlowup, BlowupLineFiber s)
    (s : LocalBlowup)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) s)
    (hτ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue τ) s) :
    blowupLineProjectedDerivative (σ + τ) s =
      blowupLineProjectedDerivative σ s + blowupLineProjectedDerivative τ s := by
  unfold blowupLineProjectedDerivative
  change ((blowupLineProjectionToFiber s).restrictScalars ℝ).comp
    (mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ + blowupLineSectionValue τ) s) = _
  rw [mvfderiv_add hσ hτ]
  apply ContinuousLinearMap.ext
  intro v
  exact map_add ((blowupLineProjectionToFiber s).restrictScalars ℝ) _ _

theorem blowupLineProjectedDerivative_leibniz (σ : ∀ s : LocalBlowup, BlowupLineFiber s)
    (g : LocalBlowup → ℝ) (s : LocalBlowup)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) s)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) g s) :
    blowupLineProjectedDerivative (g • σ) s = g s • blowupLineProjectedDerivative σ s +
      (mvfderiv 𝓘(ℝ, ℂ × ℂ) g s).smulRight (σ s) := by
  unfold blowupLineProjectedDerivative
  change ((blowupLineProjectionToFiber s).restrictScalars ℝ).comp
    (mvfderiv 𝓘(ℝ, ℂ × ℂ) (g • blowupLineSectionValue σ) s) = _
  rw [mvfderiv_smul hg hσ]
  apply ContinuousLinearMap.ext
  intro v
  change ((blowupLineProjectionToFiber s).restrictScalars ℝ)
      (g s • mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) s v +
        (mvfderiv 𝓘(ℝ, ℂ × ℂ) g s v) • (σ s).val) =
    g s • ((blowupLineProjectionToFiber s).restrictScalars ℝ)
      (mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) s v) +
      (mvfderiv 𝓘(ℝ, ℂ × ℂ) g s v) • σ s
  rw [map_add, map_smul, map_smul]
  have hp : ((blowupLineProjectionToFiber s).restrictScalars ℝ) (σ s).val = σ s :=
    tautologicalProjectionToFiber_fixed (localBlowupSphere s) (σ s)
  rw [hp]

/-- A genuine library covariant derivative; its laws use actual bundle differentiability. -/
def blowupLineConnection :
    CovariantDerivative 𝓘(ℝ, ℂ × ℂ) ℂ (BlowupLineFiber) where
  toFun := blowupLineProjectedDerivative
  isCovariantDerivativeOnUniv :=
    { add := fun {σ τ s} hσ hτ _ => blowupLineProjectedDerivative_add σ τ s
        (blowupLineSectionValue_mdifferentiableAt σ s hσ)
        (blowupLineSectionValue_mdifferentiableAt τ s hτ)
      leibniz := fun {σ g s} hσ hg _ => blowupLineProjectedDerivative_leibniz σ g s
        (blowupLineSectionValue_mdifferentiableAt σ s hσ) hg }

end KnotHolonomy.Dots.Development.ImmersedCobordism

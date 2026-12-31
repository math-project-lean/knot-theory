import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupLineHermitian
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupLineCorrectionForm

/-! # The actual compact-curvature connection candidate as a covariant derivative

The correction is minus i times the genuine real correction form. Curvature
and flatness are separate statements to be established from this operator.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupModifiedLineDerivative (b : ℝ)
    (σ : ∀ x : LocalBlowup, BlowupLineFiber x) (x : LocalBlowup) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ) x →L[ℝ] BlowupLineFiber x :=
  blowupLineProjectedDerivative σ x -
    (blowupLineCorrection b x).smulRight (Complex.I • σ x)

theorem blowupModifiedLineDerivative_apply (b : ℝ)
    (σ : ∀ x : LocalBlowup, BlowupLineFiber x) (x : LocalBlowup)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    blowupModifiedLineDerivative b σ x v = blowupLineProjectedDerivative σ x v -
      (blowupLineCorrection b x v) • (Complex.I • σ x) := rfl

theorem blowupModifiedLineDerivative_add (b : ℝ)
    (σ τ : ∀ x : LocalBlowup, BlowupLineFiber x) (x : LocalBlowup)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) x)
    (hτ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue τ) x) :
    blowupModifiedLineDerivative b (σ + τ) x =
      blowupModifiedLineDerivative b σ x + blowupModifiedLineDerivative b τ x := by
  ext v
  simp only [blowupModifiedLineDerivative_apply, blowupLineProjectedDerivative_add σ τ x hσ hτ,
    add_apply, Pi.add_apply, smul_add]
  abel

theorem blowupModifiedLineDerivative_leibniz (b : ℝ)
    (σ : ∀ x : LocalBlowup, BlowupLineFiber x) (g : LocalBlowup → ℝ) (x : LocalBlowup)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) x)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) g x) :
    blowupModifiedLineDerivative b (g • σ) x =
      g x • blowupModifiedLineDerivative b σ x +
        (mvfderiv 𝓘(ℝ, ℂ × ℂ) g x).smulRight (σ x) := by
  ext v
  simp only [blowupModifiedLineDerivative_apply, blowupLineProjectedDerivative_leibniz σ g x hσ hg,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_sub]
  change g x • blowupLineProjectedDerivative σ x v +
    (mvfderiv 𝓘(ℝ, ℂ × ℂ) g x v) • σ x -
      (blowupLineCorrection b x v) • (Complex.I • (g x • σ x)) = _
  rw [smul_comm Complex.I (g x), smul_comm (blowupLineCorrection b x v) (g x)]
  abel

def blowupModifiedLineConnection (b : ℝ) :
    CovariantDerivative 𝓘(ℝ, ℂ × ℂ) ℂ BlowupLineFiber where
  toFun := blowupModifiedLineDerivative b
  isCovariantDerivativeOnUniv :=
    { add := fun {σ τ x} hσ hτ _ => blowupModifiedLineDerivative_add b σ τ x
        (blowupLineSectionValue_mdifferentiableAt σ x hσ)
        (blowupLineSectionValue_mdifferentiableAt τ x hτ)
      leibniz := fun {σ g x} hσ hg _ => blowupModifiedLineDerivative_leibniz b σ g x
        (blowupLineSectionValue_mdifferentiableAt σ x hσ) hg }

theorem blowupModifiedLineConnection_near_exceptional (b : ℝ) (hb : 0 < b)
    (σ : ∀ x : LocalBlowup, BlowupLineFiber x) (x : LocalBlowup)
    (hx : blowupPhysicalRadiusSq x ≤ b / 2) :
    blowupModifiedLineConnection b σ x = blowupLineConnection σ x := by
  change blowupLineProjectedDerivative σ x -
    (blowupLineCorrection b x).smulRight (Complex.I • σ x) = _
  rw [blowupLineCorrection_near b hb x hx]
  simp only [ContinuousLinearMap.zero_smulRight, sub_zero]
  rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism

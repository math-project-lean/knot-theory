import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupModifiedLineConnection

/-! # The corrected connection retains complex linearity and the physical metric -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem physicalHermitian_smul_left (a : ℂ) (v w : ℂ × ℂ) :
    physicalHermitian (a • v) w = star a * physicalHermitian v w := by
  simp only [physicalHermitian, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul]
  ring

theorem physicalHermitian_smul_right (a : ℂ) (v w : ℂ × ℂ) :
    physicalHermitian v (a • w) = a * physicalHermitian v w := by
  simp only [physicalHermitian, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem physicalHermitian_sub_left (v w z : ℂ × ℂ) :
    physicalHermitian (v - w) z = physicalHermitian v z - physicalHermitian w z := by
  simp only [physicalHermitian, Prod.fst_sub, Prod.snd_sub, star_sub]
  ring

theorem physicalHermitian_sub_right (v w z : ℂ × ℂ) :
    physicalHermitian v (w - z) = physicalHermitian v w - physicalHermitian v z := by
  simp only [physicalHermitian, Prod.fst_sub, Prod.snd_sub]
  ring

theorem physicalHermitian_imaginary_cancel (r : ℝ) (v w : ℂ × ℂ) :
    physicalHermitian (r • (Complex.I • v)) w +
      physicalHermitian v (r • (Complex.I • w)) = 0 := by
  simp only [physicalHermitian, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  ring

theorem blowupModifiedLineDerivative_complex_leibniz (b : ℝ)
    (σ : ∀ x : LocalBlowup, BlowupLineFiber x) (g : LocalBlowup → ℂ) (x : LocalBlowup)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) x)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) g x)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    blowupModifiedLineDerivative b (g • σ) x v =
      g x • blowupModifiedLineDerivative b σ x v +
        (mvfderiv 𝓘(ℝ, ℂ × ℂ) g x v) • σ x := by
  rw [blowupModifiedLineDerivative_apply,
    blowupLineProjectedDerivative_complex_leibniz σ g x hσ hg,
    blowupModifiedLineDerivative_apply, smul_sub]
  change g x • blowupLineProjectedDerivative σ x v +
    (mvfderiv 𝓘(ℝ, ℂ × ℂ) g x v) • σ x -
      (blowupLineCorrection b x v) • (Complex.I • (g x • σ x)) = _
  rw [smul_comm Complex.I (g x), smul_comm (blowupLineCorrection b x v) (g x)]
  abel

theorem blowupModifiedLineDerivative_hermitian (b : ℝ)
    (σ τ : ∀ x : LocalBlowup, BlowupLineFiber x) (x : LocalBlowup)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) x)
    (hτ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue τ) x)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    mvfderiv 𝓘(ℝ, ℂ × ℂ) (fun q => physicalHermitian (σ q).val (τ q).val) x v =
      physicalHermitian (blowupModifiedLineDerivative b σ x v).val (τ x).val +
        physicalHermitian (σ x).val (blowupModifiedLineDerivative b τ x v).val := by
  rw [blowupLineProjectedDerivative_hermitian σ τ x hσ hτ]
  change physicalHermitian (blowupLineProjectedDerivative σ x v).val (τ x).val +
    physicalHermitian (σ x).val (blowupLineProjectedDerivative τ x v).val =
      physicalHermitian ((blowupLineProjectedDerivative σ x v).val -
        (blowupLineCorrection b x v) • (Complex.I • (σ x).val)) (τ x).val +
      physicalHermitian (σ x).val ((blowupLineProjectedDerivative τ x v).val -
        (blowupLineCorrection b x v) • (Complex.I • (τ x).val))
  rw [physicalHermitian_sub_left, physicalHermitian_sub_right]
  have hz := physicalHermitian_imaginary_cancel (blowupLineCorrection b x v) (σ x).val (τ x).val
  linear_combination hz

end KnotHolonomy.Dots.Development.ImmersedCobordism

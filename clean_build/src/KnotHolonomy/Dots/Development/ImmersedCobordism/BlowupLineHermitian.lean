import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupLineDifferentiation

/-! # Complex Leibniz and actual physical Hermitian compatibility -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def physicalHermitianBilinear : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
    (ContinuousLinearMap.fst ℝ ℂ ℂ) +
  (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
    (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem physicalHermitianBilinear_apply (v w : ℂ × ℂ) :
    physicalHermitianBilinear v w = physicalHermitian v w := rfl

theorem blowupLineProjectedDerivative_complex_leibniz
    (σ : ∀ x : LocalBlowup, BlowupLineFiber x) (g : LocalBlowup → ℂ) (x : LocalBlowup)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) x)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) g x)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    blowupLineProjectedDerivative (g • σ) x v =
      g x • blowupLineProjectedDerivative σ x v +
        (mvfderiv 𝓘(ℝ, ℂ × ℂ) g x v) • σ x := by
  have hd := blowup_mvfderiv_bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    g (blowupLineSectionValue σ) x hg hσ v
  change mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue (g • σ)) x v =
    g x • mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) x v +
      (mvfderiv 𝓘(ℝ, ℂ × ℂ) g x v) • (σ x).val at hd
  change blowupLineProjectionToFiber x (mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue (g • σ)) x v) = _
  rw [hd, map_add, map_smul, map_smul]
  have hp : blowupLineProjectionToFiber x (σ x).val = σ x :=
    tautologicalProjectionToFiber_fixed (localBlowupSphere x) (σ x)
  rw [hp]
  rfl

theorem blowupLineProjectedDerivative_hermitian
    (σ τ : ∀ x : LocalBlowup, BlowupLineFiber x) (x : LocalBlowup)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) x)
    (hτ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue τ) x)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    mvfderiv 𝓘(ℝ, ℂ × ℂ) (fun q => physicalHermitian (σ q).val (τ q).val) x v =
      physicalHermitian (blowupLineProjectedDerivative σ x v).val (τ x).val +
        physicalHermitian (σ x).val (blowupLineProjectedDerivative τ x v).val := by
  have hd := blowup_mvfderiv_bilinear physicalHermitianBilinear
    (blowupLineSectionValue σ) (blowupLineSectionValue τ) x hσ hτ v
  change mvfderiv 𝓘(ℝ, ℂ × ℂ) (fun q => physicalHermitian (σ q).val (τ q).val) x v =
    physicalHermitian (σ x).val (mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue τ) x v) +
      physicalHermitian (mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) x v) (τ x).val at hd
  rw [blowupLineProjectedDerivative_value, blowupLineProjectedDerivative_value,
    tautologicalProjection_pair_with_fiber (localBlowupSphere x) (σ x)]
  rw [← tautologicalProjection_selfadjoint,
    (tautologicalProjection_fixed_iff (localBlowupSphere x) (τ x).val).mpr (τ x).property]
  exact hd.trans (add_comm _ _)

end KnotHolonomy.Dots.Development.ImmersedCobordism

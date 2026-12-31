import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupPhysicalTrivialization

/-! # The literal pullback connection operator in actual blow-up parameters -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupChartLineDerivative (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup)
    (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (φ v)) (v : ℂ × ℂ) :
    (ℂ × ℂ) →L[ℝ] BlowupLineFiber (φ v) :=
  ((blowupLineProjectionToFiber (φ v)).restrictScalars ℝ).comp
    (fderiv ℝ (fun w => (σ w).val) v) -
      (blowupLineCorrectionChart b φ v).smulRight (Complex.I • σ v)

theorem blowupChartLineDerivative_pullback (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup)
    (σ : ∀ x : LocalBlowup, BlowupLineFiber x) (v h : ℂ × ℂ)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) (φ v))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v) :
    blowupChartLineDerivative b φ (fun w => σ (φ w)) v h =
      blowupModifiedLineConnection b σ (φ v) (localBlowupChartTangent φ v h) := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) v
  have hc := congrArg (fun L => L (e.symm h)) (mvfderiv_comp v hσ hφ)
  rw [mvfderiv_eq_fderiv] at hc
  have hid : e.toContinuousLinearMap (e.symm h) = h := e.apply_symm_apply h
  change (fderiv ℝ (blowupLineSectionValue σ ∘ φ) v) (e.toContinuousLinearMap (e.symm h)) =
    (mvfderiv 𝓘(ℝ, ℂ × ℂ) (blowupLineSectionValue σ) (φ v))
      ((mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v) (e.symm h)) at hc
  rw [hid] at hc
  change blowupLineProjectionToFiber (φ v) (fderiv ℝ (blowupLineSectionValue σ ∘ φ) v h) -
    (blowupLineCorrection b (φ v) (localBlowupChartTangent φ v h)) • (Complex.I • σ (φ v)) = _
  rw [hc]
  rfl

theorem blowupChartLineDerivative_complex_leibniz (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup)
    (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (φ v)) (g : (ℂ × ℂ) → ℂ) (v h : ℂ × ℂ)
    (hσ : DifferentiableAt ℝ (fun w => (σ w).val) v) (hg : DifferentiableAt ℝ g v) :
    blowupChartLineDerivative b φ (g • σ) v h =
      g v • blowupChartLineDerivative b φ σ v h + (fderiv ℝ g v h) • σ v := by
  have hd := congrArg (fun L => L h)
    ((ContinuousLinearMap.lsmul ℝ ℂ).hasFDerivAt_of_bilinear hg.hasFDerivAt hσ.hasFDerivAt).fderiv
  change fderiv ℝ (fun w => ((g • σ) w).val) v h =
    g v • fderiv ℝ (fun w => (σ w).val) v h + (fderiv ℝ g v h) • (σ v).val at hd
  change blowupLineProjectionToFiber (φ v) (fderiv ℝ (fun w => ((g • σ) w).val) v h) -
    blowupLineCorrectionChart b φ v h • (Complex.I • (g v • σ v)) = _
  rw [hd, map_add, map_smul, map_smul]
  have hp : blowupLineProjectionToFiber (φ v) (σ v).val = σ v :=
    tautologicalProjectionToFiber_fixed (localBlowupSphere (φ v)) (σ v)
  rw [hp]
  change g v • blowupLineProjectionToFiber (φ v) (fderiv ℝ (fun w => (σ w).val) v h) +
    (fderiv ℝ g v h) • σ v - blowupLineCorrectionChart b φ v h • (Complex.I • (g v • σ v)) =
    g v • (blowupLineProjectionToFiber (φ v) (fderiv ℝ (fun w => (σ w).val) v h) -
      blowupLineCorrectionChart b φ v h • (Complex.I • σ v)) + (fderiv ℝ g v h) • σ v
  rw [smul_sub, smul_comm Complex.I (g v), smul_comm (blowupLineCorrectionChart b φ v h) (g v)]
  abel

end KnotHolonomy.Dots.Development.ImmersedCobordism

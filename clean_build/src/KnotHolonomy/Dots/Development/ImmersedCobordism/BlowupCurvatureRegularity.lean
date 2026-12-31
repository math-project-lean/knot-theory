import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupLineCurvatureForm

/-! # Actual full-chart smoothness and compact support of the identified curvature -/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def complexCurvatureLift : ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
    ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℂ) :=
  (-Complex.I) • (ContinuousLinearMap.compContinuousAlternatingMapCLM
    ℝ (ℂ × ℂ) ℝ ℂ (Fin 2) Complex.ofRealCLM).comp
      ((2 * Real.pi) • ContinuousLinearMap.id ℝ ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ))

theorem blowupLineCurvatureForm_chart_lift (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup) :
    blowupComplexTwoFormChart (blowupLineCurvatureForm b) φ =
      complexCurvatureLift ∘ localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ := rfl

theorem blowupLineCurvatureForm_north_smooth (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ∞ (blowupComplexTwoFormChart (blowupLineCurvatureForm b) northBlowupFrom) := by
  rw [blowupLineCurvatureForm_chart_lift]
  exact complexCurvatureLift.contDiff.comp (localBlowupCompactTwoForm_north_smooth b hb)

theorem blowupLineCurvatureForm_south_smooth (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ∞ (blowupComplexTwoFormChart (blowupLineCurvatureForm b) southBlowupFrom) := by
  rw [blowupLineCurvatureForm_chart_lift]
  exact complexCurvatureLift.contDiff.comp (localBlowupCompactTwoForm_south_smooth b hb)

theorem blowupLineCurvatureForm_support_subset (b : ℝ) :
    {x : LocalBlowup | blowupLineCurvatureForm b x ≠ 0} ⊆ {x : LocalBlowup | localBlowupCompactTwoForm b x ≠ 0} := by
  intro x hx
  by_contra ht
  have hz : localBlowupCompactTwoForm b x = 0 := not_not.mp ht
  apply hx
  apply ContinuousAlternatingMap.ext
  intro t
  change -Complex.I * ((2 * Real.pi * localBlowupCompactTwoForm b x t : ℝ) : ℂ) = 0
  rw [hz]
  simp

theorem blowupLineCurvatureForm_compact_support (b : ℝ) (hb : 0 < b) :
    IsCompact (closure {x : LocalBlowup | blowupLineCurvatureForm b x ≠ 0}) :=
  (localBlowupCompactTwoForm_compact_support b hb).of_isClosed_subset isClosed_closure
    (closure_mono (blowupLineCurvatureForm_support_subset b))

end KnotHolonomy.Dots.Development.ImmersedCobordism

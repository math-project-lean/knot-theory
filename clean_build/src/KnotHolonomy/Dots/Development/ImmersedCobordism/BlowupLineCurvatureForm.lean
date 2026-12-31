import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupChartSectionCurvature

/-! # The global curvature covector characterized by the actual chart commutators

Its equality with the operator is proved in both entire covering charts for
all actual smooth sections. The normalization is explicitly iF/(2*pi).
No characteristic-class or relative-normal-class identification is made.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

abbrev LocalBlowupComplexTwoForm :=
  ∀ x : LocalBlowup, (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 2]→L[ℝ] ℂ

/-- The global representative whose actual operator characterization is below. -/
def blowupLineCurvatureForm (b : ℝ) : LocalBlowupComplexTwoForm :=
  fun x => (-Complex.I) • Complex.ofRealCLM.compContinuousAlternatingMap
    ((2 * Real.pi) • localBlowupCompactTwoForm b x)

def blowupComplexTwoFormChart (F : LocalBlowupComplexTwoForm)
    (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  (F (φ v)).compContinuousLinearMap (localBlowupChartTangent φ v)

theorem blowupLineCurvatureForm_chart (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup)
    (v : ℂ × ℂ) (t : Fin 2 → ℂ × ℂ) :
    blowupComplexTwoFormChart (blowupLineCurvatureForm b) φ v t =
      -Complex.I * (2 * Real.pi * localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ v t : ℝ) := rfl

theorem blowupLineCurvatureForm_north_operator (b : ℝ) (hb : 0 < b)
    (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (northBlowupFrom v))
    (hσ : ContDiff ℝ ∞ (fun v => (σ v).val)) (v h k : ℂ × ℂ) :
    blowupChartLineCommutator b northBlowupFrom σ h k v =
      blowupComplexTwoFormChart (blowupLineCurvatureForm b) northBlowupFrom v ![h,k] • σ v := by
  rw [blowupLineCurvatureForm_chart]
  exact blowupNorthChartLineCommutator_section b hb σ hσ v h k

theorem blowupLineCurvatureForm_south_operator (b : ℝ) (hb : 0 < b)
    (σ : ∀ v : ℂ × ℂ, BlowupLineFiber (southBlowupFrom v))
    (hσ : ContDiff ℝ ∞ (fun v => (σ v).val)) (v h k : ℂ × ℂ) :
    blowupChartLineCommutator b southBlowupFrom σ h k v =
      blowupComplexTwoFormChart (blowupLineCurvatureForm b) southBlowupFrom v ![h,k] • σ v := by
  rw [blowupLineCurvatureForm_chart]
  exact blowupSouthChartLineCommutator_section b hb σ hσ v h k

theorem blowupLineCurvatureForm_normalization (b : ℝ) (x : LocalBlowup)
    (t : Fin 2 → TangentSpace 𝓘(ℝ, ℂ × ℂ) x) :
    Complex.I * blowupLineCurvatureForm b x t / (2 * Real.pi : ℝ) =
      (localBlowupCompactTwoForm b x t : ℝ) := by
  change Complex.I * (-Complex.I * ((2 * Real.pi * localBlowupCompactTwoForm b x t : ℝ) : ℂ)) /
    ((2 * Real.pi : ℝ) : ℂ) = _
  have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  field_simp [hp]
  push_cast
  simp [mul_assoc]

def blowupCurvatureNormalizationMap : ℂ →L[ℝ] ℝ :=
  (1 / (2 * Real.pi)) • (Complex.reCLM.comp (Complex.I • ContinuousLinearMap.id ℝ ℂ))

def blowupNormalizedCurvatureForm (b : ℝ) : LocalBlowupTwoForm :=
  fun x => blowupCurvatureNormalizationMap.compContinuousAlternatingMap (blowupLineCurvatureForm b x)

theorem blowupNormalizedCurvatureForm_eq (b : ℝ) :
    blowupNormalizedCurvatureForm b = localBlowupCompactTwoForm b := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro t
  have h := congrArg Complex.re (blowupLineCurvatureForm_normalization b x t)
  change (1 / (2 * Real.pi)) * (Complex.I * blowupLineCurvatureForm b x t).re = _
  change ((Complex.I * blowupLineCurvatureForm b x t) / ((2 * Real.pi : ℝ) : ℂ)).re =
    localBlowupCompactTwoForm b x t at h
  rw [Complex.div_ofReal_re] at h
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using h

theorem blowupNormalizedCurvatureForm_exceptional_integral (b : ℝ) (hb : 0 < b) :
    exceptionalSphereIntrinsicIntegral
      (localBlowupFormExceptionalPullback (blowupNormalizedCurvatureForm b)) = -1 := by
  rw [blowupNormalizedCurvatureForm_eq]
  exact localBlowupCompactTwoForm_exceptional_integral b hb

end KnotHolonomy.Dots.Development.ImmersedCobordism

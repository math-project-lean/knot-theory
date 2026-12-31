import KnotHolonomy.Dots.Development.EuclideanDirac.MatrixTranslationContinuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantitative translation continuity of the actual Bessel H¹ value

The actual spatial translation has its exact Fourier phase.  The elementary
bound |exp(it)-1| ≤ |t|, together with the already proved normalized Bessel
derivative-symbol bound, gives a uniform O(|z|) translation estimate on the
H¹ unit ball.  No regularity or approximation estimate is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology MeasureTheory FourierTransform
open scoped ENNReal NNReal SchwartzMap BoundedContinuousFunction

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

def spatialTranslationCLM (z : Spatial) : SpatialL2 →L[ℂ] SpatialL2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Spatial => x + -z)
    (measurePreserving_add_right volume (-z))).toContinuousLinearMap

@[simp] theorem spatialTranslationCLM_apply (z : Spatial) (u : SpatialL2) :
    spatialTranslationCLM z u = translateSpatialL2 z u := rfl

def spatialTranslationPhase (z xi : Spatial) : ℂ :=
  (Real.fourierChar (-inner ℝ z xi) : ℂ)

theorem spatialTranslationPhase_continuous (z : Spatial) : Continuous (spatialTranslationPhase z) := by
  exact continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id).neg)

@[simp] theorem norm_spatialTranslationPhase (z xi : Spatial) :
    ‖spatialTranslationPhase z xi‖ = 1 := Circle.norm_coe _

def spatialTranslationPhaseCoefficient (z : Spatial) : Spatial →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (spatialTranslationPhase z)
    (spatialTranslationPhase_continuous z) 1
    (fun xi => (norm_spatialTranslationPhase z xi).le)

@[simp] theorem spatialTranslationPhaseCoefficient_apply (z xi : Spatial) :
    spatialTranslationPhaseCoefficient z xi = spatialTranslationPhase z xi := rfl

theorem translateSpatialL2_schwartz (z : Spatial) (f : 𝓢(Spatial, ComplexForm)) :
    translateSpatialL2 z (f.toLp 2 volume) = (SchwartzMap.compSubConstCLM ℂ z f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [translateSpatialL2_ae z (f.toLp 2 volume),
    (measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae
      (f.coeFn_toLp 2 volume),
    (SchwartzMap.compSubConstCLM ℂ z f).coeFn_toLp 2 volume] with x hx hf ht
  rw [hx, ht]
  simpa only [SchwartzMap.compSubConstCLM_apply, sub_eq_add_neg, Function.comp_apply] using hf

theorem spatialSchwartzTranslation_fourier (z : Spatial) (f : 𝓢(Spatial, ComplexForm))
    (xi : Spatial) :
    𝓕 (SchwartzMap.compSubConstCLM ℂ z f) xi = spatialTranslationPhase z xi • 𝓕 f xi := by
  have hf : (SchwartzMap.compSubConstCLM ℂ z f : Spatial → ComplexForm) =
      (f : Spatial → ComplexForm) ∘ (fun x : Spatial => x + -z) := by
    funext x
    simp only [SchwartzMap.compSubConstCLM_apply, Function.comp_apply, sub_eq_add_neg]
  rw [SchwartzMap.fourier_coe, hf, SchwartzMap.fourier_coe]
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ Spatial) (f : Spatial → ComplexForm) (-z)) xi
  simpa only [spatialTranslationPhase, Real.fourier_eq, VectorFourier.fourierIntegral,
    innerₗ_apply_apply, inner_neg_left, Circle.smul_def] using h

theorem spatialL2Translation_fourier (z : Spatial) (u : SpatialL2) :
    𝓕 (translateSpatialL2 z u) =
      BoundedMultiplier.clm volume (spatialTranslationPhaseCoefficient z) (𝓕 u) := by
  let L : SpatialL2 →L[ℂ] SpatialL2 := (fourierCLM ℂ SpatialL2).comp (spatialTranslationCLM z)
  let R : SpatialL2 →L[ℂ] SpatialL2 :=
    (BoundedMultiplier.clm volume (spatialTranslationPhaseCoefficient z)).comp
      (fourierCLM ℂ SpatialL2)
  have he : (L : SpatialL2 → SpatialL2) = R :=
    (SchwartzMap.denseRange_toLpCLM (E := Spatial) (F := ComplexForm)
      (p := 2) (μ := volume) (by simp)).equalizer L.continuous R.continuous (by
      funext f
      change 𝓕 (translateSpatialL2 z (f.toLp 2 volume)) =
        BoundedMultiplier.clm volume (spatialTranslationPhaseCoefficient z) (𝓕 (f.toLp 2 volume))
      rw [translateSpatialL2_schwartz, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
      apply Lp.ext
      simp only [BoundedMultiplier.clm_apply]
      filter_upwards [(𝓕 (SchwartzMap.compSubConstCLM ℂ z f)).coeFn_toLp 2 volume,
        BoundedMultiplier.linearMap_ae volume (spatialTranslationPhaseCoefficient z) ((𝓕 f).toLp 2 volume),
        (𝓕 f).coeFn_toLp 2 volume] with xi ht hm hf
      rw [ht, hm, hf]
      exact spatialSchwartzTranslation_fourier z f xi)
  exact congrFun he u

/-- The actual normalized phase difference has the explicit derivative
bound dictated by the pinned Fourier normalization. -/
theorem spatialTranslationPhase_valueSymbol_bound (z xi : Spatial) :
    ‖(spatialTranslationPhase z xi - 1) * EuclideanDerivatives.valueSymbol xi‖ ≤
      2 * Real.pi * ‖z‖ := by
  have hp : ‖spatialTranslationPhase z xi - 1‖ ≤
      2 * Real.pi * |inner ℝ xi z| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (-inner ℝ z xi))
    simpa only [spatialTranslationPhase, Real.fourierChar_apply, mul_comm Complex.I,
      Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      Nat.abs_ofNat, real_inner_comm z xi] using h
  have hv : 0 ≤ (1 + ‖xi‖ ^ 2) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  calc
    _ = ‖spatialTranslationPhase z xi - 1‖ *
        (1 + ‖xi‖ ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [norm_mul, EuclideanDerivatives.valueSymbol, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hv]
    _ ≤ (2 * Real.pi * |inner ℝ xi z|) *
        (1 + ‖xi‖ ^ 2) ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hp hv
    _ = (2 * Real.pi) * ‖EuclideanDerivatives.derivativeSymbol z xi‖ := by
      rw [EuclideanDerivatives.derivativeSymbol, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg hv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (EuclideanDerivatives.norm_derivativeSymbol_le z xi)
      (by positivity)

/-- Uniform translation control of the actual H¹ value. -/
theorem spatialH1_value_translation_bound (z : Spatial) (u : SpatialH1) :
    ‖translateSpatialL2 z (EuclideanDerivatives.value u) - EuclideanDerivatives.value u‖ ≤
      (2 * Real.pi * ‖z‖) * ‖u‖ := by
  have hv : 𝓕 (EuclideanDerivatives.value u) =
      BoundedMultiplier.clm volume EuclideanDerivatives.valueCoefficient (𝓕 u.toLp) := by
    simp only [EuclideanDerivatives.value_apply, EuclideanDerivatives.multiplier_apply,
      fourier_fourierInv_eq]
  rw [← Lp.norm_fourier_eq (translateSpatialL2 z (EuclideanDerivatives.value u) -
    EuclideanDerivatives.value u)]
  change ‖(fourierCLM ℂ SpatialL2) (translateSpatialL2 z (EuclideanDerivatives.value u) -
    EuclideanDerivatives.value u)‖ ≤ _
  rw [map_sub]
  change ‖𝓕 (translateSpatialL2 z (EuclideanDerivatives.value u)) -
    𝓕 (EuclideanDerivatives.value u)‖ ≤ _
  rw [spatialL2Translation_fourier, hv]
  have h : ‖BoundedMultiplier.clm volume (spatialTranslationPhaseCoefficient z)
      (BoundedMultiplier.clm volume EuclideanDerivatives.valueCoefficient (𝓕 u.toLp)) -
      BoundedMultiplier.clm volume EuclideanDerivatives.valueCoefficient (𝓕 u.toLp)‖ ≤
      (2 * Real.pi * ‖z‖) * ‖𝓕 u.toLp‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub
      (BoundedMultiplier.clm volume (spatialTranslationPhaseCoefficient z)
        (BoundedMultiplier.clm volume EuclideanDerivatives.valueCoefficient (𝓕 u.toLp)))
      (BoundedMultiplier.clm volume EuclideanDerivatives.valueCoefficient (𝓕 u.toLp)),
      BoundedMultiplier.linearMap_ae volume (spatialTranslationPhaseCoefficient z)
        (BoundedMultiplier.clm volume EuclideanDerivatives.valueCoefficient (𝓕 u.toLp)),
      BoundedMultiplier.linearMap_ae volume EuclideanDerivatives.valueCoefficient (𝓕 u.toLp)]
      with xi hd hp hvxi
    simp only [BoundedMultiplier.clm_apply] at hd hp hvxi ⊢
    rw [hd]
    simp only [Pi.sub_apply]
    rw [hp, hvxi]
    change ‖spatialTranslationPhase z xi • (EuclideanDerivatives.valueSymbol xi • (𝓕 u.toLp) xi) -
      EuclideanDerivatives.valueSymbol xi • (𝓕 u.toLp) xi‖ ≤ _
    have heq : spatialTranslationPhase z xi • (EuclideanDerivatives.valueSymbol xi • (𝓕 u.toLp) xi) -
        EuclideanDerivatives.valueSymbol xi • (𝓕 u.toLp) xi =
        ((spatialTranslationPhase z xi - 1) * EuclideanDerivatives.valueSymbol xi) • (𝓕 u.toLp) xi := by
      rw [sub_mul, one_mul, sub_smul, smul_smul]
    rw [heq, norm_smul]
    exact mul_le_mul_of_nonneg_right (spatialTranslationPhase_valueSymbol_bound z xi) (norm_nonneg _)
  simpa only [Lp.norm_fourier_eq, BesselPotentialSpace.norm_toLp_eq] using h

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge

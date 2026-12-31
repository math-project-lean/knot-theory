import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialSmoothingIdentification
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialH1Translation
import KnotHolonomy.Dots.Development.EuclideanDirac.NormalizedMollifier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Actual spatial Rellich compactness from proved smoothing estimates

The Fourier translation estimate gives quantitative mollifier convergence
uniformly on the actual Bessel H¹ unit ball.  The mollified maps after a
genuine compact input cutoff are compact by the kernel theorem.  Passing to
the operator-norm limit proves compactness for bounded maps into H¹ whose
actual L² values have a common compact support.

All approximation operators and their estimates are constructed here.
There is no compactness, total-boundedness, or approximation certificate in
the hypotheses.  A native application must provide its actual bounded H¹
map and its actual geometric support; the inner native map is constructed
independently in `NativeLocalFirstRegularity`.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal SchwartzMap ContDiff

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

def spatialKernelFirstMoment (k : 𝓢(Spatial, ℂ)) : ℝ :=
  ∫ z : Spatial, ‖k z‖ * ‖z‖

theorem spatialKernelFirstMoment_nonneg (k : 𝓢(Spatial, ℂ)) :
    0 ≤ spatialKernelFirstMoment k := integral_nonneg (fun z => by positivity)

theorem spatialKernelFirstMoment_integrable (k : 𝓢(Spatial, ℂ))
    (hk : HasCompactSupport k) : Integrable (fun z : Spatial => ‖k z‖ * ‖z‖) volume :=
  (k.continuous.norm.mul continuous_norm).integrable_of_hasCompactSupport hk.norm.mul_right

theorem spatialScaledTranslation_integrable (k : 𝓢(Spatial, ℂ))
    (hk : HasCompactSupport k) (epsilon : ℝ) (u : SpatialL2) :
    Integrable (fun z : Spatial => k z • translateSpatialL2 (epsilon • z) u) volume := by
  have hz : Continuous (fun z : Spatial => epsilon • z) := by fun_prop
  have ht : Continuous (fun z : Spatial => translateSpatialL2 (epsilon • z) u) :=
    (continuous_translateSpatialL2 u).comp hz
  have hc : HasCompactSupport (fun z : Spatial => k z • translateSpatialL2 (epsilon • z) u) :=
    hk.smul_right
  exact (k.continuous.smul ht).integrable_of_hasCompactSupport hc

/-- The explicit O(epsilon) estimate on the actual Bessel H¹ ball. -/
theorem spatialH1_mollification_bound (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k)
    (hm : (∫ z : Spatial, k z) = 1) (epsilon : ℝ) (he : 0 < epsilon) (u : SpatialH1) :
    ‖schwartzConvolutionL2 (rescaledSchwartz epsilon he k hk)
        (EuclideanDerivatives.value u) - EuclideanDerivatives.value u‖ ≤
      (2 * Real.pi * spatialKernelFirstMoment k) * epsilon * ‖u‖ := by
  have hconst : (∫ z : Spatial, k z • EuclideanDerivatives.value u) =
      EuclideanDerivatives.value u := by rw [integral_smul_const, hm, one_smul]
  have hi := spatialScaledTranslation_integrable k hk epsilon (EuclideanDerivatives.value u)
  have hj : Integrable (fun z : Spatial => k z • EuclideanDerivatives.value u) volume :=
    (k.integrable (μ := volume)).smul_const (EuclideanDerivatives.value u)
  have hdiff := (integral_sub hi hj).symm
  rw [hconst] at hdiff
  rw [rescaledConvolution_eq_scaledTranslationIntegral, scaledTranslationIntegral, hdiff]
  have hpoint (z : Spatial) :
      ‖k z • translateSpatialL2 (epsilon • z) (EuclideanDerivatives.value u) -
        k z • EuclideanDerivatives.value u‖ ≤
      (‖k z‖ * ‖z‖) * (2 * Real.pi * epsilon * ‖u‖) := by
    rw [← smul_sub, norm_smul]
    have h := mul_le_mul_of_nonneg_left
      (spatialH1_value_translation_bound (epsilon • z) u) (norm_nonneg (k z))
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos he, mul_assoc,
      mul_left_comm, mul_comm] using h
  calc
    _ ≤ ∫ z : Spatial, ‖k z • translateSpatialL2 (epsilon • z) (EuclideanDerivatives.value u) -
        k z • EuclideanDerivatives.value u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Spatial, (‖k z‖ * ‖z‖) * (2 * Real.pi * epsilon * ‖u‖) :=
      integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _)
        ((spatialKernelFirstMoment_integrable k hk).mul_const _)
        (Eventually.of_forall hpoint)
    _ = _ := by rw [integral_mul_const]; unfold spatialKernelFirstMoment; ring

/-- Genuine Rellich compactness for a bounded actual H¹ map with a fixed
compact support of its L² values.  This is a proved analytic theorem,
not an assumed compactness predicate. -/
theorem spatialRellich_of_fixed_support
    {D : Type*} [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    (L : D →L[ℝ] SpatialH1) (S : Set Spatial) (hS : IsCompact S)
    (hs : ∀ u : D, ∀ᵐ x : Spatial ∂volume, x ∉ S → (EuclideanDerivatives.value (L u)) x = 0) :
    IsCompactOperator (((EuclideanDerivatives.value (E := Spatial) (F := ComplexForm)).restrictScalars ℝ).comp L) := by
  obtain ⟨r, hr, hSr⟩ := hS.isBounded.subset_closedBall_lt 0 (0 : Spatial)
  let bump : ContDiffBump (0 : Spatial) := {
    rIn := r
    rOut := r + 1
    rIn_pos := hr
    rIn_lt_rOut := by linarith }
  let etaReal : 𝓢(Spatial, ℝ) := bump.hasCompactSupport.toSchwartzMap bump.contDiff
  let eta : 𝓢(Spatial, ℂ) := realSchwartz etaReal
  have heta : HasCompactSupport eta :=
    bump.hasCompactSupport.comp_left Complex.ofReal_zero
  let V : D →L[ℝ] SpatialL2 :=
    ((EuclideanDerivatives.value (E := Spatial) (F := ComplexForm)).restrictScalars ℝ).comp L
  have hcut (u : D) : schwartzL2Product eta (V u) = V u := by
    apply Lp.ext
    filter_upwards [schwartzL2Product_ae eta (V u), hs u] with x hx hsx
    rw [hx]
    by_cases hxS : x ∈ S
    · have hb := bump.one_of_mem_closedBall (hSr hxS)
      change (bump x : ℂ) • V u x = V u x
      rw [hb, Complex.ofReal_one, one_smul]
    · have hzero : V u x = 0 := hsx hxS
      rw [hzero, smul_zero]
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let k (n : ℕ) : 𝓢(Spatial, ℂ) :=
    rescaledSchwartz (e n) (he n) normalizedMollifier normalizedMollifier_compact
  have hk (n : ℕ) : HasCompactSupport (k n) :=
    rescaledKernel_compact (e n) (he n) normalizedMollifier normalizedMollifier_compact
  let F (n : ℕ) : D →L[ℝ] SpatialL2 :=
    ((schwartzConvolutionCLM (k n) (hk n)).restrictScalars ℝ).comp V
  have hFc (n : ℕ) : IsCompactOperator (F n) := by
    have hEq : F n =
        (((schwartzConvolutionCLM (k n) (hk n)).restrictScalars ℝ).comp
          ((schwartzL2Product eta).restrictScalars ℝ)).comp V := by
      ext u : 1
      change schwartzConvolutionL2 (k n) (V u) =
        schwartzConvolutionL2 (k n) (schwartzL2Product eta (V u))
      rw [hcut]
    rw [hEq]
    exact (spatialCutoffConvolution_isCompact (k n) (hk n) eta heta).comp_clm V
  let C : ℝ := (2 * Real.pi * spatialKernelFirstMoment normalizedMollifier) * ‖L‖
  have hmoment := spatialKernelFirstMoment_nonneg normalizedMollifier
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (n : ℕ) : ‖F n - V‖ ≤ C * e n := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (he n).le)
    intro u
    change ‖schwartzConvolutionL2 (k n) (EuclideanDerivatives.value (L u)) -
      EuclideanDerivatives.value (L u)‖ ≤ _
    calc
      _ ≤ (2 * Real.pi * spatialKernelFirstMoment normalizedMollifier) * e n * ‖L u‖ :=
        spatialH1_mollification_bound normalizedMollifier normalizedMollifier_compact
          normalizedMollifier_integral (e n) (he n) (L u)
      _ ≤ (2 * Real.pi * spatialKernelFirstMoment normalizedMollifier) * e n * (‖L‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm u) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hlim : Tendsto F atTop (𝓝 V) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _) hbound
    simpa only [mul_zero] using tendsto_const_nhds.mul he0
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hFc)

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge

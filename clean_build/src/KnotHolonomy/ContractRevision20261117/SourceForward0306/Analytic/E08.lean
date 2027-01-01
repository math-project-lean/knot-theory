import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06Convergence
import Mathlib.Analysis.Fourier.LpSpace
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeFiniteFourier
open NativeEuclideanL2

/-- Complexification is used only for the Fourier calculation. The input
real coefficient space remains the actual finite NativeE r from E06. -/
abbrev ComplexCoefficient (r : ℕ) := EuclideanSpace ℂ (Fin r)

def coefficientComplexifyLinear (r : ℕ) : NativeE r →ₗ[ℝ] ComplexCoefficient r where
  toFun u := WithLp.toLp 2 (fun j => (u j : ℂ))
  map_add' := by intro u v; ext j; simp
  map_smul' := by intro c u; ext j; simp

theorem coefficientComplexify_norm (r : ℕ) (u : NativeE r) :
    ‖coefficientComplexifyLinear r u‖ = ‖u‖ := by
  have hs : ‖coefficientComplexifyLinear r u‖^2 = ‖u‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun t : ℝ => t^2) (Complex.ofRealLI.norm_map (u j))
  nlinarith [norm_nonneg (coefficientComplexifyLinear r u), norm_nonneg u]

def coefficientComplexify (r : ℕ) : NativeE r →ₗᵢ[ℝ] ComplexCoefficient r where
  toLinearMap := coefficientComplexifyLinear r
  norm_map' := coefficientComplexify_norm r

def coefficientRealPartLinear (r : ℕ) : ComplexCoefficient r →ₗ[ℝ] NativeE r where
  toFun u := WithLp.toLp 2 (fun j => (u j).re)
  map_add' := by intro u v; ext j; simp
  map_smul' := by intro c u; ext j; simp

def coefficientRealPart (r : ℕ) : ComplexCoefficient r →L[ℝ] NativeE r :=
  LinearMap.toContinuousLinearMap (coefficientRealPartLinear r)

theorem coefficientRealPart_complexify (r : ℕ) (u : NativeE r) :
    coefficientRealPart r (coefficientComplexify r u) = u := by
  ext j
  change ((u j : ℂ)).re = u j
  simp

/-- Literal finite-coefficient L2 map; no ambient native H0-to-Lp onto
assumption is used. Its input is the actual E06 coefficient L2 carrier. -/
def complexifyL2 (d r : ℕ) : ChartL2 d r →L[ℝ]
    Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d)) :=
  (coefficientComplexify r).toContinuousLinearMap.compLpL 2 volume

def realPartL2 (d r : ℕ) : Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d)) →L[ℝ]
    ChartL2 d r := (coefficientRealPart r).compLpL 2 volume

theorem complexifyL2_norm (d r : ℕ) (u : ChartL2 d r) : ‖complexifyL2 d r u‖ = ‖u‖ := by
  have heq : (fun x => ‖complexifyL2 d r u x‖) =ᵐ[volume] (fun x => ‖u x‖) := by
    filter_upwards [(coefficientComplexify r).toContinuousLinearMap.coeFn_compLpL u] with x hx
    change ‖((coefficientComplexify r).toContinuousLinearMap.compLpL 2 volume u) x‖ = _
    rw [hx]
    exact (coefficientComplexify r).norm_map (u x)
  have he : eLpNorm (complexifyL2 d r u) 2 volume = eLpNorm u 2 volume := by
    rw [← eLpNorm_norm _ (Lp.aestronglyMeasurable (complexifyL2 d r u)),
      ← eLpNorm_norm _ (Lp.aestronglyMeasurable u)]
    exact eLpNorm_congr_ae heq
  exact congrArg ENNReal.toReal he

def complexifyL2Isometry (d r : ℕ) : ChartL2 d r →ₗᵢ[ℝ]
    Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d)) where
  toLinearMap := (complexifyL2 d r).toLinearMap
  norm_map' := complexifyL2_norm d r

theorem realPartL2_complexify (d r : ℕ) (u : ChartL2 d r) :
    realPartL2 d r (complexifyL2 d r u) = u := by
  apply Lp.ext
  filter_upwards [(coefficientRealPart r).coeFn_compLpL (complexifyL2 d r u),
    (coefficientComplexify r).toContinuousLinearMap.coeFn_compLpL u] with x hx hy
  change ((coefficientRealPart r).compLpL 2 volume (complexifyL2 d r u)) x = _
  change complexifyL2 d r u x = coefficientComplexify r (u x) at hy
  rw [hx,hy]
  exact coefficientRealPart_complexify r (u x)

/-- The already installed Fourier-Plancherel substrate at the actual finite
complex coefficient space, not a reproof or an arbitrary Hilbert carrier. -/
def finiteComplexFourier (d r : ℕ) :
    Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d)) ≃ₗᵢ[ℂ]
      Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d)) :=
  Lp.fourierTransformₗᵢ (NativeE d) (ComplexCoefficient r)

def realCoefficientFourier (d r : ℕ) : ChartL2 d r →ₗᵢ[ℝ]
    Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d)) where
  toLinearMap := ((finiteComplexFourier d r).toLinearEquiv.restrictScalars ℝ).toLinearMap.comp
    (complexifyL2 d r).toLinearMap
  norm_map' := by
    intro u
    change ‖finiteComplexFourier d r (complexifyL2 d r u)‖ = ‖u‖
    rw [(finiteComplexFourier d r).norm_map,complexifyL2_norm]

def realCoefficientFourierInverse (d r : ℕ)
    (u : Lp (ComplexCoefficient r) 2 (volume : Measure (NativeE d))) : ChartL2 d r :=
  realPartL2 d r ((finiteComplexFourier d r).symm u)

theorem realCoefficientFourier_norm (d r : ℕ) (u : ChartL2 d r) :
    ‖realCoefficientFourier d r u‖ = ‖u‖ := (realCoefficientFourier d r).norm_map u

theorem realCoefficientFourier_leftInverse (d r : ℕ) (u : ChartL2 d r) :
    realCoefficientFourierInverse d r (realCoefficientFourier d r u) = u := by
  change realPartL2 d r ((finiteComplexFourier d r).symm
    ((finiteComplexFourier d r) (complexifyL2 d r u))) = u
  rw [(finiteComplexFourier d r).symm_apply_apply]
  exact realPartL2_complexify d r u

end NativeFiniteFourier
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.complexifyL2_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.realCoefficientFourier_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteFourier.realCoefficientFourier_leftInverse

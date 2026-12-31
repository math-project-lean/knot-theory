import KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanSchwartzCore
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The genuine four-dimensional flat Coulomb/self-dual principal symbol

Coordinates use the existing oriented Euclidean four-space. The output is
`d* ⊕ sqrt(2) d+`, with self-dual pairs (01+23), (02+31), (03+12).
The coefficient space here is the actual complex Euclidean Hilbert space
of four scalar components. No Elementwise matrix norm or su(2) trace norm
is substituted for this coefficient norm.
-/
noncomputable section
open scoped Matrix InnerProductSpace
open EuclideanSpace

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace CoulombASD

abbrev Base := KnotHolonomy.Dots.SharedGeometry.E4
abbrev Coeff := EuclideanSpace ℂ (Fin 4)

/-- Real symbol of the normalized flat Coulomb/self-dual operator. -/
def symbolMatrix (ξ : Base) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-(ξ 0 : ℂ), -(ξ 1 : ℂ), -(ξ 2 : ℂ), -(ξ 3 : ℂ);
     -(ξ 1 : ℂ),  (ξ 0 : ℂ), -(ξ 3 : ℂ),  (ξ 2 : ℂ);
     -(ξ 2 : ℂ),  (ξ 3 : ℂ),  (ξ 0 : ℂ), -(ξ 1 : ℂ);
     -(ξ 3 : ℂ), -(ξ 2 : ℂ),  (ξ 1 : ℂ),  (ξ 0 : ℂ)]

/-- Algebraic ellipticity in the actual Euclidean coordinates; no operator adjoint is asserted. -/
theorem symbol_conjTranspose_mul (ξ : Base) :
    (symbolMatrix ξ)ᴴ * symbolMatrix ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hn : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + ((ξ 1) ^ 2 + ((ξ 2) ^ 2 + (ξ 3) ^ 2)) := by
    simpa [Fin.sum_univ_succ] using EuclideanSpace.real_norm_sq_eq ξ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symbolMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, hn] <;> ring

/-- The literal action on the four complex scalar components, with Hilbert coefficient norm. -/
def symbolVector (ξ : Base) (a : Coeff) : Coeff :=
  WithLp.toLp 2 (symbolMatrix ξ *ᵥ (fun i => a i))

/-- The principal-symbol inner product calculation is in the declared Hilbert coefficient space. -/
theorem symbol_inner (ξ : Base) (a : Coeff) :
    inner ℂ (symbolVector ξ a) (symbolVector ξ a) =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) * inner ℂ a a := by
  change (symbolMatrix ξ *ᵥ (fun i => a i)) ⬝ᵥ star (symbolMatrix ξ *ᵥ (fun i => a i)) = _
  rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    symbol_conjTranspose_mul]
  simp only [Matrix.vecMul_smul, Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm]
  rfl

/-- Exact symbol norm identity, including zero frequency. -/
theorem norm_symbolVector_sq (ξ : Base) (a : Coeff) :
    ‖symbolVector ξ a‖ ^ 2 = ‖ξ‖ ^ 2 * ‖a‖ ^ 2 := by
  calc
    ‖symbolVector ξ a‖ ^ 2 = (inner ℂ (symbolVector ξ a) (symbolVector ξ a)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = ‖ξ‖ ^ 2 * (inner ℂ a a).re := by
      rw [symbol_inner]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    _ = _ := congrArg (fun r : ℝ => ‖ξ‖ ^ 2 * r) (norm_sq_eq_re_inner (𝕜 := ℂ) a).symm

@[simp] theorem norm_symbolVector (ξ : Base) (a : Coeff) :
    ‖symbolVector ξ a‖ = ‖ξ‖ * ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  exact norm_symbolVector_sq ξ a

def symbolLinearMap (ξ : Base) : Coeff →ₗ[ℂ] Coeff where
  toFun := symbolVector ξ
  map_add' a b := by
    ext i
    change (symbolMatrix ξ *ᵥ (fun j => a j + b j)) i =
      (symbolMatrix ξ *ᵥ (fun j => a j)) i + (symbolMatrix ξ *ᵥ (fun j => b j)) i
    exact congrFun (Matrix.mulVec_add _ _ _) i
  map_smul' c a := by
    ext i
    change (symbolMatrix ξ *ᵥ (fun j => c * a j)) i = c * (symbolMatrix ξ *ᵥ (fun j => a j)) i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

def symbolCLM (ξ : Base) : Coeff →L[ℂ] Coeff :=
  (symbolLinearMap ξ).mkContinuous ‖ξ‖ (fun a => (norm_symbolVector ξ a).le)

@[simp] theorem symbolCLM_apply (ξ : Base) (a : Coeff) : symbolCLM ξ a = symbolVector ξ a := rfl

theorem norm_symbolCLM_le (ξ : Base) : ‖symbolCLM ξ‖ ≤ ‖ξ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun a => (norm_symbolVector ξ a).le)

/-- The actual Fourier convention multiplies this real symbol by 2πi. -/
def fourierSymbol (ξ : Base) : Coeff →L[ℂ] Coeff :=
  (2 * (Real.pi : ℂ) * Complex.I) • symbolCLM ξ

theorem norm_fourierSymbol_apply_sq (ξ : Base) (a : Coeff) :
    ‖fourierSymbol ξ a‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖a‖ ^ 2 := by
  change ‖(2 * (Real.pi : ℂ) * Complex.I) • symbolVector ξ a‖ ^ 2 = _
  rw [norm_smul, mul_pow, norm_symbolVector_sq]
  have hn : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by simp
  rw [hn]
  ring

/-- Zero frequency is genuinely present; this symbol calculation does not yield a global inverse. -/
@[simp] theorem symbol_zero : symbolCLM 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  apply norm_eq_zero.mp
  rw [symbolCLM_apply, norm_symbolVector, norm_zero, zero_mul]

end CoulombASD
end KnotHolonomy.Dots.Development.SingularAnalysis

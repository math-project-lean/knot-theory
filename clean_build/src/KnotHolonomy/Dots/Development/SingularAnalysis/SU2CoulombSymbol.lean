import KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneFormCoefficients

/-!
# The normalized Coulomb/selfdual principal symbol with full su(2) colours

The source is the literal four-form-index, three-colour complex Hilbert space.
Projection to each colour is proved to recover the already verified scalar 4D
symbol, and the exact Hilbert norm decomposition supplies the coloured identity.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix InnerProductSpace

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm

/-- The genuine normalized four-dimensional symbol on all three colour components. -/
def symbolVector (ξ : Base) (a : ComplexForm) : ComplexForm :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2
    (fun c => CoulombASD.symbolVector ξ (colorProjection c a) i))

@[simp] theorem colorProjection_symbol (ξ : Base) (a : ComplexForm) (c : Fin 3) :
    colorProjection c (symbolVector ξ a) = CoulombASD.symbolVector ξ (colorProjection c a) := by
  ext i
  rfl

/-- Exact ellipticity in the actual twelve-component complex Hilbert norm. -/
theorem norm_symbolVector_sq (ξ : Base) (a : ComplexForm) :
    ‖symbolVector ξ a‖ ^ 2 = ‖ξ‖ ^ 2 * ‖a‖ ^ 2 := by
  rw [complex_norm_sq_colors]
  simp_rw [colorProjection_symbol, CoulombASD.norm_symbolVector_sq]
  rw [← Finset.mul_sum, ← complex_norm_sq_colors]

@[simp] theorem norm_symbolVector (ξ : Base) (a : ComplexForm) :
    ‖symbolVector ξ a‖ = ‖ξ‖ * ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact norm_symbolVector_sq ξ a

def symbolLinear (ξ : Base) : ComplexForm →ₗ[ℂ] ComplexForm where
  toFun := symbolVector ξ
  map_add' a b := by
    ext i c
    change CoulombASD.symbolCLM ξ (colorProjection c (a + b)) i =
      (CoulombASD.symbolCLM ξ (colorProjection c a)) i + (CoulombASD.symbolCLM ξ (colorProjection c b)) i
    rw [map_add, map_add]
    rfl
  map_smul' z a := by
    ext i c
    change CoulombASD.symbolCLM ξ (colorProjection c (z • a)) i =
      z * (CoulombASD.symbolCLM ξ (colorProjection c a)) i
    rw [map_smul, map_smul]
    rfl

def symbolCLM (ξ : Base) : ComplexForm →L[ℂ] ComplexForm :=
  (symbolLinear ξ).mkContinuous ‖ξ‖ (fun a => (norm_symbolVector ξ a).le)

@[simp] theorem symbolCLM_apply (ξ : Base) (a : ComplexForm) : symbolCLM ξ a = symbolVector ξ a := rfl

theorem norm_symbolCLM_le (ξ : Base) : ‖symbolCLM ξ‖ ≤ ‖ξ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun a => (norm_symbolVector ξ a).le)

/-- Exact scalar-colour operator bridge, with unchanged form indices and signs. -/
theorem colorProjection_symbolCLM (ξ : Base) (a : ComplexForm) (c : Fin 3) :
    colorProjection c (symbolCLM ξ a) = CoulombASD.symbolCLM ξ (colorProjection c a) :=
  colorProjection_symbol ξ a c

/-- Fourier normalization remains 2 pi i on this genuine full-colour coefficient space. -/
def fourierSymbol (ξ : Base) : ComplexForm →L[ℂ] ComplexForm :=
  (2 * (Real.pi : ℂ) * Complex.I) • symbolCLM ξ

theorem norm_fourierSymbol_apply_sq (ξ : Base) (a : ComplexForm) :
    ‖fourierSymbol ξ a‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖a‖ ^ 2 := by
  change ‖(2 * (Real.pi : ℂ) * Complex.I) • symbolVector ξ a‖ ^ 2 = _
  rw [norm_smul, mul_pow, norm_symbolVector_sq]
  have hn : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by simp
  rw [hn]
  ring

@[simp] theorem symbol_zero : symbolCLM 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  apply norm_eq_zero.mp
  rw [symbolCLM_apply, norm_symbolVector, norm_zero, zero_mul]

/-- Real symbol coefficients preserve the physical real colour subspace. -/
theorem symbol_conjugation (ξ : Base) (a : ComplexForm) :
    conjugation (symbolVector ξ a) = symbolVector ξ (conjugation a) := by
  ext i c
  fin_cases i <;>
    simp [conjugation_apply, SU2ComplexCoefficient.conjugation_apply,
      SU2ComplexCoefficient.realConjugate_apply, symbolVector,
      CoulombASD.symbolVector, CoulombASD.symbolMatrix, colorProjection_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm

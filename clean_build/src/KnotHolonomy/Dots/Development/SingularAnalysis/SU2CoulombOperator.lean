import KnotHolonomy.Dots.Development.SingularAnalysis.SU2CoulombSymbol
import KnotHolonomy.Dots.Development.SingularAnalysis.FourierCoefficientMap

/-!
# The actual flat four-dimensional Coulomb/self-dual differential block

This is the literal four-direction differential operator on the fixed
Euclidean Bessel H¹ domain, with Hilbert four-form-index and three-colour coefficients.
The smooth-core theorem identifies it with actual Fréchet derivatives.
It is unrelated to the one-dimensional angular inverse except through
shared functional-analytic infrastructure.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory FourierTransform
open scoped Matrix SchwartzMap LineDeriv

namespace KnotHolonomy.Dots.Development.SingularAnalysis
namespace SU2OneForm

abbrev OneFormH1 := EuclideanDerivatives.H1 Base ComplexForm
abbrev TargetL2 := EuclideanDerivatives.L2 Base ComplexForm

abbrev direction := CoulombASD.direction

def coefficient (j : Fin 4) : ComplexForm →L[ℂ] ComplexForm := symbolCLM (direction j)

def partialDerivative (j : Fin 4) : OneFormH1 →L[ℂ] TargetL2 := EuclideanDerivatives.derivative (direction j)

/-- The actual normalized Coulomb/self-dual block `d* ⊕ sqrt(2) d+`. -/
def flatOperator : OneFormH1 →L[ℂ] TargetL2 :=
  ∑ j : Fin 4, ((coefficient j).compLpL 2 volume).comp (partialDerivative j)

@[simp] theorem flatOperator_apply (u : OneFormH1) :
    flatOperator u = ∑ j : Fin 4, (coefficient j).compLp (partialDerivative j u) := by
  simp only [flatOperator, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- Its action on an actual derivative tensor; the tensor is not a field containing the desired PDE. -/
def applyDerivative (L : Base →L[ℝ] ComplexForm) : ComplexForm := ∑ j : Fin 4, coefficient j (L (direction j))

/-- The exact four component/sign formulas in the standard oriented coordinates. -/
theorem applyDerivative_components (L : Base →L[ℝ] ComplexForm) :
    applyDerivative L = WithLp.toLp 2
      ![-(L (direction 0) 0) - L (direction 1) 1 - L (direction 2) 2 - L (direction 3) 3,
        L (direction 0) 1 - L (direction 1) 0 + L (direction 2) 3 - L (direction 3) 2,
        L (direction 0) 2 - L (direction 2) 0 + L (direction 3) 1 - L (direction 1) 3,
        L (direction 0) 3 - L (direction 3) 0 + L (direction 1) 2 - L (direction 2) 1] := by
  ext i c
  fin_cases i <;>
    simp [applyDerivative, coefficient, symbolCLM_apply, symbolVector, CoulombASD.symbolVector, CoulombASD.symbolMatrix, colorProjection_apply,
      direction, CoulombASD.direction, EuclideanSpace.basisFun_apply, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The differential block really agrees a.e. with the actual Fréchet-derivative formula on its dense core. -/
theorem flatOperator_onSchwartz_ae (a : 𝓢(Base, ComplexForm)) :
    flatOperator (EuclideanSchwartzCore.lift a) =ᵐ[volume]
      (fun x => applyDerivative (fderiv ℝ (fun y => a y) x)) := by
  have hj : ∀ j : Fin 4,
      (coefficient j).compLp (partialDerivative j (EuclideanSchwartzCore.lift a)) =ᵐ[volume]
        (fun x => coefficient j (fderiv ℝ (fun y => a y) x (direction j))) := by
    intro j
    change (coefficient j).compLp (EuclideanDerivatives.derivative (direction j)
      (EuclideanSchwartzCore.lift a)) =ᵐ[volume] _
    rw [EuclideanSchwartzCore.derivative_lift]
    filter_upwards [(coefficient j).coeFn_compLp ((∂_{direction j} a).toLp 2 volume),
      (∂_{direction j} a).coeFn_toLp 2 volume] with x hc hd
    rw [hc, hd, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [flatOperator_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j => (coefficient j).compLp (partialDerivative j (EuclideanSchwartzCore.lift a))),
    (ae_all_iff.mpr hj)] with x hs hjs
  rw [hs]
  change (∑ j : Fin 4, ((coefficient j).compLp (partialDerivative j (EuclideanSchwartzCore.lift a))) x) = _
  exact Finset.sum_congr rfl (fun j _ => hjs j)

/-- Constant-coefficient decomposition of the literal principal symbol. -/
theorem symbol_decompose (ξ : Base) (a : ComplexForm) :
    symbolVector ξ a = ∑ j : Fin 4, (ξ j : ℂ) • coefficient j a := by
  ext i c
  fin_cases i <;>
    simp [symbolVector, CoulombASD.symbolVector, CoulombASD.symbolMatrix, colorProjection_apply, coefficient, symbolCLM_apply, direction,
      CoulombASD.direction, EuclideanSpace.basisFun_apply, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The actual derivative Fourier multipliers assemble into the four-dimensional symbol. -/
theorem normalized_symbol_decompose (ξ : Base) (a : ComplexForm) :
    (∑ j : Fin 4, coefficient j (EuclideanDerivatives.derivativeSymbol (direction j) ξ • a)) =
      EuclideanDerivatives.valueSymbol ξ • symbolVector ξ a := by
  rw [symbol_decompose, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_smul]
  have hcoord : inner ℝ ξ (direction j) = ξ j := by
    rw [real_inner_comm]
    simp [direction, CoulombASD.direction, EuclideanSpace.inner_single_left]
  simp only [EuclideanDerivatives.derivativeSymbol, EuclideanDerivatives.valueSymbol, hcoord,
    Complex.ofReal_mul]
  rw [mul_comm]

/-- Fourier transform of the actual differential block, prior to choosing any representatives. -/
theorem fourier_flatOperator (u : OneFormH1) :
    𝓕 (flatOperator u) = ∑ j : Fin 4, (coefficient j).compLp
      ((2 * (Real.pi : ℂ) * Complex.I) •
        BoundedMultiplier.clm volume (EuclideanDerivatives.derivativeCoefficient (direction j)) (𝓕 u.toLp)) := by
  rw [flatOperator_apply, fourier_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [FourierCoefficientMap.fourier_compLp]
  exact congrArg (coefficient j).compLp (FourierCoefficientMap.fourier_derivative (direction j) u)

/-- The source remains a genuine complete four-dimensional Sobolev space. -/
theorem oneFormH1_complete : CompleteSpace OneFormH1 := inferInstance

theorem schwartzCore_denseRange : DenseRange (EuclideanSchwartzCore.lift (E := Base) (F := ComplexForm)) :=
  EuclideanSchwartzCore.lift_denseRange

end SU2OneForm
end KnotHolonomy.Dots.Development.SingularAnalysis

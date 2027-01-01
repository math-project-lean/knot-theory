import KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryGaugeDomain
import KnotHolonomy.ContractRevision20261031.ActualClosedScalarDiagonalWeak

/-!
Literal Gram data for two values in the SAME physical scalar Hilbert fiber.
The already admitted original diagonal gauge mode has its proved AE
representative, unit scalar norm, and the literal diagonal inner product.
Its Gram determinant with an arbitrary actual scalar value is exactly the
squared norm of that value's original complex root coordinate. This is the
comparison needed for two original continuous cover lifts in the same axis
fixed line; no independently identified reduction frame is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace KnotHolonomy.ContractRevision20261031.ActualAbelianScalarGram
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2Coordinates SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualAbelianBoundaryGaugeMode ActualAbelianBoundaryGaugeDomain
open ActualClosedScalarDiagonalWeak

/-- The original Lp class has this representative almost everywhere,
including its zero spatial components. No representative is replaced. -/
theorem diagonalGaugeHilbert_ae (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z0 : Circle) (r : ℝ) :
    (diagonalGaugeHilbert K hnu z0 r : Complement K → RealForm) =ᵐ[patchedConeMeasure K nu]
      (fun _ => zeroFormInclusion (WithLp.toLp 2 (r, (0 : ℂ)))) := by
  have h := toH_ae K nu z0 (smoothNativeField K (diagonalGaugeMode K r))
    (diagonalGaugeMode_memL2 K hnu z0 r)
  have hcoord : fieldCoordinates K nu z0 (smoothNativeField K (diagonalGaugeMode K r)) =
      (fun _ => zeroFormInclusion (WithLp.toLp 2 (r, (0 : ℂ)))) := by
    change fieldCoordinates K nu z0 (nativeZeroForm K
      (fun _ => toActual.symm (diagonalInjection r))) = _
    rw [nativeZeroForm_coordinates]
    have he : toActual.symm (diagonalInjection r) = WithLp.toLp 2 (r, (0 : ℂ)) :=
      diagonalCoefficient_apply r
    simp only [he]
  exact h.trans (Filter.Eventually.of_forall (fun p => congrFun hcoord p))

theorem scalar_inner_diagonal_unit (X : HilbertSU2) :
    inner ℝ X (WithLp.toLp 2 ((1 : ℝ), (0 : ℂ))) = X.fst := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ X.fst (1 : ℝ) + inner ℝ X.snd (0 : ℂ) = X.fst
  rw [Real.inner_apply, inner_zero_right, mul_one, add_zero]

theorem scalar_diagonal_unit_norm :
    ‖(WithLp.toLp 2 ((1 : ℝ), (0 : ℂ)) : HilbertSU2)‖ = 1 := by
  change ‖SU2HilbertTrace.diagonal 1‖ = 1
  rw [norm_diagonal, norm_one]

/-- Both real scalar readouts used in the actual weak equations are the
literal real and imaginary parts of the same physical root coordinate. -/
theorem scalar_root_readouts (X : HilbertSU2) :
    inner ℝ X (WithLp.toLp 2 ((0 : ℝ), (1 : ℂ))) = X.snd.re ∧
      inner ℝ X (WithLp.toLp 2 ((0 : ℝ), Complex.I)) = X.snd.im := by
  constructor
  · rw [WithLp.prod_inner_apply]
    change inner ℝ X.fst (0 : ℝ) + inner ℝ X.snd (1 : ℂ) = X.snd.re
    rw [inner_zero_right, zero_add, Complex.inner]
    simp only [one_mul, Complex.conj_re]
  · rw [WithLp.prod_inner_apply]
    change inner ℝ X.fst (0 : ℝ) + inner ℝ X.snd Complex.I = X.snd.im
    rw [inner_zero_right, zero_add, Complex.inner]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im, zero_mul, one_mul, zero_sub, neg_neg]

theorem scalar_root_norm_sq (X : HilbertSU2) :
    (inner ℝ X (WithLp.toLp 2 ((0 : ℝ), (1 : ℂ)))) ^ 2 +
        (inner ℝ X (WithLp.toLp 2 ((0 : ℝ), Complex.I))) ^ 2 = ‖X.snd‖ ^ 2 := by
  rw [(scalar_root_readouts X).1, (scalar_root_readouts X).2,
    Complex.sq_norm, Complex.normSq_apply]
  ring

theorem scalar_norm_sq (X : HilbertSU2) :
    ‖X‖ ^ 2 = X.fst ^ 2 + ‖X.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

/-- The exact physical Gram determinant is precisely the original root
norm squared. This is an equality of real numbers in the actual fiber. -/
theorem scalar_gram_root (X : HilbertSU2) :
    ‖X‖ ^ 2 * ‖(WithLp.toLp 2 ((1 : ℝ), (0 : ℂ)) : HilbertSU2)‖ ^ 2 -
      (inner ℝ X (WithLp.toLp 2 ((1 : ℝ), (0 : ℂ)))) ^ 2 = ‖X.snd‖ ^ 2 := by
  rw [scalar_diagonal_unit_norm, scalar_inner_diagonal_unit, scalar_norm_sq]
  ring

/-- The same actual original gamma supplies its norm, scalar pairing,
and Gram determinant for every actual Hilbert element eta. -/
theorem actual_scalar_gauge_gram_ae (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z0 : Circle) (eta : FixedCone.H K nu) :
    ∀ᵐ p ∂patchedConeMeasure K nu,
      ‖diagonalGaugeHilbert K hnu z0 1 p 0‖ = 1 ∧
      inner ℝ (eta p 0) (diagonalGaugeHilbert K hnu z0 1 p 0) = (eta p 0).fst ∧
      ‖eta p 0‖ ^ 2 * ‖diagonalGaugeHilbert K hnu z0 1 p 0‖ ^ 2 -
        (inner ℝ (eta p 0) (diagonalGaugeHilbert K hnu z0 1 p 0)) ^ 2 =
          ‖(eta p 0).snd‖ ^ 2 := by
  filter_upwards [diagonalGaugeHilbert_ae K hnu z0 1] with p hp
  have hzero : diagonalGaugeHilbert K hnu z0 1 p 0 = WithLp.toLp 2 ((1 : ℝ), (0 : ℂ)) :=
    congrArg (fun a : RealForm => a 0) hp
  rw [hzero]
  exact ⟨scalar_diagonal_unit_norm, scalar_inner_diagonal_unit (eta p 0), scalar_gram_root (eta p 0)⟩

#print axioms diagonalGaugeHilbert_ae
#print axioms scalar_root_readouts
#print axioms scalar_root_norm_sq
#print axioms scalar_norm_sq
#print axioms scalar_gram_root
#print axioms actual_scalar_gauge_gram_ae

end KnotHolonomy.ContractRevision20261031.ActualAbelianScalarGram
end

import SC22SimplexCoefficientIntegration

/-! The positive cube is the signed sum of the original IF03 affine
chambers. The derivative and both orientation signs are computed here;
the resulting integral has coefficient one. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

def chamberLinear (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    IF01.Coordinates k →ₗ[ℝ] IF01.Coordinates k :=
  (IF03.permutationLinear k σ).comp (IF03.cumulativeLinear k)

def chamberDerivative (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    IF01.Coordinates k →L[ℝ] IF01.Coordinates k :=
  (chamberLinear k σ).toContinuousLinearMap

theorem chamberLinear_map (k : ℕ) (σ : Equiv.Perm (Fin k))
    (y : IF01.Coordinates k) :
    chamberLinear k σ y = IF03.chamberSimplexMap k σ y := rfl

theorem chamberDerivative_actual (k : ℕ) (σ : Equiv.Perm (Fin k))
    (y : IF01.Coordinates k) :
    HasFDerivAt (IF03.chamberSimplexMap k σ) (chamberDerivative k σ) y :=
  (chamberDerivative k σ).hasFDerivAt

theorem chamberLinear_det (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    LinearMap.det (chamberLinear k σ) = (σ.sign : ℤ) := by
  rw [chamberLinear, LinearMap.det_comp, IF03.permutationLinear_det,
    IF03.cumulativeLinear_det, mul_one]

theorem chamber_top_form_pullback (k : ℕ) (σ : Equiv.Perm (Fin k))
    (a : (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ) :
    a (fun i => chamberDerivative k σ ((Pi.basisFun ℝ (Fin k)) i)) =
      (σ.sign : ℤ) • a (Pi.basisFun ℝ (Fin k)) := by
  change a.toAlternatingMap
    (fun i => chamberDerivative k σ ((Pi.basisFun ℝ (Fin k)) i)) = _
  rw [IF02.complex_top_form_evaluation k (Pi.basisFun ℝ (Fin k)) a.toAlternatingMap]
  change (Pi.basisFun ℝ (Fin k)).det
    ((chamberLinear k σ) ∘ (Pi.basisFun ℝ (Fin k))) • _ = _
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one, chamberLinear_det]
  simp only [Complex.real_smul, zsmul_eq_mul, Complex.ofReal_intCast]
  rfl

def chamberPullback (k : ℕ) (σ : Equiv.Perm (Fin k))
    (a : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ) :
    IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ :=
  fun y => (a (IF03.chamberSimplexMap k σ y)).compContinuousLinearMap
    (chamberDerivative k σ)

/-- The orientation of the signed chain cancels precisely the determinant
of its affine simplex, with no normalizing multiplier. -/
theorem signed_chamber_coefficient (k : ℕ) (σ : Equiv.Perm (Fin k))
    (a : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ)
    (y : IF01.Coordinates k) :
    (σ.sign : ℤ) • chamberPullback k σ a y (Pi.basisFun ℝ (Fin k)) =
      a (IF03.chamberSimplexMap k σ y) (Pi.basisFun ℝ (Fin k)) := by
  change (σ.sign : ℤ) •
    a (IF03.chamberSimplexMap k σ y)
      (fun i => chamberDerivative k σ ((Pi.basisFun ℝ (Fin k)) i)) = _
  rw [chamber_top_form_pullback, IF03.permutation_sign_smul_twice]

theorem signed_chamber_integral (k : ℕ) (σ : Equiv.Perm (Fin k))
    (a : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ) :
    (σ.sign : ℤ) • SC22R1.coefficientIntegral k (chamberPullback k σ a) =
      ∫ y in IF01.coordinateSimplex k,
        a (IF03.chamberSimplexMap k σ y) (Pi.basisFun ℝ (Fin k)) := by
  unfold SC22R1.coefficientIntegral
  simp only [zsmul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  simpa only [zsmul_eq_mul] using signed_chamber_coefficient k σ a y

/-- Actual positive cube evaluation by all original signed affine
simplices, using IF03's measure-theoretic triangulation identity. -/
theorem positive_cube_integral (k : ℕ)
    (a : IF01.Coordinates k → (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : Continuous a) :
    ∑ j : Fin (Fintype.card (Equiv.Perm (Fin k))),
      (((Fintype.equivFin (Equiv.Perm (Fin k))).symm j).sign : ℤ) •
        SC22R1.coefficientIntegral k
          (chamberPullback k ((Fintype.equivFin (Equiv.Perm (Fin k))).symm j) a) =
      ∫ y in Icc 0 1, a y (Pi.basisFun ℝ (Fin k)) := by
  simp_rw [signed_chamber_integral]
  exact (IF03.cube_affine_simplex_integral k
    (fun y => a y (Pi.basisFun ℝ (Fin k))) (ha.eval_const _)).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

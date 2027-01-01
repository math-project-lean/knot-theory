import SC25AffineSimplex

/-! The cube used in PD04 is kept literally: its barycentric vertices
start at −1 and flip coordinates in permutation order. Its suffix sums
are related to IF03's prefix sums by the two explicit reversals. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
open Set MeasureTheory
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013

def reverse4 : Equiv.Perm (Fin 4) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

theorem reverse4_sign : (reverse4.sign : ℤ) = 1 := by decide

def originalChamberLinear (π : Equiv.Perm (Fin 4)) :
    IF01.Coordinates 4 →ₗ[ℝ] IF01.Coordinates 4 :=
  (IF03.permutationLinear 4 π).comp
    ((IF03.permutationLinear 4 reverse4).comp
      ((IF03.cumulativeLinear 4).comp (IF03.permutationLinear 4 reverse4)))

def originalChamberDerivative (π : Equiv.Perm (Fin 4)) :
    IF01.Coordinates 4 →L[ℝ] IF01.Coordinates 4 :=
  (originalChamberLinear π).toContinuousLinearMap

theorem originalChamber_reparam (π : Equiv.Perm (Fin 4)) (y : IF01.Coordinates 4) :
    originalChamberLinear π y =
      IF03.chamberSimplexMap 4 (π * reverse4) (fun i => y (reverse4 i)) := rfl

theorem originalChamber_det (π : Equiv.Perm (Fin 4)) :
    LinearMap.det (originalChamberLinear π) = (π.sign : ℤ) := by
  simp only [originalChamberLinear, LinearMap.det_comp, IF03.permutationLinear_det,
    IF03.cumulativeLinear_det, reverse4_sign, Int.cast_one, one_mul, mul_one]

theorem originalChamber_top_pullback (π : Equiv.Perm (Fin 4))
    (a : (IF01.Coordinates 4) [⋀^Fin 4]→L[ℝ] ℂ) :
    a (fun i => originalChamberDerivative π ((Pi.basisFun ℝ (Fin 4)) i)) =
      (π.sign : ℤ) • a (Pi.basisFun ℝ (Fin 4)) := by
  change a.toAlternatingMap
    (fun i => originalChamberDerivative π ((Pi.basisFun ℝ (Fin 4)) i)) = _
  rw [IF02.complex_top_form_evaluation 4 (Pi.basisFun ℝ (Fin 4)) a.toAlternatingMap]
  change (Pi.basisFun ℝ (Fin 4)).det
    ((originalChamberLinear π) ∘ (Pi.basisFun ℝ (Fin 4))) • _ = _
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one, originalChamber_det]
  simp only [Complex.real_smul, zsmul_eq_mul, Complex.ofReal_intCast]
  rfl

def originalChamberPullback (π : Equiv.Perm (Fin 4))
    (a : IF01.Coordinates 4 → (IF01.Coordinates 4) [⋀^Fin 4]→L[ℝ] ℂ) :
    IF01.Coordinates 4 → (IF01.Coordinates 4) [⋀^Fin 4]→L[ℝ] ℂ :=
  fun y => (a (originalChamberLinear π y)).compContinuousLinearMap
    (originalChamberDerivative π)

theorem originalChamber_signed_coefficient (π : Equiv.Perm (Fin 4))
    (a : IF01.Coordinates 4 → (IF01.Coordinates 4) [⋀^Fin 4]→L[ℝ] ℂ)
    (y : IF01.Coordinates 4) :
    (π.sign : ℤ) • originalChamberPullback π a y (Pi.basisFun ℝ (Fin 4)) =
      a (originalChamberLinear π y) (Pi.basisFun ℝ (Fin 4)) := by
  change (π.sign : ℤ) • a (originalChamberLinear π y)
    (fun i => originalChamberDerivative π ((Pi.basisFun ℝ (Fin 4)) i)) = _
  rw [originalChamber_top_pullback, IF03.permutation_sign_smul_twice]

theorem originalChamber_signed_integral (π : Equiv.Perm (Fin 4))
    (a : IF01.Coordinates 4 → (IF01.Coordinates 4) [⋀^Fin 4]→L[ℝ] ℂ) :
    (π.sign : ℤ) • SC22R1.coefficientIntegral 4 (originalChamberPullback π a) =
      ∫ y in IF01.coordinateSimplex 4,
        a (IF03.chamberSimplexMap 4 (π * reverse4) y) (Pi.basisFun ℝ (Fin 4)) := by
  unfold SC22R1.coefficientIntegral
  simp only [zsmul_eq_mul]
  rw [← integral_const_mul]
  calc
    _ = ∫ y in IF01.coordinateSimplex 4,
        a (originalChamberLinear π y) (Pi.basisFun ℝ (Fin 4)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      simpa only [zsmul_eq_mul] using originalChamber_signed_coefficient π a y
    _ = _ := by
      simp_rw [originalChamber_reparam]
      exact IF03.simplex_permute_integral 4 reverse4
        (fun y => a (IF03.chamberSimplexMap 4 (π * reverse4) y) (Pi.basisFun ℝ (Fin 4)))

theorem original_cube_integral
    (a : IF01.Coordinates 4 → (IF01.Coordinates 4) [⋀^Fin 4]→L[ℝ] ℂ)
    (ha : Continuous a) :
    ∑ π : Equiv.Perm (Fin 4), (π.sign : ℤ) •
      SC22R1.coefficientIntegral 4 (originalChamberPullback π a) =
      ∫ y in Icc 0 1, a y (Pi.basisFun ℝ (Fin 4)) := by
  simp_rw [originalChamber_signed_integral]
  calc
    _ = ∑ π : Equiv.Perm (Fin 4),
        ∫ y in IF01.coordinateSimplex 4,
          a (IF03.chamberSimplexMap 4 π y) (Pi.basisFun ℝ (Fin 4)) :=
      Equiv.sum_comp (Equiv.mulRight reverse4) _
    _ = _ := by
      rw [IF03.cube_affine_simplex_integral 4
        (fun y => a y (Pi.basisFun ℝ (Fin 4))) (ha.eval_const _)]
      exact (Equiv.sum_comp (Fintype.equivFin (Equiv.Perm (Fin 4))).symm _).symm

def coordinatesToE4Linear : IF01.Coordinates 4 →ₗ[ℝ] E4 where
  toFun := WithLp.toLp 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinatesToE4 : IF01.Coordinates 4 →L[ℝ] E4 :=
  coordinatesToE4Linear.toContinuousLinearMap

def originalCubeOrigin : E4 := WithLp.toLp 2 (fun _ => -1)

def originalCubeDerivative (π : Equiv.Perm (Fin 4)) : IF01.Coordinates 4 →L[ℝ] E4 :=
  (2 : ℝ) • coordinatesToE4.comp (originalChamberDerivative π)

/-- Exact readback on the original PD04 cube simplex, including vertex
order, translation, dilation and permutation orientation. -/
theorem originalCubeValue_affine (π : Equiv.Perm (Fin 4))
    (y : IF01.Coordinates 4) (hy : y ∈ IF01.coordinateSimplex 4) :
    ExceptionalPairing.cubeSimplexValue 4 π (SC22R1.affineSimplexPoint 4 y hy) =
      originalCubeOrigin + originalCubeDerivative π y := by
  have h0 : Finset.Iic (0 : Fin 4) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 4) = {0,1} := by decide
  have h2 : Finset.Iic (2 : Fin 4) = {0,1,2} := by decide
  have h3 : Finset.Iic (3 : Fin 4) = {0,1,2,3} := by decide
  ext i
  generalize h : π.symm i = j
  fin_cases j <;>
    simp [ExceptionalPairing.cubeSimplexValue, ExceptionalPairing.cubeVertex,
      SC22R1.affineSimplexPoint, IF03.toBarycentric, originalCubeOrigin,
      originalCubeDerivative, coordinatesToE4, coordinatesToE4Linear,
      originalChamberDerivative, originalChamberLinear, IF03.permutationLinear,
      IF03.cumulativeLinear, reverse4, h, Fin.sum_univ_succ, h0, h1, h2, h3] <;> ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

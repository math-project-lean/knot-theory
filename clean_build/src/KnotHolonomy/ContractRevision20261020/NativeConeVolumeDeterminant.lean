import KnotHolonomy.ContractRevision20261020.PositiveWeightConeRadialAlgebra
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The determinant of the ORIGINAL four-dimensional cone tensor in its
normal Cartesian coordinates. The actual normal connection is retained;
its shear has determinant one. This is a volume fact for arbitrary fields,
not an integrability assumption about reference curvature. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeConeVolumeDeterminant
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open PositiveWeightSupply

def surfaceBlock (b : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![b 0 0,b 0 1,0,0], ![b 1 0,b 1 1,0,0], ![0,0,1,0], ![0,0,0,1]]

def coneCoframe (nu r x y a₀ a₁ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1,0,0,0], ![0,1,0,0], ![0,0,x/r,y/r],
    ![(r/nu)*a₀,(r/nu)*a₁,-(r/nu)*(y/(x^2+y^2)),(r/nu)*(x/(x^2+y^2))]]

theorem surfaceBlock_det (b : Matrix (Fin 2) (Fin 2) ℝ) :
    (surfaceBlock b).det = b.det := by
  rw [Matrix.det_succ_row_zero]
  simp [surfaceBlock, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.det_fin_two]
  norm_num [Fin.succAbove]
  <;> ring

theorem coneCoframe_det (nu r x y a₀ a₁ : ℝ)
    (hnu : nu ≠ 0) (hr : r ≠ 0) (hxy : x^2+y^2 ≠ 0) :
    (coneCoframe nu r x y a₀ a₁).det = nu⁻¹ := by
  rw [Matrix.det_succ_row_zero]
  simp only [coneCoframe, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num
  field_simp [hnu,hr,hxy]
  <;> ring

theorem coneCongruence_det (b : Matrix (Fin 2) (Fin 2) ℝ)
    (nu r x y a₀ a₁ : ℝ) (hnu : nu ≠ 0) (hr : r ≠ 0)
    (hxy : x^2+y^2 ≠ 0) :
    ((coneCoframe nu r x y a₀ a₁).transpose * surfaceBlock b *
      coneCoframe nu r x y a₀ a₁).det = b.det * nu⁻¹ ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, surfaceBlock_det,
    coneCoframe_det nu r x y a₀ a₁ hnu hr hxy]
  ring

def actualSurfaceGram (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  b.tensor (ASDGeometry.baseCoordinates z)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
      (EuclideanSpace.basisFun (Fin 2) ℝ j))

def actualConeGram (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ASDGeometry.coneTensor nu b a z
    (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)

/-- Exact factorization of the actual metric: the two-dimensional
surface Gram matrix and the genuine angular-connection shear occur in
one common coframe. No different metric or cover radius is substituted. -/
theorem actualConeGram_factor (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    actualConeGram nu b a z =
      (coneCoframe (nu : ℝ) (ASDGeometry.normalRadius z) (z 2) (z 3)
        (a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 1))).transpose *
      surfaceBlock (actualSurfaceGram b z) *
      coneCoframe (nu : ℝ) (ASDGeometry.normalRadius z) (z 2) (z 3)
        (a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (a (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
  have hzero (p : Model 2) :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm 0 =
        (0 : TangentSpace (𝓡 2) p) := rfl
  have hright (p : Model 2) (v : TangentSpace (𝓡 2) p) : b.tensor p v 0 = 0 :=
    map_zero (b.tensor p v)
  have hleft (p : Model 2) (v : TangentSpace (𝓡 2) p) : b.tensor p 0 v = 0 := by
    have h : b.tensor p 0 = 0 := map_zero (b.tensor p)
    exact congrArg (fun L : TangentSpace (𝓡 2) p →L[ℝ] ℝ => L v) h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualConeGram, actualSurfaceGram, ASDGeometry.coneTensor,
      ASDGeometry.baseCoordinates, ASDGeometry.radialCoefficient, ASDGeometry.angularCoefficient,
      coneCoframe, surfaceBlock, Matrix.mul_apply, Fin.sum_univ_succ, div_eq_mul_inv,
      mul_pow, inv_pow, hzero, hright, hleft, map_zero, zero_apply] <;> ring

theorem actualConeGram_det (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    (actualConeGram nu b a z).det = (actualSurfaceGram b z).det * (nu : ℝ)⁻¹ ^ 2 := by
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnu)
  have hr : ASDGeometry.normalRadius z ≠ 0 := by
    intro hr
    exact hz ((actualNormalRadius_eq_zero_iff z).mp hr)
  have hxy : (z 2)^2 + (z 3)^2 ≠ 0 := by
    rw [← actualNormalRadius_sq z]
    exact pow_ne_zero _ hr
  rw [actualConeGram_factor]
  exact coneCongruence_det _ _ _ _ _ _ _ hn hr hxy

/-- The actual Cartesian volume density extends continuously across the
normal axis whenever the actual surface metric coefficients do. The
normal connection drops out of this exact determinant identity. -/
theorem actualConeGram_sqrt_det (nu : ℕ) (hnu : 0 < nu)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    Real.sqrt (actualConeGram nu b a z).det =
      Real.sqrt (actualSurfaceGram b z).det / (nu : ℝ) := by
  have hn : (0 : ℝ) < nu := by exact_mod_cast hnu
  rw [actualConeGram_det nu hnu b a z hz,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hn.le)]
  rfl

#print axioms actualConeGram_det
#print axioms actualConeGram_sqrt_det

end KnotHolonomy.ContractRevision20261020.NativeConeVolumeDeterminant

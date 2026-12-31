import KnotHolonomy.Dots.Development.SingularAnalysis.SpatialCoulombBridge
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2CoulombSymbol

/-! The complex-linear extension of the unchanged actual spatial principal
matrix on the existing physical complex coefficient fiber. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix InnerProductSpace
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def complexCliffordLinear (xi : Spatial) : ComplexForm →ₗ[ℂ] ComplexForm where
  toFun u := WithLp.toLp 2 (fun i => ∑ j : Fin 4, (principalMatrix xi i j : ℂ) • u j)
  map_add' u v := by ext i c; simp [smul_add, Finset.sum_add_distrib]
  map_smul' z u := by ext i c; simp [smul_smul, Finset.smul_sum, mul_comm, mul_assoc]

def complexClifford (xi : Spatial) : ComplexForm →L[ℂ] ComplexForm :=
  (complexCliffordLinear xi).toContinuousLinearMap

@[simp] theorem complexClifford_apply (xi : Spatial) (u : ComplexForm) (i : Fin 4) :
    complexClifford xi u i = ∑ j : Fin 4, (principalMatrix xi i j : ℂ) • u j := rfl

theorem complexClifford_realEmbedding (xi : Spatial) (u : RealForm) :
    complexClifford xi (realEmbedding u) = realEmbedding (clifford xi u) := by
  apply PiLp.ext
  intro i
  change (∑ j : Fin 4, (principalMatrix xi i j : ℂ) •
    SU2ComplexCoefficient.realEmbedding (u j)) =
      SU2ComplexCoefficient.realEmbedding (cliffordVector xi u i)
  rw [← principalMatrix_action, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem complexClifford_eq_coulomb_rowflip (xi : Spatial) (u : ComplexForm) :
    complexClifford xi u = WithLp.toLp 2
      ![-(SU2OneForm.symbolVector (spatialFrequency xi) u) 0,
        (SU2OneForm.symbolVector (spatialFrequency xi) u) 1,
        (SU2OneForm.symbolVector (spatialFrequency xi) u) 2,
        (SU2OneForm.symbolVector (spatialFrequency xi) u) 3] := by
  ext i c
  fin_cases i <;>
    simp [complexClifford_apply, principalMatrix, SU2OneForm.symbolVector,
      CoulombASD.symbolVector, CoulombASD.symbolMatrix, spatialFrequency,
      dotProduct, Fin.sum_univ_four]
  all_goals ring

theorem norm_complexClifford_sq (xi : Spatial) (u : ComplexForm) :
    ‖complexClifford xi u‖^2 = ‖xi‖^2 * ‖u‖^2 := by
  have he : ‖complexClifford xi u‖^2 = ‖SU2OneForm.symbolVector (spatialFrequency xi) u‖^2 := by
    rw [complexClifford_eq_coulomb_rowflip]
    conv_lhs => rw [PiLp.norm_sq_eq_of_L2]
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_four]
    change ‖-(SU2OneForm.symbolVector (spatialFrequency xi) u) 0‖^2 +
      ‖(SU2OneForm.symbolVector (spatialFrequency xi) u) 1‖^2 +
      ‖(SU2OneForm.symbolVector (spatialFrequency xi) u) 2‖^2 +
      ‖(SU2OneForm.symbolVector (spatialFrequency xi) u) 3‖^2 = _
    rw [norm_neg]

  rw [he, SU2OneForm.norm_symbolVector_sq, spatialFrequency_norm_sq]

theorem complexClifford_square (xi : Spatial) (u : ComplexForm) :
    complexClifford xi (complexClifford xi u) = (-(‖xi‖^2 : ℝ) : ℂ) • u := by
  have hx : ‖xi‖^2 = xi 0^2 + xi 1^2 + xi 2^2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  ext i c
  fin_cases i <;>
    simp [complexClifford_apply, principalMatrix, Fin.sum_univ_four, hx] <;> ring

theorem complexClifford_anticomm (xi eta : Spatial) (u : ComplexForm) :
    complexClifford xi (complexClifford eta u) + complexClifford eta (complexClifford xi u) =
      (-(2 * inner ℝ xi eta) : ℂ) • u := by
  ext i c
  fin_cases i <;>
    simp [complexClifford_apply, principalMatrix, Fin.sum_univ_four,
      PiLp.inner_apply, Fin.sum_univ_three] <;> ring

theorem norm_complexClifford (xi : Spatial) (u : ComplexForm) :
    ‖complexClifford xi u‖ = ‖xi‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  exact norm_complexClifford_sq xi u

theorem norm_complexClifford_le (xi : Spatial) : ‖complexClifford xi‖ ≤ ‖xi‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun u => (norm_complexClifford xi u).le)

theorem complexClifford_decompose (xi : Spatial) (u : ComplexForm) :
    complexClifford xi u = ∑ j : Fin 3, (xi j : ℂ) •
      complexClifford (EuclideanSpace.basisFun (Fin 3) ℝ j) u := by
  ext i c
  fin_cases i <;>
    simp [complexClifford_apply, principalMatrix, Fin.sum_univ_four,
      Fin.sum_univ_three, EuclideanSpace.basisFun_apply] <;> ring

end KnotHolonomy.Dots.Development.EuclideanDirac

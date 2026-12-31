import KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneFormCoefficients

/-! The real physical principal block of the spatial extended Hessian.
The first row is positive divergence and the remaining rows are -gradient plus
positive curl. The unchanged RealForm uses the physical Hilbert-su2 norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian
open SU2OneForm SU2HilbertTrace

/-- Genuine Euclidean spatial covector coefficients. -/
abbrev Spatial := EuclideanSpace ℝ (Fin 3)

/-- The signed physical Clifford action for (div a,-d phi+star d a). -/
def cliffordVector (xi : Spatial) (u : RealForm) : RealForm := WithLp.toLp 2
  ![xi 0 • u 1 + xi 1 • u 2 + xi 2 • u 3,
    -(xi 0) • u 0 - xi 2 • u 2 + xi 1 • u 3,
    -(xi 1) • u 0 + xi 2 • u 1 - xi 0 • u 3,
    -(xi 2) • u 0 - xi 1 • u 1 + xi 0 • u 2]

theorem cliffordVector_add (xi : Spatial) (u v : RealForm) :
    cliffordVector xi (u+v) = cliffordVector xi u + cliffordVector xi v := by
  ext i
  fin_cases i <;> simp [cliffordVector, smul_add] <;> abel

theorem cliffordVector_smul (xi : Spatial) (c : ℝ) (u : RealForm) :
    cliffordVector xi (c • u) = c • cliffordVector xi u := by
  ext i
  fin_cases i <;> simp [cliffordVector, smul_add, smul_sub, smul_smul] <;> module

/-- Literal real linear action on the existing physical four-component fiber. -/
def cliffordLinear (xi : Spatial) : RealForm →ₗ[ℝ] RealForm where
  toFun := cliffordVector xi
  map_add' := cliffordVector_add xi
  map_smul' := cliffordVector_smul xi

/-- The signed spatial block is genuinely skew for the physical real Hilbert pairing. -/
theorem clifford_skew (xi : Spatial) (u v : RealForm) :
    ⟪cliffordVector xi u,v⟫_ℝ = -⟪u,cliffordVector xi v⟫_ℝ := by
  simp [cliffordVector, PiLp.inner_apply, Fin.sum_univ_four]
  ring

/-- Exact Clifford square with the genuine Euclidean spatial covector norm. -/
theorem clifford_square (xi : Spatial) (u : RealForm) :
    cliffordVector xi (cliffordVector xi u) = -(‖xi‖^2) • u := by
  have hx : ‖xi‖^2 = xi 0^2 + xi 1^2 + xi 2^2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  ext i
  fin_cases i <;>
    simp [cliffordVector, hx, smul_add, smul_sub, smul_smul] <;> module

/-- Exact physical norm identity, with no inherited operator/max norm substitution. -/
theorem norm_cliffordVector_sq (xi : Spatial) (u : RealForm) :
    ‖cliffordVector xi u‖^2 = ‖xi‖^2 * ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, clifford_skew, clifford_square,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem norm_cliffordVector (xi : Spatial) (u : RealForm) :
    ‖cliffordVector xi u‖ = ‖xi‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  exact norm_cliffordVector_sq xi u

/-- Actual bounded spatial Clifford map on the existing physical coefficient space. -/
def clifford (xi : Spatial) : RealForm →L[ℝ] RealForm :=
  (cliffordLinear xi).mkContinuous ‖xi‖ (fun u => (norm_cliffordVector xi u).le)

@[simp] theorem clifford_apply (xi : Spatial) (u : RealForm) : clifford xi u=cliffordVector xi u := rfl

theorem norm_clifford_le (xi : Spatial) : ‖clifford xi‖ ≤ ‖xi‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun u => (norm_cliffordVector xi u).le)

end KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian

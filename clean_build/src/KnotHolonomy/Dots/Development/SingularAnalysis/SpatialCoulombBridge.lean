import KnotHolonomy.Dots.Development.SingularAnalysis.SpatialClifford

/-! The literal spatial symbol and its exact relation to the preserved 4D
Coulomb-ASD normalization. The positive-divergence first-row sign is explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix
namespace KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian
open SU2OneForm

/-- Embed a genuine spatial covector at zero time frequency. -/
def spatialFrequency (xi : Spatial) : CoulombASD.Base := WithLp.toLp 2 ![0,xi 0,xi 1,xi 2]

theorem spatialFrequency_norm_sq (xi : Spatial) : ‖spatialFrequency xi‖^2=‖xi‖^2 := by
  simp [spatialFrequency, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_three]

/-- Literal real principal matrix of the actual signed spatial block. -/
def principalMatrix (xi : Spatial) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,xi 0,xi 1,xi 2;
    -xi 0,0,-xi 2,xi 1;
    -xi 1,xi 2,0,-xi 0;
    -xi 2,-xi 1,xi 0,0]

/-- Its literal action is the physical Hilbert coefficient map already constructed. -/
theorem principalMatrix_action (xi : Spatial) (u : RealForm) (i : Fin 4) :
    ∑ j : Fin 4, principalMatrix xi i j • u j = cliffordVector xi u i := by
  fin_cases i <;> simp [principalMatrix, cliffordVector, Fin.sum_univ_four] <;> abel

/-- Positive divergence changes exactly the first target row of the preserved 4D symbol. -/
theorem principalMatrix_coulomb_row_flip (xi : Spatial) :
    (principalMatrix xi).map (fun r : ℝ => (r : ℂ)) =
      Matrix.diagonal ![(-1 : ℂ),1,1,1] * CoulombASD.symbolMatrix (spatialFrequency xi) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [principalMatrix, CoulombASD.symbolMatrix, spatialFrequency, Matrix.mul_apply,
      Fin.sum_univ_four]

end KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian

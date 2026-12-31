import KnotHolonomy.Family.KnotNormalTwoFrame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# The concrete orientation of the constructed normal frame

The actual cofactor construction fixes the real coordinate determinant of
(position, unit tangent, first normal, second normal) to +1. This establishes
an explicit sign, not a topological preferred-longitude or linking claim.
-/

noncomputable section
open scoped InnerProductSpace
namespace KnotHolonomy.Family.KnotNormalOrientation
open KnotHolonomy.Unknotting.KnotType KnotNormalFrame KnotNormalTwoFrame

/-- The four actual ambient vectors as the rows of a real coordinate matrix. -/
def rowFrame (u v w d : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ![u j, v j, w j, d j] i

/-- Laplace expansion fixes the sign of the actual four-dimensional cofactor. -/
theorem det_rowFrame (u v w d : E4) :
    (rowFrame u v w d).det = ⟪cofactorCross u v w, d⟫_ℝ := by
  have h00 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = (1 : Fin 4) := by decide
  have h01 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = (2 : Fin 4) := by decide
  have h02 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by decide
  have h12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by decide
  have h22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by decide
  have h30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := by decide
  have h31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = (1 : Fin 4) := by decide
  have h32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = (2 : Fin 4) := by decide
  rw [Matrix.det_succ_row _ (3 : Fin 4)]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    rowFrame, cofactorCross, minor3, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    h00, h01, h02, h12, h22, h30, h31, h32]
  ring

/-- The cofactor is genuinely linear in the second ambient vector. -/
theorem cofactorCross_smul_middle (c : ℝ) (u v w : E4) :
    cofactorCross u (c • v) w = c • cofactorCross u v w := by
  ext i
  fin_cases i <;> simp [cofactorCross, minor3] <;> ring

/-- The actual orthonormal frame has positive coordinate determinant. -/
theorem unitFrame_det (K : Representative) (s : Circle) :
    (rowFrame (ambientPosition K s) (unitTangent K s)
      (unitNormal K s) (secondNormal K s)).det = 1 := by
  rw [det_rowFrame]
  change ⟪secondNormal K s, secondNormal K s⟫_ℝ = 1
  exact secondNormal_inner_self K s

/-- Using the unnormalized positive angular tangent multiplies the determinant
by its actual positive speed; the sign remains fixed. -/
theorem tangentFrame_det (K : Representative) (s : Circle) :
    (rowFrame (ambientPosition K s) (angularTangent K s)
      (unitNormal K s) (secondNormal K s)).det = ‖angularTangent K s‖ := by
  conv_lhs => rw [angularTangent_eq_norm_smul_unitTangent K s]
  rw [det_rowFrame,
    cofactorCross_smul_middle, real_inner_smul_left]
  change ‖angularTangent K s‖ * ⟪secondNormal K s, secondNormal K s⟫_ℝ = _
  rw [secondNormal_inner_self, mul_one]

theorem tangentFrame_det_pos (K : Representative) (s : Circle) :
    0 < (rowFrame (ambientPosition K s) (angularTangent K s)
      (unitNormal K s) (secondNormal K s)).det := by
  rw [tangentFrame_det]
  exact norm_pos_iff.mpr (angularTangent_ne_zero K s)

end KnotHolonomy.Family.KnotNormalOrientation
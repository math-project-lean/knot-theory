import KnotHolonomy.Dots.Development.EuclideanDirac.VariableMatrixMultiplier
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BoundedContinuousFunction
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def principalSize (a : Fin 3 → MatrixCoefficient) : ℝ := ∑ j, ‖a j‖

def principalPerturbation (a : Fin 3 → MatrixCoefficient) : SpatialH1 →L[ℂ] SpatialL2 :=
 ∑ j : Fin 3, (matrixL2Multiplier (a j)).comp
  (EuclideanDerivatives.derivative (EuclideanSpace.basisFun (Fin 3) ℝ j))

@[simp] theorem principalPerturbation_apply (a : Fin 3 → MatrixCoefficient) (u : SpatialH1) :
 principalPerturbation a u = ∑ j : Fin 3, matrixL2Multiplier (a j)
  (EuclideanDerivatives.derivative (EuclideanSpace.basisFun (Fin 3) ℝ j) u) := by
 simp only [principalPerturbation, sum_apply, ContinuousLinearMap.comp_apply]

theorem principalPerturbation_bound (a : Fin 3 → MatrixCoefficient) (u : SpatialH1) :
 ‖principalPerturbation a u‖ ≤ (2 * Real.pi) * principalSize a * ‖u‖ := by
 rw [principalPerturbation_apply]
 calc
  _ ≤ ∑ j : Fin 3, ‖matrixL2Multiplier (a j)
    (EuclideanDerivatives.derivative (EuclideanSpace.basisFun (Fin 3) ℝ j) u)‖ := norm_sum_le _ _
  _ ≤ ∑ j : Fin 3, ‖a j‖ * ((2 * Real.pi) * ‖u‖) := by
   apply Finset.sum_le_sum
   intro j _
   have hd : ‖EuclideanDerivatives.derivative (EuclideanSpace.basisFun (Fin 3) ℝ j) u‖ ≤
     (2 * Real.pi) * ‖u‖ := by
    simpa using EuclideanDerivatives.norm_derivative_apply_le
     (EuclideanSpace.basisFun (Fin 3) ℝ j) u
   exact (matrixL2Multiplier_bound (a j) ‖a j‖ (a j).norm_coe_le_norm _).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg (a j)))
  _ = _ := by rw [← Finset.sum_mul]; unfold principalSize; ring

def variableH1Operator (a : Fin 3 → MatrixCoefficient) (b : MatrixCoefficient) :
 SpatialH1 →L[ℂ] SpatialL2 :=
 spatialH1Operator + principalPerturbation a + (matrixL2Multiplier b).comp EuclideanDerivatives.value

@[simp] theorem variableH1Operator_apply (a : Fin 3 → MatrixCoefficient) (b : MatrixCoefficient)
 (u : SpatialH1) : variableH1Operator a b u =
 spatialH1Operator u + principalPerturbation a u + matrixL2Multiplier b (EuclideanDerivatives.value u) := rfl

theorem variable_to_flat_bound (a : Fin 3 → MatrixCoefficient) (b : MatrixCoefficient)
 (u : SpatialH1) :
 ‖spatialH1Operator u‖ ≤ ‖variableH1Operator a b u‖ +
  (2 * Real.pi) * principalSize a * ‖u‖ + ‖b‖ * ‖EuclideanDerivatives.value u‖ := by
 have he : spatialH1Operator u = variableH1Operator a b u - principalPerturbation a u -
   matrixL2Multiplier b (EuclideanDerivatives.value u) := by
  rw [variableH1Operator_apply]
  abel
 rw [he]
 exact (norm_sub_le _ _).trans
  (add_le_add ((norm_sub_le _ _).trans
   (add_le_add le_rfl (principalPerturbation_bound a u)))
    (matrixL2Multiplier_bound b ‖b‖ b.norm_coe_le_norm _))

theorem variable_graph_estimate_unabsorbed (a : Fin 3 → MatrixCoefficient)
 (b : MatrixCoefficient) (u : SpatialH1) :
 (1 - principalSize a) * ‖u‖ ≤
  (1 + (2 * Real.pi)⁻¹ * ‖b‖) * ‖EuclideanDerivatives.value u‖ +
   (2 * Real.pi)⁻¹ * ‖variableH1Operator a b u‖ := by
 have hg := flat_graph_estimate u
 have hp : 0 < 2 * Real.pi := by positivity
 have h := mul_le_mul_of_nonneg_left (variable_to_flat_bound a b u) (inv_nonneg.mpr hp.le)
 have hi : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ (ne_of_gt hp)
 have hc : (2 * Real.pi)⁻¹ * ((2 * Real.pi) * principalSize a * ‖u‖) =
   principalSize a * ‖u‖ := by
  calc
   _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (principalSize a * ‖u‖) := by ring
   _ = _ := by rw [hi, one_mul]
 rw [mul_add, mul_add, hc] at h
 nlinarith

theorem variable_graph_estimate (a : Fin 3 → MatrixCoefficient) (b : MatrixCoefficient)
 (ha : principalSize a < 1) (u : SpatialH1) :
 ‖u‖ ≤ ((1 + (2 * Real.pi)⁻¹ * ‖b‖) * ‖EuclideanDerivatives.value u‖ +
   (2 * Real.pi)⁻¹ * ‖variableH1Operator a b u‖) / (1 - principalSize a) := by
 apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
 rw [mul_comm ‖u‖ (1 - principalSize a)]
 exact variable_graph_estimate_unabsorbed a b u
end KnotHolonomy.Dots.Development.EuclideanDirac

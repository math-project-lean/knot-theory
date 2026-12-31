import KnotHolonomy.Dots.Development.EuclideanDirac.VariableMatrixMultiplier
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

private def spatialTranslationMaps : C(Spatial, C(Spatial, Spatial)) :=
 (ContinuousMap.mk (fun zx : Spatial × Spatial => zx.2 + -zx.1)
  (continuous_snd.add continuous_fst.neg)).curry

theorem continuous_translateSpatialL2 (u : SpatialL2) :
 Continuous (fun z : Spatial => translateSpatialL2 z u) := by
 exact continuous_const.compMeasurePreservingLp spatialTranslationMaps.continuous
  (fun z => measurePreserving_add_right volume (-z)) (by norm_num)

theorem matrixDifference_parameter_lipschitz (a : MatrixCoefficient) (L : ℝ≥0)
 (ha : LipschitzWith L a) : LipschitzWith L (matrixDifference a) := by
 apply LipschitzWith.of_dist_le_mul
 intro z w
 apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
 intro x
 have h := ha.dist_le_mul (x-w) (x-z)
 simpa only [matrixDifference_apply, BoundedContinuousFunction.sub_apply,
  dist_eq_norm, sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, norm_neg] using h
theorem matrixL2Multiplier_add (a b : MatrixCoefficient) :
 matrixL2Multiplier (a+b) = matrixL2Multiplier a + matrixL2Multiplier b := by
 ext u : 1
 apply Lp.ext
 filter_upwards [matrixL2Multiplier_ae (a+b) u, matrixL2Multiplier_ae a u,
  matrixL2Multiplier_ae b u, Lp.coeFn_add (matrixL2Multiplier a u) (matrixL2Multiplier b u)] with x hab ha hb hs
 change (matrixL2Multiplier (a+b) u) x = ((matrixL2Multiplier a u)+(matrixL2Multiplier b u)) x
 rw [hab, hs]
 simp only [Pi.add_apply, ha, hb, BoundedContinuousFunction.add_apply, add_apply]

theorem matrixL2Multiplier_smul (c : ℂ) (a : MatrixCoefficient) :
 matrixL2Multiplier (c • a) = c • matrixL2Multiplier a := by
 ext u : 1
 apply Lp.ext
 filter_upwards [matrixL2Multiplier_ae (c•a) u, matrixL2Multiplier_ae a u,
  Lp.coeFn_smul c (matrixL2Multiplier a u)] with x hc ha hs
 change (matrixL2Multiplier (c•a) u) x = (c • (matrixL2Multiplier a u)) x
 rw [hc, hs]
 simp only [Pi.smul_apply, ha, BoundedContinuousFunction.smul_apply, smul_apply]

private def matrixCoefficientLinear : MatrixCoefficient →ₗ[ℂ] (SpatialL2 →L[ℂ] SpatialL2) where
 toFun := matrixL2Multiplier
 map_add' := matrixL2Multiplier_add
 map_smul' := fun c a => by simpa using matrixL2Multiplier_smul c a

private theorem matrixCoefficientLinear_bound (a : MatrixCoefficient) :
 ‖matrixCoefficientLinear a‖ ≤ 1 * ‖a‖ := by
 change ‖matrixL2Multiplier a‖ ≤ 1 * ‖a‖
 simpa using norm_matrixL2Multiplier_le a

def matrixCoefficientAction : MatrixCoefficient →L[ℂ] (SpatialL2 →L[ℂ] SpatialL2) :=
 { matrixCoefficientLinear with
   cont := AddMonoidHomClass.continuous_of_bound matrixCoefficientLinear 1 matrixCoefficientLinear_bound }

@[simp] theorem matrixCoefficientAction_apply (a : MatrixCoefficient) :
 matrixCoefficientAction a = matrixL2Multiplier a := rfl

theorem continuous_translated_matrixDifference (a : MatrixCoefficient) (L : ℝ≥0)
 (ha : LipschitzWith L a) (u : SpatialL2) :
 Continuous (fun z => matrixL2Multiplier (matrixDifference a z) (translateSpatialL2 z u)) :=
 (matrixCoefficientAction.continuous.comp (matrixDifference_parameter_lipschitz a L ha).continuous).clm_apply
  (continuous_translateSpatialL2 u)
end KnotHolonomy.Dots.Development.EuclideanDirac

import KnotHolonomy.Dots.Development.EuclideanDirac.SpatialEnergy
import Mathlib.MeasureTheory.Function.Holder
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

abbrev MatrixCoefficient := Spatial →ᵇ (ComplexForm →L[ℂ] ComplexForm)

def matrixL2Multiplier (a : MatrixCoefficient) : SpatialL2 →L[ℂ] SpatialL2 :=
 (ContinuousLinearMap.id ℂ (ComplexForm →L[ℂ] ComplexForm)).holderL volume ∞ 2 2
  (a.memLp_top.toLp a)

theorem matrixL2Multiplier_ae (a : MatrixCoefficient) (u : SpatialL2) :
 matrixL2Multiplier a u =ᵐ[volume] fun x => a x (u x) := by
 filter_upwards [(ContinuousLinearMap.id ℂ (ComplexForm →L[ℂ] ComplexForm)).coeFn_holder
   (r := 2) (a.memLp_top.toLp a) u, (a.memLp_top (μ := volume)).coeFn_toLp] with x hm ha
 change matrixL2Multiplier a u x = _ at hm
 rw [hm]
 change (a.memLp_top.toLp a) x (u x) = _
 rw [ha]

theorem matrixL2Multiplier_bound (a : MatrixCoefficient) (C : ℝ)
 (ha : ∀ x, ‖a x‖ ≤ C) (u : SpatialL2) :
 ‖matrixL2Multiplier a u‖ ≤ C * ‖u‖ := by
 apply Lp.norm_le_mul_norm_of_ae_le_mul
 filter_upwards [matrixL2Multiplier_ae a u] with x hx
 rw [hx]
 exact (a x).le_opNorm (u x) |>.trans (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))

theorem norm_matrixL2Multiplier_le (a : MatrixCoefficient) : ‖matrixL2Multiplier a‖ ≤ ‖a‖ :=
 ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (matrixL2Multiplier_bound a ‖a‖ a.norm_coe_le_norm)

def matrixDifference (a : MatrixCoefficient) (z : Spatial) : MatrixCoefficient :=
 a - a.compContinuous ⟨fun x => x - z, continuous_id.sub continuous_const⟩

@[simp] theorem matrixDifference_apply (a : MatrixCoefficient) (z x : Spatial) :
 matrixDifference a z x = a x - a (x-z) := rfl

theorem matrixDifference_lipschitz_bound (a : MatrixCoefficient) (L : ℝ≥0)
 (ha : LipschitzWith L a) (z x : Spatial) :
 ‖matrixDifference a z x‖ ≤ L * ‖z‖ := by
 simpa [matrixDifference_apply, dist_eq_norm] using ha.dist_le_mul x (x-z)

theorem matrixDifference_L2_bound (a : MatrixCoefficient) (L : ℝ≥0)
 (ha : LipschitzWith L a) (z : Spatial) (u : SpatialL2) :
 ‖matrixL2Multiplier (matrixDifference a z) u‖ ≤ L * ‖z‖ * ‖u‖ :=
 matrixL2Multiplier_bound _ _ (matrixDifference_lipschitz_bound a L ha z) u
def translateSpatialL2 (z : Spatial) (u : SpatialL2) : SpatialL2 :=
 Lp.compMeasurePreserving (fun x => x + -z) (measurePreserving_add_right volume (-z)) u

theorem translateSpatialL2_ae (z : Spatial) (u : SpatialL2) :
 translateSpatialL2 z u =ᵐ[volume] fun x => u (x-z) := by
 simpa [translateSpatialL2, sub_eq_add_neg, Function.comp_def] using
  (Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume (-z)))

@[simp] theorem norm_translateSpatialL2 (z : Spatial) (u : SpatialL2) :
 ‖translateSpatialL2 z u‖ = ‖u‖ :=
 Lp.norm_compMeasurePreserving u (measurePreserving_add_right volume (-z))

theorem translated_matrixDifference_bound (a : MatrixCoefficient) (L : ℝ≥0)
 (ha : LipschitzWith L a) (z : Spatial) (u : SpatialL2) :
 ‖matrixL2Multiplier (matrixDifference a z) (translateSpatialL2 z u)‖ ≤
 L * ‖z‖ * ‖u‖ := by
 simpa only [norm_translateSpatialL2] using matrixDifference_L2_bound a L ha z (translateSpatialL2 z u)
end KnotHolonomy.Dots.Development.EuclideanDirac

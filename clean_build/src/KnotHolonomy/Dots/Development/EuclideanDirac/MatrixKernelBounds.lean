import KnotHolonomy.Dots.Development.EuclideanDirac.MatrixTranslationContinuity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped SchwartzMap ENNReal NNReal BoundedContinuousFunction
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def differenceKernel (a : MatrixCoefficient) (k : 𝓢(Spatial, ℂ)) (u : SpatialL2) : SpatialL2 :=
 ∫ z, k z • matrixL2Multiplier (matrixDifference a z) (translateSpatialL2 z u)

theorem differenceKernel_integrable (a : MatrixCoefficient) (L : ℝ≥0)
 (ha : LipschitzWith L a) (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (u : SpatialL2) :
 Integrable (fun z => k z • matrixL2Multiplier (matrixDifference a z) (translateSpatialL2 z u)) :=
 (k.continuous.smul (continuous_translated_matrixDifference a L ha u)).integrable_of_hasCompactSupport
  hk.smul_right

theorem differenceKernel_bound (a : MatrixCoefficient) (L : ℝ≥0)
 (ha : LipschitzWith L a) (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (u : SpatialL2) :
 ‖differenceKernel a k u‖ ≤ L * ‖u‖ * ∫ z : Spatial, ‖k z‖ * ‖z‖ := by
 have hi := differenceKernel_integrable a L ha k hk u
 have hj : Integrable (fun z : Spatial => ‖k z‖ * ((L : ℝ) * ‖z‖ * ‖u‖)) :=
  (k.continuous.norm.mul (continuous_const.mul continuous_norm |>.mul continuous_const)).integrable_of_hasCompactSupport
   (hk.norm.mul_right)
 calc
  ‖differenceKernel a k u‖ ≤ ∫ z, ‖k z • matrixL2Multiplier (matrixDifference a z) (translateSpatialL2 z u)‖ :=
   norm_integral_le_integral_norm _
  _ ≤ ∫ z : Spatial, ‖k z‖ * ((L : ℝ) * ‖z‖ * ‖u‖) :=
   integral_mono_ae hi.norm hj (Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (translated_matrixDifference_bound a L ha z u) (norm_nonneg _))
  _ = _ := by
   have h : (fun z : Spatial => ‖k z‖ * ((L : ℝ) * ‖z‖ * ‖u‖)) =
     fun z => ((L : ℝ) * ‖u‖) * (‖k z‖ * ‖z‖) := by funext z; ring
   rw [h, integral_const_mul]

def zerothKernel (b : MatrixCoefficient) (k : 𝓢(Spatial, ℂ)) (u : SpatialL2) : SpatialL2 :=
 ∫ z, k z • translateSpatialL2 z (matrixL2Multiplier b u)

theorem zerothKernel_integrable (b : MatrixCoefficient) (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (u : SpatialL2) :
 Integrable (fun z => k z • translateSpatialL2 z (matrixL2Multiplier b u)) :=
 (k.continuous.smul (continuous_translateSpatialL2 (matrixL2Multiplier b u))).integrable_of_hasCompactSupport
  hk.smul_right

theorem zerothKernel_bound (b : MatrixCoefficient) (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (u : SpatialL2) :
 ‖zerothKernel b k u‖ ≤ (∫ z : Spatial, ‖k z‖) * (‖b‖ * ‖u‖) := by
 have hi := zerothKernel_integrable b k hk u
 have hj : Integrable (fun z : Spatial => ‖k z‖ * (‖b‖ * ‖u‖)) :=
  (k.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport hk.norm.mul_right
 calc
  ‖zerothKernel b k u‖ ≤ ∫ z, ‖k z • translateSpatialL2 z (matrixL2Multiplier b u)‖ :=
   norm_integral_le_integral_norm _
  _ ≤ ∫ z : Spatial, ‖k z‖ * (‖b‖ * ‖u‖) :=
   integral_mono_ae hi.norm hj (Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [norm_smul, norm_translateSpatialL2]
    exact mul_le_mul_of_nonneg_left (matrixL2Multiplier_bound b ‖b‖ b.norm_coe_le_norm u) (norm_nonneg _))
  _ = _ := integral_mul_const _ _
end KnotHolonomy.Dots.Development.EuclideanDirac

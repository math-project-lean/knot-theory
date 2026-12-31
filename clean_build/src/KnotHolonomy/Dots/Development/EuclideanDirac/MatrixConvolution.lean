import KnotHolonomy.Dots.Development.EuclideanDirac.MatrixKernelBounds
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped SchwartzMap ENNReal NNReal BoundedContinuousFunction
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def schwartzConvolutionL2 (k : 𝓢(Spatial, ℂ)) (u : SpatialL2) : SpatialL2 :=
 ∫ z, k z • translateSpatialL2 z u

theorem schwartzConvolutionL2_integrable (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (u : SpatialL2) :
 Integrable (fun z => k z • translateSpatialL2 z u) :=
 (k.continuous.smul (continuous_translateSpatialL2 u)).integrable_of_hasCompactSupport hk.smul_right

theorem matrix_translation_commutator (a : MatrixCoefficient) (z : Spatial) (u : SpatialL2) :
 matrixL2Multiplier a (translateSpatialL2 z u) - translateSpatialL2 z (matrixL2Multiplier a u) =
 matrixL2Multiplier (matrixDifference a z) (translateSpatialL2 z u) := by
 apply Lp.ext
 have hm := (measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae
  (matrixL2Multiplier_ae a u)
 filter_upwards [Lp.coeFn_sub (matrixL2Multiplier a (translateSpatialL2 z u))
   (translateSpatialL2 z (matrixL2Multiplier a u)),
  matrixL2Multiplier_ae a (translateSpatialL2 z u),
  matrixL2Multiplier_ae (matrixDifference a z) (translateSpatialL2 z u),
  translateSpatialL2_ae z u, translateSpatialL2_ae z (matrixL2Multiplier a u), hm] with x hs ha hd hu ht hm
 rw [hs]
 simp only [Pi.sub_apply]
 rw [ha, hd, hu, ht]
 change matrixL2Multiplier a u (x + -z) = _ at hm
 simp only [sub_eq_add_neg, hm, matrixDifference_apply, add_apply, neg_apply]

theorem matrix_convolution_commutator (a : MatrixCoefficient) (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (u : SpatialL2) :
 matrixL2Multiplier a (schwartzConvolutionL2 k u) -
 schwartzConvolutionL2 k (matrixL2Multiplier a u) = differenceKernel a k u := by
 have hi := schwartzConvolutionL2_integrable k hk u
 have hj := schwartzConvolutionL2_integrable k hk (matrixL2Multiplier a u)
 unfold schwartzConvolutionL2 differenceKernel
 rw [← (matrixL2Multiplier a).integral_comp_comm hi, ← integral_sub
  ((matrixL2Multiplier a).integrable_comp hi) hj]
 apply integral_congr_ae
 filter_upwards with z
 rw [map_smul, ← smul_sub, matrix_translation_commutator]

theorem matrix_convolution_commutator_bound (a : MatrixCoefficient) (L : ℝ≥0)
 (ha : LipschitzWith L a) (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (u : SpatialL2) :
 ‖matrixL2Multiplier a (schwartzConvolutionL2 k u) -
 schwartzConvolutionL2 k (matrixL2Multiplier a u)‖ ≤
 L * ‖u‖ * ∫ z : Spatial, ‖k z‖ * ‖z‖ := by
 rw [matrix_convolution_commutator a k hk u]
 exact differenceKernel_bound a L ha k hk u
end KnotHolonomy.Dots.Development.EuclideanDirac

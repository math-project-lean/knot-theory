import KnotHolonomy.Dots.Development.EuclideanDirac.MatrixConvolution
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped SchwartzMap
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

theorem translateSpatialL2_add (z : Spatial) (u w : SpatialL2) :
 translateSpatialL2 z (u+w) = translateSpatialL2 z u + translateSpatialL2 z w :=
 (Lp.compMeasurePreservingₗ ℂ (fun x : Spatial => x + -z)
  (measurePreserving_add_right volume (-z))).map_add u w

theorem translateSpatialL2_smul (z : Spatial) (c : ℂ) (u : SpatialL2) :
 translateSpatialL2 z (c • u) = c • translateSpatialL2 z u :=
 (Lp.compMeasurePreservingₗ ℂ (fun x : Spatial => x + -z)
  (measurePreserving_add_right volume (-z))).map_smul c u

theorem schwartzConvolutionL2_bound (k : 𝓢(Spatial, ℂ)) (u : SpatialL2) :
 ‖schwartzConvolutionL2 k u‖ ≤ (∫ z : Spatial, ‖k z‖) * ‖u‖ := by
 calc
  ‖schwartzConvolutionL2 k u‖ ≤ ∫ z, ‖k z • translateSpatialL2 z u‖ :=
   norm_integral_le_integral_norm _
  _ = _ := by simp only [norm_smul, norm_translateSpatialL2, integral_mul_const]

def schwartzConvolutionLinear (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) :
 SpatialL2 →ₗ[ℂ] SpatialL2 where
 toFun := schwartzConvolutionL2 k
 map_add' u w := by
  unfold schwartzConvolutionL2
  simp only [translateSpatialL2_add, smul_add]
  exact integral_add (schwartzConvolutionL2_integrable k hk u)
   (schwartzConvolutionL2_integrable k hk w)
 map_smul' c u := by
  change schwartzConvolutionL2 k (c • u) = c • schwartzConvolutionL2 k u
  unfold schwartzConvolutionL2
  calc
   _ = ∫ z : Spatial, c • (k z • translateSpatialL2 z u) := by
    apply integral_congr_ae
    filter_upwards with z
    rw [translateSpatialL2_smul, smul_comm]
   _ = _ := integral_smul c _

def schwartzConvolutionCLM (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) :
 SpatialL2 →L[ℂ] SpatialL2 :=
 (schwartzConvolutionLinear k hk).mkContinuous (∫ z : Spatial, ‖k z‖)
  (schwartzConvolutionL2_bound k)

@[simp] theorem schwartzConvolutionCLM_apply (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (u : SpatialL2) :
 schwartzConvolutionCLM k hk u = schwartzConvolutionL2 k u := rfl

theorem norm_schwartzConvolutionCLM_le (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) :
 ‖schwartzConvolutionCLM k hk‖ ≤ ∫ z : Spatial, ‖k z‖ :=
 ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun z => norm_nonneg (k z)))
  (schwartzConvolutionL2_bound k)

theorem schwartzConvolutionL2_evaluation (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (u : SpatialL2) (A : SpatialL2 →L[ℂ] ComplexForm) :
 A (schwartzConvolutionL2 k u) = ∫ z : Spatial, k z • A (translateSpatialL2 z u) := by
 rw [schwartzConvolutionL2, ← A.integral_comp_comm (schwartzConvolutionL2_integrable k hk u)]
 simp only [map_smul]
end KnotHolonomy.Dots.Development.EuclideanDirac

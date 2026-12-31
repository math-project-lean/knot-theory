import KnotHolonomy.Dots.Development.EuclideanDirac.L2ConvolutionContinuity
import KnotHolonomy.Dots.Development.EuclideanDirac.DistributionConvolution
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TemperedDistribution
open scoped SchwartzMap
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def schwartzL2Pairing (phi : 𝓢(Spatial, ℂ)) : SpatialL2 →L[ℂ] ComplexForm :=
 (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ComplexForm phi).comp
  (Lp.toTemperedDistributionCLM ComplexForm volume 2)

@[simp] theorem schwartzL2Pairing_apply (phi : 𝓢(Spatial, ℂ)) (u : SpatialL2) :
 schwartzL2Pairing phi u = ∫ x : Spatial, phi x • u x := by
 exact Lp.toTemperedDistribution_apply u phi

theorem schwartzL2Pairing_translate (phi : 𝓢(Spatial, ℂ))
 (u : 𝓢(Spatial, ComplexForm)) (z : Spatial) :
 schwartzL2Pairing phi (translateSpatialL2 z (u.toLp 2 volume)) =
 ∫ x : Spatial, phi x • u (x-z) := by
 rw [schwartzL2Pairing_apply]
 apply integral_congr_ae
 filter_upwards [translateSpatialL2_ae z (u.toLp 2 volume),
  (measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae
   (u.coeFn_toLp 2 volume)] with x hx hu
 rw [hx]
 simpa only [sub_eq_add_neg, Function.comp_apply] using congrArg (fun v : ComplexForm => phi x • v) hu

theorem schwartzConvolutionL2_schwartz_pairing (k phi : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (u : 𝓢(Spatial, ComplexForm)) :
 schwartzL2Pairing phi (schwartzConvolutionL2 k (u.toLp 2 volume)) =
 ∫ z : Spatial, k z • ∫ x : Spatial, phi x • u (x-z) := by
 rw [schwartzConvolutionL2_evaluation k hk _ (schwartzL2Pairing phi)]
 simp only [schwartzL2Pairing_translate]

theorem schwartz_pairing_joint_integrable (k phi : 𝓢(Spatial, ℂ))
 (u : 𝓢(Spatial, ComplexForm)) :
 Integrable (fun p : Spatial × Spatial => k p.1 • (phi (p.2+p.1) • u p.2)) (volume.prod volume) := by
 have hb : Integrable (fun p : Spatial × Spatial =>
   ‖k p.1‖ * (‖phi.toBoundedContinuousFunction‖ * ‖u p.2‖)) (volume.prod volume) := by
  simpa only [smul_eq_mul] using
   k.integrable.norm.smul_prod (u.integrable.norm.const_mul ‖phi.toBoundedContinuousFunction‖)
 apply hb.mono'
 · exact ((k.continuous.comp continuous_fst).smul
    ((phi.continuous.comp (continuous_snd.add continuous_fst)).smul
     (u.continuous.comp continuous_snd))).aestronglyMeasurable
 · exact Filter.Eventually.of_forall fun p => by
    simp only [norm_smul]
    exact mul_le_mul_of_nonneg_left
     (mul_le_mul_of_nonneg_right (phi.toBoundedContinuousFunction.norm_coe_le_norm (p.2+p.1))
      (norm_nonneg _)) (norm_nonneg _)

theorem schwartz_pairing_fubini (k phi : 𝓢(Spatial, ℂ))
 (u : 𝓢(Spatial, ComplexForm)) :
 (∫ z : Spatial, ∫ y : Spatial, k z • (phi (y+z) • u y)) =
 ∫ y : Spatial, ∫ z : Spatial, k z • (phi (y+z) • u y) :=
 integral_integral_swap (schwartz_pairing_joint_integrable k phi u)

theorem scalarSchwartzConvolution_reflected_integral (k phi : 𝓢(Spatial, ℂ)) (y : Spatial) :
 scalarSchwartzConvolution (reflectSchwartz k) phi y =
 ∫ z : Spatial, k z * phi (y+z) := by
 rw [scalarSchwartzConvolution, SchwartzMap.convolution_apply]
 change (∫ z : Spatial, k (-z) * phi (y-z)) = _
 simpa only [neg_neg, sub_neg_eq_add] using
  (integral_neg_eq_self (fun z : Spatial => k (-z) * phi (y-z)) volume).symm

theorem schwartz_pairing_translation_integral (phi : 𝓢(Spatial, ℂ))
 (u : 𝓢(Spatial, ComplexForm)) (z : Spatial) :
 (∫ x : Spatial, phi x • u (x-z)) = ∫ y : Spatial, phi (y+z) • u y := by
 simpa only [add_sub_cancel_right] using
  (integral_add_right_eq_self (fun x : Spatial => phi x • u (x-z)) z).symm

theorem schwartzConvolutionL2_schwartz_distribution (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (u : 𝓢(Spatial, ComplexForm)) :
 (schwartzConvolutionL2 k (u.toLp 2 volume) : 𝓢'(Spatial, ComplexForm)) =
 distributionConvolution k (u.toLp 2 volume : 𝓢'(Spatial, ComplexForm)) := by
 ext phi : 1
 change schwartzL2Pairing phi (schwartzConvolutionL2 k (u.toLp 2 volume)) =
  (u.toLp 2 volume : 𝓢'(Spatial, ComplexForm)) (scalarSchwartzConvolution (reflectSchwartz k) phi)
 rw [schwartzConvolutionL2_schwartz_pairing k phi hk u,
  Lp.toTemperedDistribution_toLp_eq]
 rw [SchwartzMap.toTemperedDistributionCLM_apply_apply volume u
  (scalarSchwartzConvolution (reflectSchwartz k) phi)]
 calc
  _ = ∫ z : Spatial, ∫ y : Spatial, k z • (phi (y+z) • u y) := by
   apply integral_congr_ae
   filter_upwards with z
   rw [schwartz_pairing_translation_integral, integral_smul]
  _ = ∫ y : Spatial, ∫ z : Spatial, k z • (phi (y+z) • u y) := schwartz_pairing_fubini k phi u
  _ = _ := by
   apply integral_congr_ae
   filter_upwards with y
   rw [scalarSchwartzConvolution_reflected_integral, ← integral_smul_const]
   simp only [smul_smul]

theorem schwartzConvolutionL2_distribution (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (u : SpatialL2) :
 (schwartzConvolutionL2 k u : 𝓢'(Spatial, ComplexForm)) =
 distributionConvolution k (u : 𝓢'(Spatial, ComplexForm)) := by
 let L : SpatialL2 →L[ℂ] 𝓢'(Spatial, ComplexForm) :=
  (Lp.toTemperedDistributionCLM ComplexForm volume 2).comp (schwartzConvolutionCLM k hk)
 let R : SpatialL2 →L[ℂ] 𝓢'(Spatial, ComplexForm) :=
  (distributionConvolution k).comp (Lp.toTemperedDistributionCLM ComplexForm volume 2)
 have he : (L : SpatialL2 → 𝓢'(Spatial, ComplexForm)) = R :=
  (SchwartzMap.denseRange_toLpCLM (E := Spatial) (F := ComplexForm)
   (p := 2) (μ := volume) (by simp)).equalizer L.continuous R.continuous (by
    funext w
    exact schwartzConvolutionL2_schwartz_distribution k hk w)
 exact congrFun he u
end KnotHolonomy.Dots.Development.EuclideanDirac

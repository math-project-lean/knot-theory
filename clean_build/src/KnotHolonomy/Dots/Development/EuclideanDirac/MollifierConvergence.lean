import KnotHolonomy.Dots.Development.EuclideanDirac.L2ConvolutionContinuity
import KnotHolonomy.Dots.Development.EuclideanDirac.KernelRescaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped SchwartzMap Topology
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

@[simp] theorem translateSpatialL2_zero (u : SpatialL2) : translateSpatialL2 0 u = u := by
 apply Lp.ext
 simpa only [sub_zero] using translateSpatialL2_ae 0 u

def scaledTranslationIntegral (k : 𝓢(Spatial, ℂ)) (u : SpatialL2) (ε : ℝ) : SpatialL2 :=
 ∫ z : Spatial, k z • translateSpatialL2 (ε • z) u

theorem scaledTranslationIntegral_tendsto (k : 𝓢(Spatial, ℂ)) (u : SpatialL2) :
 Tendsto (scaledTranslationIntegral k u) (𝓝 0) (𝓝 ((∫ z : Spatial, k z) • u)) := by
 have ht : Tendsto (fun ε : ℝ => ∫ z : Spatial, k z • translateSpatialL2 (ε • z) u)
   (𝓝 0) (𝓝 (∫ z : Spatial, k z • u)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z : Spatial => ‖k z‖ * ‖u‖)
  · apply Filter.Eventually.of_forall
    intro ε
    have hz : Continuous (fun z : Spatial => ε • z) := by fun_prop
    have ht : Continuous (fun z : Spatial => translateSpatialL2 (ε • z) u) :=
      (continuous_translateSpatialL2 u).comp hz
    exact (k.continuous.smul ht).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun ε => Filter.Eventually.of_forall (fun z => by
      simp only [norm_smul, norm_translateSpatialL2, le_refl]))
  · exact k.integrable.norm.mul_const ‖u‖
  · apply Filter.Eventually.of_forall
    intro z
    have hz : Continuous (fun ε : ℝ => ε • z) := continuous_id.smul continuous_const
    have hc : Continuous (fun ε : ℝ => k z • translateSpatialL2 (ε • z) u) :=
      (continuous_const (y := k z)).smul ((continuous_translateSpatialL2 u).comp hz)
    simpa only [zero_smul, translateSpatialL2_zero] using hc.continuousAt.tendsto (x := (0 : ℝ))
 change Tendsto (fun ε : ℝ => ∫ z : Spatial, k z • translateSpatialL2 (ε • z) u) (𝓝 0) _
 simpa only [integral_smul_const] using ht

theorem rescaledConvolution_eq_scaledTranslationIntegral
 (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (u : SpatialL2)
 (ε : ℝ) (hε : 0 < ε) :
 schwartzConvolutionL2 (rescaledSchwartz ε hε k hk) u = scaledTranslationIntegral k u ε := by
 have he : (fun x : Spatial => rescaledSchwartz ε hε k hk x • translateSpatialL2 x u) =
   fun x => (ε ^ 3)⁻¹ • (k (ε⁻¹ • x) • translateSpatialL2 (ε • (ε⁻¹ • x)) u) := by
  funext x
  simp only [rescaledSchwartz_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hε), one_smul]
  exact smul_assoc ((ε ^ 3)⁻¹ : ℝ) (k (ε⁻¹ • x)) (translateSpatialL2 x u)
 rw [schwartzConvolutionL2, he, integral_smul,
  Measure.integral_comp_inv_smul_of_nonneg volume
   (fun z : Spatial => k z • translateSpatialL2 (ε • z) u) hε.le]
 simp [Spatial, smul_smul, ne_of_gt hε, scaledTranslationIntegral]

theorem normalized_rescaledConvolution_tendsto
 (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (hm : (∫ z : Spatial, k z) = 1)
 (u : SpatialL2) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
 Tendsto (fun n => schwartzConvolutionL2 (rescaledSchwartz (ε n) (hε n) k hk) u)
  atTop (𝓝 u) := by
 have h := (scaledTranslationIntegral_tendsto k u).comp hlim
 simpa only [rescaledConvolution_eq_scaledTranslationIntegral, hm, one_smul, Function.comp_def] using h
end KnotHolonomy.Dots.Development.EuclideanDirac

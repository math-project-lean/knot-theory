import KnotHolonomy.Dots.Development.EuclideanDirac.ConvolutionPairing
import KnotHolonomy.Dots.Development.EuclideanDirac.UniformDerivativeKernels
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

theorem matrix_nondivergence_product
 (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (u : 𝓢'(Spatial, ComplexForm)) (v : Spatial) :
 matrixDistributionAction a (∂_{v} u) =
 ∂_{v} (matrixDistributionAction a u) - matrixDistributionAction (∂_{v} a) u :=
 eq_sub_of_add_eq (matrixDistributionAction_derivative a u v).symm

theorem derivativeKernelSum_L2_identity
 (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (v : Spatial) (u : SpatialL2) :
 matrixL2Multiplier a.toBoundedContinuousFunction (schwartzConvolutionL2 (∂_{v} k) u) -
  (schwartzConvolutionL2 (∂_{v} k) (matrixL2Multiplier a.toBoundedContinuousFunction u) -
   schwartzConvolutionL2 k
    (matrixL2Multiplier (∂_{v} a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)).toBoundedContinuousFunction u)) =
 derivativeKernelSum a k v u := by
 unfold derivativeKernelSum
 rw [← matrix_convolution_commutator a.toBoundedContinuousFunction (∂_{v} k)
  (schwartz_lineDeriv_compact k hk v) u]
 change _ = _ + schwartzConvolutionL2 k
  (matrixL2Multiplier (∂_{v} a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)).toBoundedContinuousFunction u)
 abel

theorem matrix_friedrichs_commutator
 (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (v : Spatial) (u : SpatialL2) :
 matrixDistributionAction a (∂_{v} (distributionConvolution k (u : 𝓢'(Spatial, ComplexForm)))) -
 distributionConvolution k (matrixDistributionAction a (∂_{v} (u : 𝓢'(Spatial, ComplexForm)))) =
 (derivativeKernelSum a k v u : 𝓢'(Spatial, ComplexForm)) := by
 have hk' := schwartz_lineDeriv_compact k hk v
 simp only [matrix_nondivergence_product, map_sub, ← distributionConvolution_derivative,
  ← distributionConvolution_kernel_derivative]
 rw [← matrixL2Multiplier_distribution a u,
  ← matrixL2Multiplier_distribution (∂_{v} a) u,
  ← schwartzConvolutionL2_distribution (∂_{v} k) hk' u,
  ← schwartzConvolutionL2_distribution (∂_{v} k) hk' (matrixL2Multiplier a.toBoundedContinuousFunction u),
  ← schwartzConvolutionL2_distribution k hk
   (matrixL2Multiplier (∂_{v} a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)).toBoundedContinuousFunction u),
  ← matrixL2Multiplier_distribution a (schwartzConvolutionL2 (∂_{v} k) u)]
 have h := congrArg (Lp.toTemperedDistributionCLM ComplexForm volume 2)
  (derivativeKernelSum_L2_identity a k hk v u)
 simpa only [map_sub, Lp.toTemperedDistributionCLM_apply] using h

theorem uniform_matrix_friedrichs_commutator
 (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (ε : ℝ) (hε : 0 < ε)
 (v : Spatial) (u : SpatialL2) :
 ∃ r : SpatialL2,
  matrixDistributionAction a
    (∂_{v} (distributionConvolution (rescaledSchwartz ε hε k hk) (u : 𝓢'(Spatial, ComplexForm)))) -
   distributionConvolution (rescaledSchwartz ε hε k hk)
    (matrixDistributionAction a (∂_{v} (u : 𝓢'(Spatial, ComplexForm)))) =
    (r : 𝓢'(Spatial, ComplexForm)) ∧
  ‖r‖ ≤ ((schwartzMatrixLipschitzConstant a : ℝ) *
    (∫ z : Spatial, ‖(∂_{v} k : 𝓢(Spatial, ℂ)) z‖ * ‖z‖) +
   (∫ z : Spatial, ‖k z‖) *
    ‖(∂_{v} a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)).toBoundedContinuousFunction‖) * ‖u‖ := by
 have hkε : HasCompactSupport (rescaledSchwartz ε hε k hk) :=
  rescaledKernel_compact ε hε k hk
 refine ⟨derivativeKernelSum a (rescaledSchwartz ε hε k hk) v u, ?_, ?_⟩
 · exact matrix_friedrichs_commutator a (rescaledSchwartz ε hε k hk) hkε v u
 · exact scaled_derivativeKernelSum_bound a k hk ε hε v u
end KnotHolonomy.Dots.Development.EuclideanDirac

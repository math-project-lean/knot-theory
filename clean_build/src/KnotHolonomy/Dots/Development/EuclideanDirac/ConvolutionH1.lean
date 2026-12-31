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

def convolutionDiracOutput (k : 𝓢(Spatial, ℂ)) (u : SpatialL2) : SpatialL2 :=
 ∑ j : Fin 3, (spatialCoefficient j).compLp
  (schwartzConvolutionL2 (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} k) u)

theorem convolutionDiracOutput_distribution (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (u : SpatialL2) :
 (convolutionDiracOutput k u : 𝓢'(Spatial, ComplexForm)) =
 spatialDistributionDirac (schwartzConvolutionL2 k u : 𝓢'(Spatial, ComplexForm)) := by
 unfold convolutionDiracOutput
 rw [← Lp.toTemperedDistributionCLM_apply, map_sum,
  schwartzConvolutionL2_distribution k hk u]
 simp only [Lp.toTemperedDistributionCLM_apply, ← distributionPost_L2,
  spatialDistributionDirac, ← distributionConvolution_kernel_derivative]
 apply Finset.sum_congr rfl
 intro j _
 rw [schwartzConvolutionL2_distribution _
  (schwartz_lineDeriv_compact k hk (EuclideanSpace.basisFun (Fin 3) ℝ j)) u]

theorem schwartzConvolutionL2_existing_H1 (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (u : SpatialL2) :
 ∃ v : SpatialH1, EuclideanDerivatives.value v = schwartzConvolutionL2 k u ∧
  spatialH1Operator v = convolutionDiracOutput k u ∧
  ‖v‖^2 = ‖schwartzConvolutionL2 k u‖^2 +
   ((2 * Real.pi)⁻¹)^2 * ‖convolutionDiracOutput k u‖^2 ∧
  ‖v‖ ≤ ‖schwartzConvolutionL2 k u‖ + (2 * Real.pi)⁻¹ * ‖convolutionDiracOutput k u‖ :=
 spatial_distribution_L2_energy _ _ (convolutionDiracOutput_distribution k hk u).symm

end KnotHolonomy.Dots.Development.EuclideanDirac

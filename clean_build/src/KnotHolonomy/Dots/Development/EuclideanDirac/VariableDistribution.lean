import KnotHolonomy.Dots.Development.EuclideanDirac.VariableGraphEstimate
import KnotHolonomy.Dots.Development.EuclideanDirac.FriedrichsCommutator
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def variableDistributionOperator
 (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (u : 𝓢'(Spatial, ComplexForm)) : 𝓢'(Spatial, ComplexForm) :=
 spatialDistributionDirac u +
  (∑ j : Fin 3, matrixDistributionAction (a j)
   (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} u)) + matrixDistributionAction b u

theorem principalPerturbation_distribution
 (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)) (u : SpatialH1) :
 (principalPerturbation (fun j => (a j).toBoundedContinuousFunction) u :
  𝓢'(Spatial, ComplexForm)) = ∑ j : Fin 3, matrixDistributionAction (a j)
   (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j}
     (EuclideanDerivatives.value u : 𝓢'(Spatial, ComplexForm))) := by
 rw [principalPerturbation_apply, ← Lp.toTemperedDistributionCLM_apply, map_sum]
 simp only [Lp.toTemperedDistributionCLM_apply, matrixL2Multiplier_distribution,
  EuclideanDerivatives.derivative_is_weakDerivative]

theorem variableH1Operator_distribution
 (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (b : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)) (u : SpatialH1) :
 (variableH1Operator (fun j => (a j).toBoundedContinuousFunction)
   b.toBoundedContinuousFunction u : 𝓢'(Spatial, ComplexForm)) =
 variableDistributionOperator a b (EuclideanDerivatives.value u : 𝓢'(Spatial, ComplexForm)) := by
 rw [variableH1Operator_apply, ← Lp.toTemperedDistributionCLM_apply, map_add, map_add]
 simp only [Lp.toTemperedDistributionCLM_apply, spatialH1Operator_distribution,
  principalPerturbation_distribution, matrixL2Multiplier_distribution,
  variableDistributionOperator]

def principalFriedrichsRemainder
 (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (k : 𝓢(Spatial, ℂ)) (u : SpatialL2) : SpatialL2 :=
 ∑ j : Fin 3, derivativeKernelSum (a j) k (EuclideanSpace.basisFun (Fin 3) ℝ j) u

theorem principal_friedrichs_commutator
 (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (u : SpatialL2) :
 (∑ j : Fin 3, matrixDistributionAction (a j)
   (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j}
    (distributionConvolution k (u : 𝓢'(Spatial, ComplexForm))))) -
 distributionConvolution k (∑ j : Fin 3, matrixDistributionAction (a j)
   (∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} (u : 𝓢'(Spatial, ComplexForm)))) =
 (principalFriedrichsRemainder a k u : 𝓢'(Spatial, ComplexForm)) := by
 rw [map_sum, ← Finset.sum_sub_distrib]
 unfold principalFriedrichsRemainder
 simp only [← Lp.toTemperedDistributionCLM_apply, map_sum]
 apply Finset.sum_congr rfl
 intro j _
 exact matrix_friedrichs_commutator (a j) k hk _ u

def principalFriedrichsConstant
 (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (k : 𝓢(Spatial, ℂ)) : ℝ := ∑ j : Fin 3,
 ((schwartzMatrixLipschitzConstant (a j) : ℝ) *
   (∫ z : Spatial, ‖(∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} k : 𝓢(Spatial, ℂ)) z‖ * ‖z‖) +
  (∫ z : Spatial, ‖k z‖) *
   ‖(∂_{EuclideanSpace.basisFun (Fin 3) ℝ j} (a j) :
     𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)).toBoundedContinuousFunction‖)

theorem principalFriedrichsRemainder_uniform_bound
 (a : Fin 3 → 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (ε : ℝ) (hε : 0 < ε)
 (u : SpatialL2) :
 ‖principalFriedrichsRemainder a (rescaledSchwartz ε hε k hk) u‖ ≤
  principalFriedrichsConstant a k * ‖u‖ := by
 unfold principalFriedrichsRemainder principalFriedrichsConstant
 rw [Finset.sum_mul]
 exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ =>
  scaled_derivativeKernelSum_bound (a j) k hk ε hε _ u))
end KnotHolonomy.Dots.Development.EuclideanDirac

import KnotHolonomy.Dots.Development.EuclideanDirac.DistributionProductRule
import KnotHolonomy.Dots.Development.EuclideanDirac.VariableMatrixMultiplier
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def formCoordinate (i : Fin 4) (c : Fin 3) : ComplexForm →L[ℂ] ℂ :=
 (PiLp.proj 2 (fun _ : Fin 3 => ℂ) c).comp
  (PiLp.proj 2 (fun _ : Fin 4 => SU2ComplexCoefficient.Color) i)

@[simp] theorem formCoordinate_apply (i : Fin 4) (c : Fin 3) (u : ComplexForm) :
 formCoordinate i c u = u i c := rfl

def formBasisVector (i : Fin 4) (c : Fin 3) : ComplexForm :=
 PiLp.single 2 i (PiLp.single 2 c 1)

@[simp] theorem formBasisVector_apply (i : Fin 4) (c : Fin 3) (j : Fin 4) (d : Fin 3) :
 formBasisVector i c j d = if j=i then (if d=c then 1 else 0) else 0 := by
 by_cases h : j=i
 · subst j
   simp [formBasisVector]
 · simp [formBasisVector, h]

def formCoordinateEmbedding (i : Fin 4) (c : Fin 3) : ℂ →L[ℂ] ComplexForm :=
 (ContinuousLinearMap.id ℂ ℂ).smulRight (formBasisVector i c)

@[simp] theorem formCoordinateEmbedding_apply (i : Fin 4) (c : Fin 3) (z : ℂ) :
 formCoordinateEmbedding i c z = z • formBasisVector i c := rfl

theorem form_coordinate_reconstruction (u : ComplexForm) :
 (∑ i : Fin 4, ∑ c : Fin 3, formCoordinate i c u • formBasisVector i c) = u := by
 ext j d
 simp [formCoordinate_apply, WithLp.ofLp_sum, Finset.sum_apply]

def matrixEntrySchwartz (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (i : Fin 4) (c : Fin 3) (j : Fin 4) (d : Fin 3) : 𝓢(Spatial, ℂ) :=
 SchwartzMap.postcompCLM ((formCoordinate i c).comp
  (ContinuousLinearMap.apply ℂ ComplexForm (formBasisVector j d))) a

@[simp] theorem matrixEntrySchwartz_apply (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (i : Fin 4) (c : Fin 3) (j : Fin 4) (d : Fin 3) (x : Spatial) :
 matrixEntrySchwartz a i c j d x = a x (formBasisVector j d) i c := rfl

/-- Literal finite-coordinate multiplication on the unchanged tempered-distribution carrier. -/
def matrixDistributionAction (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (u : 𝓢'(Spatial, ComplexForm)) : 𝓢'(Spatial, ComplexForm) :=
 ∑ i : Fin 4, ∑ c : Fin 3, ∑ j : Fin 4, ∑ d : Fin 3,
 distributionPost (formCoordinateEmbedding i c)
  (TemperedDistribution.smulLeftCLM ℂ (matrixEntrySchwartz a i c j d)
   (distributionPost (formCoordinate j d) u))

theorem matrixEntrySchwartz_derivative
 (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (i : Fin 4) (c : Fin 3) (j : Fin 4) (d : Fin 3) (v : Spatial) :
 matrixEntrySchwartz (∂_{v} a) i c j d = ∂_{v} (matrixEntrySchwartz a i c j d) := by
 let L := (formCoordinate i c).comp
  (ContinuousLinearMap.apply ℂ ComplexForm (formBasisVector j d))
 ext x
 simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
 change L (fderiv ℝ a x v) = fderiv ℝ (fun y => L (a y)) x v
 have h := ((L.restrictScalars ℝ).hasFDerivAt).comp x a.differentiableAt.hasFDerivAt
 exact (congrArg (fun T => T v) h.fderiv).symm

theorem scalar_distribution_product_derivative (chi : 𝓢(Spatial, ℂ))
 (u : 𝓢'(Spatial, ℂ)) (v : Spatial) :
 ∂_{v} (TemperedDistribution.smulLeftCLM ℂ chi u) =
  TemperedDistribution.smulLeftCLM ℂ chi (∂_{v} u) +
  TemperedDistribution.smulLeftCLM ℂ (∂_{v} chi : 𝓢(Spatial, ℂ)) u := by
 ext phi : 1
 simp only [TemperedDistribution.lineDerivOp_apply_apply,
  TemperedDistribution.smulLeftCLM_apply_apply, add_apply,
  schwartz_product_derivative, map_neg, map_add]
 abel

theorem matrixDistributionAction_derivative
 (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (u : 𝓢'(Spatial, ComplexForm)) (v : Spatial) :
 ∂_{v} (matrixDistributionAction a u) =
 matrixDistributionAction a (∂_{v} u) + matrixDistributionAction (∂_{v} a) u := by
 simp only [matrixDistributionAction, LineDeriv.lineDerivOp_sum, ← distributionPost_derivative,
  scalar_distribution_product_derivative, map_add, Finset.sum_add_distrib,
  matrixEntrySchwartz_derivative]
end KnotHolonomy.Dots.Development.EuclideanDirac

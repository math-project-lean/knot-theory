import KnotHolonomy.Dots.Development.EuclideanDirac.MatrixL2Distribution
import Mathlib.Analysis.Fourier.Convolution
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TemperedDistribution
open scoped SchwartzMap LineDeriv FourierTransform
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def reflectSchwartz (k : 𝓢(Spatial, ℂ)) : 𝓢(Spatial, ℂ) :=
 SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := Spatial)) k

@[simp] theorem reflectSchwartz_apply (k : 𝓢(Spatial, ℂ)) (x : Spatial) :
 reflectSchwartz k x = k (-x) := rfl

def scalarSchwartzConvolution (k : 𝓢(Spatial, ℂ)) :
 𝓢(Spatial, ℂ) →L[ℂ] 𝓢(Spatial, ℂ) :=
 SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k

theorem scalarSchwartzConvolution_derivative_right (k phi : 𝓢(Spatial, ℂ)) (v : Spatial) :
 ∂_{v} (scalarSchwartzConvolution k phi) = scalarSchwartzConvolution k (∂_{v} phi) := by
 have hi : (fun x : Spatial => inner ℝ x v).HasTemperateGrowth :=
  ((innerSL ℝ).flip v).hasTemperateGrowth
 have hf : 𝓕 (∂_{v} (scalarSchwartzConvolution k phi)) =
   𝓕 (scalarSchwartzConvolution k (∂_{v} phi)) := by
  simp only [scalarSchwartzConvolution, SchwartzMap.fourier_lineDerivOp_eq,
   SchwartzMap.fourier_convolution]
  ext x
  simp [SchwartzMap.pairing_apply_apply, SchwartzMap.smulLeftCLM_apply_apply hi,
   smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
 simpa using congrArg (fun f : 𝓢(Spatial, ℂ) => 𝓕⁻ f) hf

def distributionConvolution (k : 𝓢(Spatial, ℂ)) :
 𝓢'(Spatial, ComplexForm) →L[ℂ] 𝓢'(Spatial, ComplexForm) :=
 PointwiseConvergenceCLM.precomp ComplexForm (scalarSchwartzConvolution (reflectSchwartz k))

@[simp] theorem distributionConvolution_apply (k : 𝓢(Spatial, ℂ))
 (u : 𝓢'(Spatial, ComplexForm)) (phi : 𝓢(Spatial, ℂ)) :
 distributionConvolution k u phi = u (scalarSchwartzConvolution (reflectSchwartz k) phi) := rfl

theorem distributionConvolution_derivative (k : 𝓢(Spatial, ℂ))
 (u : 𝓢'(Spatial, ComplexForm)) (v : Spatial) :
 ∂_{v} (distributionConvolution k u) = distributionConvolution k (∂_{v} u) := by
 ext phi : 1
 simp only [TemperedDistribution.lineDerivOp_apply_apply, distributionConvolution_apply,
  scalarSchwartzConvolution_derivative_right, map_neg]

theorem scalarSchwartzConvolution_derivative_left (k phi : 𝓢(Spatial, ℂ)) (v : Spatial) :
 ∂_{v} (scalarSchwartzConvolution k phi) = scalarSchwartzConvolution (∂_{v} k) phi := by
 have hi : (fun x : Spatial => inner ℝ x v).HasTemperateGrowth :=
  ((innerSL ℝ).flip v).hasTemperateGrowth
 have hf : 𝓕 (∂_{v} (scalarSchwartzConvolution k phi)) =
   𝓕 (scalarSchwartzConvolution (∂_{v} k) phi) := by
  simp only [scalarSchwartzConvolution, SchwartzMap.fourier_lineDerivOp_eq,
   SchwartzMap.fourier_convolution]
  ext x
  simp [SchwartzMap.pairing_apply_apply, SchwartzMap.smulLeftCLM_apply_apply hi,
   smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
 simpa using congrArg (fun f : 𝓢(Spatial, ℂ) => 𝓕⁻ f) hf

theorem reflectSchwartz_derivative (k : 𝓢(Spatial, ℂ)) (v : Spatial) :
 ∂_{v} (reflectSchwartz k) = - reflectSchwartz (∂_{v} k) := by
 simp [reflectSchwartz, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
  LineDeriv.lineDerivOp_left_neg]

theorem distributionConvolution_kernel_derivative (k : 𝓢(Spatial, ℂ))
 (u : 𝓢'(Spatial, ComplexForm)) (v : Spatial) :
 distributionConvolution (∂_{v} k) u = ∂_{v} (distributionConvolution k u) := by
 rw [distributionConvolution_derivative]
 ext phi : 1
 simp only [distributionConvolution_apply, TemperedDistribution.lineDerivOp_apply_apply,
  scalarSchwartzConvolution_derivative_left, reflectSchwartz_derivative]
 simp [scalarSchwartzConvolution, map_neg]
end KnotHolonomy.Dots.Development.EuclideanDirac

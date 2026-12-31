import KnotHolonomy.Dots.Development.EuclideanDirac.KernelRescaling
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped SchwartzMap LineDeriv NNReal BoundedContinuousFunction
namespace KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2OneForm SpatialHessian

def schwartzMatrixLipschitzConstant
 (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)) : ℝ≥0 :=
 ‖(SchwartzMap.fderivCLM ℝ Spatial (ComplexForm →L[ℂ] ComplexForm) a).toBoundedContinuousFunction‖₊

theorem schwartzMatrix_lipschitz
 (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)) :
 LipschitzWith (schwartzMatrixLipschitzConstant a) a.toBoundedContinuousFunction := by
 apply lipschitzWith_of_nnnorm_fderiv_le a.differentiable
 intro x
 change ‖fderiv ℝ a x‖ ≤
  ‖(SchwartzMap.fderivCLM ℝ Spatial (ComplexForm →L[ℂ] ComplexForm) a).toBoundedContinuousFunction‖
 exact (SchwartzMap.fderivCLM ℝ Spatial (ComplexForm →L[ℂ] ComplexForm) a).toBoundedContinuousFunction.norm_coe_le_norm x

theorem schwartz_lineDeriv_compact (k : 𝓢(Spatial, ℂ))
 (hk : HasCompactSupport k) (v : Spatial) : HasCompactSupport (∂_{v} k : 𝓢(Spatial, ℂ)) :=
 hk.of_isClosed_subset (isClosed_tsupport _) (SchwartzMap.tsupport_lineDerivOp_subset v k)

def derivativeKernelSum (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (k : 𝓢(Spatial, ℂ)) (v : Spatial) (u : SpatialL2) : SpatialL2 :=
 differenceKernel a.toBoundedContinuousFunction (∂_{v} k) u +
 zerothKernel (∂_{v} a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)).toBoundedContinuousFunction k u

theorem scaled_derivativeKernelSum_bound
 (a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm))
 (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k) (ε : ℝ) (hε : 0 < ε)
 (v : Spatial) (u : SpatialL2) :
 ‖derivativeKernelSum a (rescaledSchwartz ε hε k hk) v u‖ ≤
 ((schwartzMatrixLipschitzConstant a : ℝ) * (∫ z : Spatial, ‖(∂_{v} k : 𝓢(Spatial, ℂ)) z‖ * ‖z‖) +
  (∫ z : Spatial, ‖k z‖) *
   ‖(∂_{v} a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)).toBoundedContinuousFunction‖) * ‖u‖ := by
 have hkε : HasCompactSupport (rescaledSchwartz ε hε k hk) := rescaledKernel_compact ε hε k hk
 have hm : (∫ z : Spatial, ‖rescaledSchwartz ε hε k hk z‖) = ∫ z : Spatial, ‖k z‖ :=
  rescaledKernel_norm_mass ε hε k
 calc
  ‖derivativeKernelSum a (rescaledSchwartz ε hε k hk) v u‖ ≤
   ‖differenceKernel a.toBoundedContinuousFunction (∂_{v} (rescaledSchwartz ε hε k hk)) u‖ +
   ‖zerothKernel (∂_{v} a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)).toBoundedContinuousFunction
    (rescaledSchwartz ε hε k hk) u‖ := norm_add_le _ _
  _ ≤ (schwartzMatrixLipschitzConstant a : ℝ) * ‖u‖ *
    (∫ z : Spatial, ‖(∂_{v} (rescaledSchwartz ε hε k hk) : 𝓢(Spatial, ℂ)) z‖ * ‖z‖) +
   (∫ z : Spatial, ‖rescaledSchwartz ε hε k hk z‖) *
    (‖(∂_{v} a : 𝓢(Spatial, ComplexForm →L[ℂ] ComplexForm)).toBoundedContinuousFunction‖ * ‖u‖) :=
   add_le_add (differenceKernel_bound _ _ (schwartzMatrix_lipschitz a) _
    (schwartz_lineDeriv_compact _ hkε v) u) (zerothKernel_bound _ _ hkε u)
  _ = _ := by rw [rescaledSchwartz_lineDeriv_moment, hm]; ring
end KnotHolonomy.Dots.Development.EuclideanDirac

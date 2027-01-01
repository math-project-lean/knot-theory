import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! The derivative of an actual smooth coordinate partial homeomorphism
is its actual continuous linear equivalence. No inverse-derivative input is
added to the original coordinate data. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.P002I02

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem originalPartialHomeomorphDerivative_leftInverse
    (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (x : E) (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E := by
  have hf := (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hg := (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have hc := hg.hasFDerivAt.comp x hf.hasFDerivAt
  have heq : (id : E → E) =ᶠ[𝓝 x] e.symm ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact (e.left_inv hy).symm
  exact (hc.congr_of_eventuallyEq heq).unique (hasFDerivAt_id x)

theorem originalPartialHomeomorphDerivative_rightInverse
    (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (x : E) (hx : x ∈ e.source) :
    (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ E := by
  simpa only [OpenPartialHomeomorph.symm_symm, e.left_inv hx] using
    originalPartialHomeomorphDerivative_leftInverse e.symm hi he (e x) (e.map_source hx)

def originalPartialHomeomorphDerivative
    (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (x : E) (hx : x ∈ e.source) : E ≃L[ℝ] E where
  toLinearMap := (fderiv ℝ e x).toLinearMap
  invFun := fderiv ℝ e.symm (e x)
  left_inv := by
    intro v
    exact congrArg (fun f : E →L[ℝ] E => f v)
      (originalPartialHomeomorphDerivative_leftInverse e he hi x hx)
  right_inv := by
    intro v
    exact congrArg (fun f : E →L[ℝ] E => f v)
      (originalPartialHomeomorphDerivative_rightInverse e he hi x hx)
  continuous_toFun := (fderiv ℝ e x).continuous
  continuous_invFun := (fderiv ℝ e.symm (e x)).continuous

theorem originalPartialHomeomorphDerivative_eq
    (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (x : E) (hx : x ∈ e.source) :
    (originalPartialHomeomorphDerivative e he hi x hx).toContinuousLinearMap =
      fderivWithin ℝ e e.source x := by
  rw [fderivWithin_of_isOpen e.open_source hx]
  rfl

#print axioms originalPartialHomeomorphDerivative
#print axioms originalPartialHomeomorphDerivative_eq

end KnotHolonomy.P002I02

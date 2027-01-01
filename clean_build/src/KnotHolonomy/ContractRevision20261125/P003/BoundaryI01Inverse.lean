import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Atlas
import KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Regular

/-!
The coordinate derivative of an actual retained inverse branch is the
inverse of the forward derivative at the corresponding source point.
Every statement is restricted to the actual inverse-branch domain.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Inverse
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open BoundaryI01Atlas

theorem inverseArrowAt_mapsTo_original {K : Representative} {n : ℕ}
    (a : ActualArrow K n) (x₀ : E3) (hx₀ : x₀ ∈ a.domain)
    {y : E3} (hy : y ∈ (inverseArrowAt a x₀ hx₀).domain) :
    (inverseArrowAt a x₀ hx₀).toFun y ∈ a.domain :=
  hy.1.2

theorem inverseArrowAt_rightInv {K : Representative} {n : ℕ}
    (a : ActualArrow K n) (x₀ : E3) (hx₀ : x₀ ∈ a.domain)
    {y : E3} (hy : y ∈ (inverseArrowAt a x₀ hx₀).domain) :
    a.toFun ((inverseArrowAt a x₀ hx₀).toFun y) = y :=
  (a.localDiffeomorph x₀ hx₀).localInverse_right_inv hy.1.1

theorem inverseArrowAt_derivative {K : Representative} {n : ℕ}
    (a : ActualArrow K n) (x₀ : E3) (hx₀ : x₀ ∈ a.domain)
    {y : E3} (hy : y ∈ (inverseArrowAt a x₀ hx₀).domain) :
    arrowDerivative a ((inverseArrowAt a x₀ hx₀).toFun y) =
      (arrowDerivative (inverseArrowAt a x₀ hx₀) y).symm := by
  let b := inverseArrowAt a x₀ hx₀
  have hb : b.toFun y ∈ a.domain := inverseArrowAt_mapsTo_original a x₀ hx₀ hy
  have ha : DifferentiableAt ℝ a.toFun (b.toFun y) :=
    (a.localDiffeomorph (b.toFun y) hb).contMDiffAt.contDiffAt.differentiableAt (by simp)
  have hd : DifferentiableAt ℝ b.toFun y :=
    (b.localDiffeomorph y hy).contMDiffAt.contDiffAt.differentiableAt (by simp)
  have he : a.toFun ∘ b.toFun =ᶠ[𝓝 y] (id : E3 → E3) := by
    filter_upwards [b.domain_open.mem_nhds hy] with z hz
    exact inverseArrowAt_rightInv a x₀ hx₀ hz
  have hc := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y ha hd, fderiv_id] at hc
  have hda := arrowDerivative_eq a (b.toFun y) hb
  rw [fderivWithin_of_isOpen a.domain_open hb] at hda
  have hdb := arrowDerivative_eq b y hy
  rw [fderivWithin_of_isOpen b.domain_open hy] at hdb
  rw [← hda, ← hdb] at hc
  apply ContinuousLinearEquiv.ext
  funext w
  have hw := congrArg (fun L : E3 →L[ℝ] E3 => L ((arrowDerivative b y).symm w)) hc
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply] using hw

end KnotHolonomy.ContractRevision20261125.P003.BoundaryI01Inverse

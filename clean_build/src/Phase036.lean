import AreaCurl036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


open Real
def acw (u v : Axis2) : ℝ := u 0 * v 1 - u 1 * v 0
def normTwo (u : Axis2) : ℝ := (u 0)^2 + (u 1)^2
def attenuation (t : ℝ) (u : Axis2) : ℝ := normTwo u / (t^2 + normTwo u)
def regularPhase (t : ℝ) (u v : Axis2) : ℝ := acw u v / (t^2 + normTwo u)
def phaseSlot (f : Axis2 → Axis2) (t : ℝ) (v x : Axis2) : ℝ :=
  regularPhase t (f x) (fderiv ℝ f x v)
def vortex (t : ℝ) (u : Axis2) : ℝ := 2 * t^2 / (t^2 + normTwo u)^2

theorem normTwo_sq (u : Axis2) : normTwo u = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [normTwo,Fin.sum_univ_two,Real.norm_eq_abs]

theorem normTwo_denom {t : ℝ} (ht : 0 < t) (u : Axis2) : 0 < t^2 + normTwo u := by
  unfold normTwo
  positivity

theorem acw_det_apply (D : Axis2 →L[ℝ] Axis2) (u v : Axis2) :
    acw (D u) (D v) = D.det * acw u v := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h (a : Fin 2 → Axis2) : e.det a = acw (a 0) (a 1) := by
    rw [Module.Basis.det_apply,Matrix.det_fin_two]
    simp only [Module.Basis.toMatrix_apply, e, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, acw]
    <;> ring
  have p := Module.Basis.det_comp e D.toLinearMap ![u,v]
  rw [h,h] at p
  exact p

theorem acw_det (D : Axis2 →L[ℝ] Axis2) :
    acw (D (axialBasis 0)) (D (axialBasis 1)) = D.det := by
  rw [acw_det_apply]
  simp [acw,axialBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]

#print axioms acw
#print axioms normTwo
#print axioms attenuation
#print axioms regularPhase
#print axioms phaseSlot
#print axioms vortex
#print axioms normTwo_sq
#print axioms normTwo_denom
#print axioms acw_det_apply
#print axioms acw_det
end Knot036.Chart
end

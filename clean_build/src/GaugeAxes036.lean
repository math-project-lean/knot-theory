import RetainedRotation036

noncomputable section

namespace Knot036.Chart

open Gaussian
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.Reentry983
open Geometry.GG33Coordinates
open KnotHolonomy.FullContracts20261013.ASDGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open private single_inner_read from RetainedRotation036
open private base_zero₂ base_zero₃ from AxisRotation036

private theorem gauge_coordinate (a : ℝ) (v : Plane) (i : Fin 4) :
    retained950NativeGauge a v i = if a < 0 ∧ i = 0 then -v i else v i := by
  by_cases h : a < 0
  · simp only [retained950NativeGauge, ContinuousLinearEquiv.trans_apply, axis953Frame,
      h, if_true, true_and] <;> rfl
  · simp only [retained950NativeGauge, ContinuousLinearEquiv.trans_apply, axis953Frame,
      h, if_false, false_and, ContinuousLinearEquiv.refl_apply] <;> rfl

private theorem normal_projection_read (v : Plane) :
    normalProjection v 0 = v 2 ∧ normalProjection v 1 = v 3 := by
  constructor <;>
    norm_num [normalProjection, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.basisFun_apply, single_inner_read, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.single_apply, smul_eq_mul]

theorem gauge_axis (a : ℝ) (x : Axis2) :
    normalProjection ((retained950NativeGauge a).symm (axisBase x)) = 0 := by
  let G := retained950NativeGauge a
  let v := G.symm (axisBase x)
  have hG : G v = axisBase x := G.apply_symm_apply (axisBase x)
  have h₂ : v 2 = 0 := by
    have he := congrArg (fun z : Plane => z 2) hG
    simpa [G, gauge_coordinate, base_zero₂] using he
  have h₃ : v 3 = 0 := by
    have he := congrArg (fun z : Plane => z 3) hG
    simpa [G, gauge_coordinate, base_zero₃] using he
  change normalProjection v = 0
  have h := normal_projection_read v
  apply PiLp.ext
  intro i
  change normalProjection v i = (0 : Axis2) i
  fin_cases i
  · exact h.1.trans h₂
  · exact h.2.trans h₃

private theorem coordinateBasis_unit (i : Fin 4) : coordinateBasis i = unit i := by
  simp only [coordinateBasis, unit, EuclideanSpace.basisFun_apply]

theorem gauge_basis_first (a : ℝ) :
    retained950NativeGauge a (coordinateBasis 0) = (if a < 0 then (-1 : ℝ) else 1) • unit 0 := by
  rw [coordinateBasis_unit]
  apply PiLp.ext
  intro i
  change retained950NativeGauge a (unit 0) i = ((if a < 0 then (-1 : ℝ) else 1) • unit 0) i
  by_cases ha : a < 0
  · fin_cases i <;> norm_num [gauge_coordinate, ha, unit, EuclideanSpace.single_apply, PiLp.smul_apply,
      smul_eq_mul]
  · simp [gauge_coordinate, ha]

theorem gauge_basis_second (a : ℝ) : retained950NativeGauge a (coordinateBasis 1) = unit 1 := by
  rw [coordinateBasis_unit]
  apply PiLp.ext
  intro i
  change retained950NativeGauge a (unit 1) i = unit 1 i
  fin_cases i <;> simp [gauge_coordinate, unit, EuclideanSpace.single_apply]

#print axioms Knot036.Chart.gauge_axis
#print axioms Knot036.Chart.gauge_basis_first
#print axioms Knot036.Chart.gauge_basis_second

end Knot036.Chart

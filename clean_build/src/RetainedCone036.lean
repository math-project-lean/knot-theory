import AxisBlocks036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Knot036.Chart

open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306 Geometry.GG02.Reentry983
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

open private gauge_coordinate normal_projection_read from GaugeAxes036
open private single_inner_read from RetainedRotation036
open private planeFirst_apply from AxialDet036

def coneModel (n : ℕ) (v : Plane) : Plane :=
  axisBase (planeFirst v) + axisNorm (coverMap n (planeLast v))

private theorem cone_tangential (v : Plane) : tangentialProjection v = axisBase (planeFirst v) := by
  apply PiLp.ext
  intro i
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
  · intro j
    change tangentialProjection v (Fin.castAdd 2 j) = join2 (planeFirst v) 0 (Fin.castAdd 2 j)
    rw [join2_left, planeFirst_apply]
    fin_cases j <;> norm_num [tangentialProjection, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.basisFun_apply, single_inner_read,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul] <;> rfl
  · intro j
    change tangentialProjection v (Fin.natAdd 2 j) = join2 (planeFirst v) 0 (Fin.natAdd 2 j)
    rw [join2_right, PiLp.zero_apply]
    fin_cases j <;> norm_num [tangentialProjection, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.basisFun_apply, single_inner_read,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul] <;> rfl

private theorem cone_normal_inclusion (u : Axis2) : normalInclusion u = axisNorm u := by
  apply PiLp.ext
  intro i
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
  · intro j
    change normalInclusion u (Fin.castAdd 2 j) = join2 0 u (Fin.castAdd 2 j)
    rw [join2_left, PiLp.zero_apply]
    fin_cases j <;> norm_num [normalInclusion, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.basisFun_apply, single_inner_read,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul] <;> rfl
  · intro j
    change normalInclusion u (Fin.natAdd 2 j) = join2 0 u (Fin.natAdd 2 j)
    rw [join2_right]
    fin_cases j <;> norm_num [normalInclusion, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.basisFun_apply, single_inner_read,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul] <;> rfl

private theorem cone_normal_projection (v : Plane) : normalProjection v = planeLast v := by
  apply PiLp.ext
  intro i
  change normalProjection v i = planeLast v i
  rw [planeLast_apply]
  fin_cases i
  · exact (normal_projection_read v).1
  · exact (normal_projection_read v).2

theorem retained_cone (n : ℕ) (v : Plane) : normalUniformizingCoordinates n v = coneModel n v := by
  unfold normalUniformizingCoordinates coneModel
  rw [cone_tangential, cone_normal_projection, cone_normal_inclusion]

theorem gauge_last (a : ℝ) (v : Plane) : planeLast ((retained950NativeGauge a).symm v) = planeLast v := by
  let G := retained950NativeGauge a
  have hG : G (G.symm v) = v := G.apply_symm_apply v
  apply PiLp.ext
  intro i
  change planeLast (G.symm v) i = planeLast v i
  simp only [planeLast_apply]
  fin_cases i
  · have h₂ := congrArg (fun z : Plane => z 2) hG
    change (retained950NativeGauge a) (G.symm v) 2 = v 2 at h₂
    rw [gauge_coordinate, if_neg (by simp : ¬ (a < 0 ∧ (2 : Fin 4) = 0))] at h₂
    exact h₂
  · have h₃ := congrArg (fun z : Plane => z 3) hG
    change (retained950NativeGauge a) (G.symm v) 3 = v 3 at h₃
    rw [gauge_coordinate, if_neg (by simp : ¬ (a < 0 ∧ (3 : Fin 4) = 0))] at h₃
    exact h₃

private theorem gauge_fixes_normal (a : ℝ) (u : Axis2) :
    retained950NativeGauge a (axisNorm u) = axisNorm u := by
  have hZero : axisNorm u 0 = 0 := by
    change join2 0 u (Fin.castAdd 2 (0 : Fin 2)) = 0
    exact join2_left 0 u 0
  apply PiLp.ext
  intro i
  change retained950NativeGauge a (axisNorm u) i = axisNorm u i
  rw [gauge_coordinate]
  by_cases h : a < 0 ∧ i = 0
  · rw [if_pos h, h.2, hZero, neg_zero]
  · rw [if_neg h]

theorem cone_gauge (n : ℕ) (a : ℝ) (v : Plane) :
    normalUniformizingCoordinates n ((retained950NativeGauge a).symm v) =
      (retained950NativeGauge a).symm (coneModel n v) := by
  let G := (retained950NativeGauge a).symm
  have hFix (u : Axis2) : G (axisNorm u) = axisNorm u := by
    apply (retained950NativeGauge a).injective
    change retained950NativeGauge a ((retained950NativeGauge a).symm (axisNorm u)) =
      retained950NativeGauge a (axisNorm u)
    rw [(retained950NativeGauge a).apply_symm_apply, gauge_fixes_normal]
  have hLast : planeLast (G v) = planeLast v := gauge_last a v
  have hSum := congrArg G (lastFirst_sum v)
  simp only [map_add, hFix] at hSum
  have hSum' := lastFirst_sum (G v)
  rw [hLast] at hSum'
  have hFirst : G (axisBase (planeFirst v)) = axisBase (planeFirst (G v)) :=
    add_right_cancel (hSum.trans hSum'.symm)
  rw [retained_cone]
  change coneModel n (G v) = G (coneModel n v)
  simp only [coneModel, map_add, hFirst, hFix, hLast]

#print axioms coneModel
#print axioms retained_cone
#print axioms gauge_last
#print axioms cone_gauge

end Knot036.Chart

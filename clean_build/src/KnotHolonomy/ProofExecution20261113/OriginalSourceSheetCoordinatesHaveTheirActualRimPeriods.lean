import KnotHolonomy.ProofExecution20261113.OriginalAffineCirclesHaveTheirExactAngularPeriods
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes (properSourceBoundaryCurve)
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
open KnotHolonomy.ProofExecution20261113.OriginalAffineCirclesHaveTheirExactAngularPeriods

namespace KnotHolonomy.ProofExecution20261113.OriginalSourceSheetCoordinatesHaveTheirActualRimPeriods

private theorem rim_period (p a : E2) (r : ℝ)
    (hr : 0 < r) (ha : ‖a‖ < 1) (hp : r < ‖p - a‖) (e : Bool) :
    let f := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm
      ((if e then circlePoint (Circle.exp t) else p + r • circlePoint (Circle.exp t)) - a)
    ContDiff ℝ ∞ f ∧ (∀ t, f t ≠ 0) ∧
    IntervalIntegrable (angularRate f) volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) = if e then 2 * Real.pi else 0 := by
  intro f
  let E := Complex.orthonormalBasisOneI.repr
  cases e with
  | false =>
    have hlt : r < ‖E.symm (p - a)‖ := by rwa [E.symm.norm_map]
    have eq : f = fun t => E.symm (p - a) + r • (Circle.exp t : ℂ) := by
      funext t
      change E.symm (p + r • E (Circle.exp t : ℂ) - a) = _
      rw [add_sub_right_comm, map_add, map_smul, E.symm_apply_apply]
    rw [eq]
    simpa only [Bool.false_eq_true,ite_false,ite_eq_right (not_lt.mpr hlt.le)] using
      the_actual_affine_circle_has_its_exact_angular_period (E.symm (p - a)) r hr hlt.ne'
  | true =>
    have hlt : ‖-E.symm a‖ < 1 := by rwa [norm_neg,E.symm.norm_map]
    have eq : f = fun t => -E.symm a + (1 : ℝ) • (Circle.exp t : ℂ) := by
      funext t
      change E.symm (E (Circle.exp t : ℂ) - a) = _
      rw [map_sub,E.symm_apply_apply,one_smul,sub_eq_add_neg,add_comm]
    rw [eq]
    simpa only [ite_true,ite_eq_left hlt] using
      the_actual_affine_circle_has_its_exact_angular_period (-E.symm a) 1 one_pos hlt.ne

theorem the_actual_source_sheet_coordinates_have_their_rim_periods :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b e : Bool),
    let f := fun t : ℝ => sourceSheetComplexChart d y b (properSourceBoundaryCurve d e t)
    ContDiff ℝ ∞ f ∧ (∀ t, f t ≠ 0) ∧
    IntervalIntegrable (angularRate f) volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) = if e then 2 * Real.pi else 0 := by
  intro K d y b e
  let s := disjointDoublePointSites d y
  let a := siteSheetCenter s b
  let g := punctureGeometry d
  have hin : a ∈ interiorD2 := by
    cases b
    · exact s.first_mem
    · exact s.second_mem
  have hmap : d.map a = y.val := by
    cases b
    · exact s.first_image
    · exact s.second_image
  have houter : ‖a‖ < 1 := by
    simpa only [dist_zero_right] using Metric.mem_ball.mp hin
  have hinner : g.radius < ‖g.center - a‖ := by
    by_contra! h
    have ha : a ∈ Metric.closedBall g.center g.radius := by
      rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
      exact h
    exact g.clean a ha (by rw [hmap]; exact y.property)
  cases e
  · exact rim_period g.center a g.radius g.radius_pos houter hinner false
  · exact rim_period g.center a g.radius g.radius_pos houter hinner true

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b e : Bool),
    let f := fun t : ℝ => sourceSheetComplexChart d y b (properSourceBoundaryCurve d e t)
    ContDiff ℝ ∞ f ∧ (∀ t, f t ≠ 0) ∧
    IntervalIntegrable (angularRate f) volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) = if e then 2 * Real.pi else 0 := the_actual_source_sheet_coordinates_have_their_rim_periods

end KnotHolonomy.ProofExecution20261113.OriginalSourceSheetCoordinatesHaveTheirActualRimPeriods

import KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedBoundaryMaps

/-!
# Actual transverse derivatives at both boundary components

The functions are actual defining functions for the shell sides. Nonzero radial
pullback derivatives are proved from the literal collar and the actual inverse
chart, not inferred from boundary-set preservation alone.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

def outerBoundaryLevel (y : E4) : ℝ := 1 - ‖y‖ ^ 2

def innerBoundaryLevel (d : ImmersedDisk K) (y : E4) : ℝ :=
  ‖(punctureGeometry d).chart.symm y‖ ^ 2 - (punctureGeometry d).radius ^ 2

theorem outerBoundaryLevel_smooth : ContDiff ℝ ∞ outerBoundaryLevel :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

theorem innerBoundaryLevel_smoothOn (d : ImmersedDisk K) :
    ContDiffOn ℝ ∞ (innerBoundaryLevel d) (punctureGeometry d).chart.target :=
  ((punctureGeometry d).smooth_symm.norm_sq (𝕜 := ℝ)).sub contDiffOn_const

/-- The outward knot collar has a genuine nonzero inward defining-function derivative. -/
theorem outer_collar_transverse (d : ImmersedDisk K) (z : Circle) :
    HasDerivAt (fun t : ℝ => outerBoundaryLevel (d.map ((1 - t) • circlePoint z))) 2 0 := by
  let f : ℝ → ℝ := fun t => outerBoundaryLevel (d.map ((1 - t) • circlePoint z))
  have hfc : ContDiff ℝ ∞ f := by
    apply outerBoundaryLevel_smooth.comp
    apply d.smooth.comp
    fun_prop
  have hpoly : HasDerivAt (fun t : ℝ => 1 - (1 - t) ^ 2) 2 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 2).const_sub 1 using 1 <;> norm_num
  have hEq : ∀ t ∈ Icc 0 d.collarWidth, f t = 1 - (1 - t) ^ 2 := by
    intro t ht
    have hrange : 1 - t ∈ Icc (1 - d.collarWidth) 1 := by constructor <;> linarith [ht.1, ht.2]
    dsimp [f, outerBoundaryLevel]
    rw [d.collar_eq (1 - t) hrange z, norm_smul, ambientKnot_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hwithin : HasDerivWithinAt f 2 (Icc 0 d.collarWidth) 0 :=
    hpoly.hasDerivWithinAt.congr_of_mem hEq ⟨le_rfl, d.collarWidth_pos.le⟩
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 d.collarWidth) 0 :=
    uniqueDiffOn_Icc d.collarWidth_pos 0 ⟨le_rfl, d.collarWidth_pos.le⟩
  have hderiv : deriv f 0 = 2 := by
    rw [← (hfc.differentiable (by simp) 0).derivWithin huniq]
    exact hwithin.derivWithin huniq
  exact hderiv ▸ (hfc.differentiable (by simp) 0).hasDerivAt

/-- The inner defining function has the genuine positive radial pullback derivative 2r. -/
theorem inner_collar_transverse (d : ImmersedDisk K) (z : Circle) :
    HasDerivAt (fun t : ℝ => innerBoundaryLevel d
      (d.map (innerSource (punctureGeometry d).center ((punctureGeometry d).radius + t) z)))
      (2 * (punctureGeometry d).radius) 0 := by
  let g := punctureGeometry d
  let v : ℝ → E4 := fun t => sourcePlane ((g.radius + t) • circlePoint z)
  have hvcont : Continuous v := by unfold v; fun_prop
  have hv0 : v 0 ∈ g.chart.source := by
    apply g.chart_ball
    change dist (sourcePlane ((g.radius + 0) • circlePoint z)) 0 ≤ g.radius
    rw [dist_zero_right, sourcePlane_norm, norm_smul, circlePoint_norm, mul_one,
      add_zero, Real.norm_eq_abs, abs_of_pos g.radius_pos]
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), v t ∈ g.chart.source :=
    hvcont.continuousAt.preimage_mem_nhds (g.chart.open_source.mem_nhds hv0)
  have hEq : (fun t : ℝ => innerBoundaryLevel d (d.map (innerSource g.center (g.radius + t) z)))
      =ᶠ[𝓝 0] (fun t : ℝ => (g.radius + t) ^ 2 - g.radius ^ 2) := by
    filter_upwards [hnear] with t ht
    have hinv := g.chart.left_inv ht
    have heq : g.chart (v t) = d.map (innerSource g.center (g.radius + t) z) := g.plane _
    rw [heq] at hinv
    change ‖g.chart.symm (d.map (innerSource g.center (g.radius + t) z))‖ ^ 2 - g.radius ^ 2 = _
    rw [hinv]
    change ‖sourcePlane ((g.radius + t) • circlePoint z)‖ ^ 2 - g.radius ^ 2 = _
    rw [sourcePlane_norm, norm_smul, circlePoint_norm, mul_one, Real.norm_eq_abs, sq_abs]
  have hpoly : HasDerivAt (fun t : ℝ => (g.radius + t) ^ 2 - g.radius ^ 2) (2 * g.radius) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_add g.radius).pow 2).sub_const (g.radius ^ 2) using 1 <;> simp
  exact hpoly.congr_of_eventuallyEq hEq

theorem inner_collar_transverse_ne_zero (d : ImmersedDisk K) : 2 * (punctureGeometry d).radius ≠ 0 :=
  ne_of_gt (mul_pos (by norm_num) (punctureGeometry d).radius_pos)

end KnotHolonomy.Dots.Development.ImmersedCobordism

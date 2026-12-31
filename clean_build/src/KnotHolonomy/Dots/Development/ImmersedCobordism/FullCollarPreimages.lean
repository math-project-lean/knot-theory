import KnotHolonomy.Dots.Development.ImmersedCobordism.CollarSmoothExtensions

/-!
# Full preimages of ambient collar neighborhoods

Commuting collar squares alone would not exclude additional interior sheets.
The outer proof uses the actual compact-core image separation in the selected
width. The inner proof uses the actual all-sheet isolation of the ambient chart.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- On the supplied literal radial collar, the actual image norm equals the source norm. -/
theorem map_norm_eq_on_literal_collar (d : ImmersedDisk K) {q : E2}
    (hq : ‖q‖ ∈ Icc (1 - d.collarWidth) 1) : ‖d.map q‖ = ‖q‖ := by
  have hn : 0 < ‖q‖ := by linarith [hq.1, d.collarWidth_lt_one]
  have hu : ‖‖q‖⁻¹ • q‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
  obtain ⟨z, hz⟩ := exists_circlePoint_of_norm_eq_one _ hu
  have he : ‖q‖ • circlePoint z = q := by
    rw [hz, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hm := d.collar_eq ‖q‖ hq z
  rw [he] at hm
  rw [hm, norm_smul, ambientKnot_norm, mul_one, Real.norm_eq_abs, abs_of_pos hn]

/-- No extra sheet of the disk enters the ambient outer collar neighborhood. -/
theorem puncturedMap_outer_collar_preimage (d : ImmersedDisk K) :
    puncturedMap d ⁻¹' outerShellNeighborhood d = outerSourceNeighborhood d := by
  ext x
  constructor
  · intro hy
    have hy' : 1 - uniformCollarWidth d < ‖d.map x‖ := hy
    have hcore : (x : E2) ∉ Metric.closedBall (0 : E2) (1 - d.collarWidth / 2) := by
      intro hx
      have hh := (uniformCollarWidth_properties d).2.2.2.2.2.2 x hx
      exact (not_lt_of_ge hy'.le) hh
    have hn : 1 - d.collarWidth / 2 < ‖(x : E2)‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hcore
    have hu : ‖(x : E2)‖ ≤ 1 := by simpa [closedD2, Metric.mem_closedBall, dist_zero_right] using x.property.1
    have heq := map_norm_eq_on_literal_collar d ⟨by linarith [d.collarWidth_pos], hu⟩
    change 1 - uniformCollarWidth d < ‖(x : E2)‖
    rwa [heq] at hy'
  · intro hx
    rw [← range_outerSourceCollar] at hx
    obtain ⟨w, rfl⟩ := hx
    change puncturedMap d (outerSourceCollar d w) ∈ outerShellNeighborhood d
    rw [puncturedMap_outer_collar]
    exact (outerShellCollarHomeomorph d (K w.1, w.2)).property

/-- All-sheet isolation makes the entire inner collar preimage exactly the
actual inner source collar neighborhood. -/
theorem puncturedMap_inner_collar_preimage (d : ImmersedDisk K) :
    puncturedMap d ⁻¹' innerShellNeighborhood d = innerSourceNeighborhood d := by
  ext x
  constructor
  · intro hy
    have hyt : d.map x ∈ (punctureGeometry d).chart.target := hy.1
    have hh := ((punctureGeometry d).isolation x x.property.1 hyt).2
    have hb : ‖(punctureGeometry d).chart.symm (d.map x)‖ <
        (punctureGeometry d).radius + uniformCollarWidth d := hy.2
    rw [hh, sourcePlane_norm] at hb
    change dist (x : E2) (punctureGeometry d).center < _
    rwa [dist_eq_norm]
  · intro hx
    rw [← range_innerSourceCollar] at hx
    obtain ⟨w, rfl⟩ := hx
    change puncturedMap d (innerSourceCollar d w) ∈ innerShellNeighborhood d
    rw [puncturedMap_inner_collar]
    exact (innerShellCollarHomeomorph d (unknotRepresentative w.1, w.2)).property

end KnotHolonomy.Dots.Development.ImmersedCobordism

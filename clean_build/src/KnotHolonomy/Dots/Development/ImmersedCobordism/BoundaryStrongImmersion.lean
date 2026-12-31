import KnotHolonomy.Dots.Development.ImmersedCobordism.OuterNeatCoordinates
import KnotHolonomy.Dots.Development.ImmersedCobordism.InnerNeatCoordinates

/-! # Strong actual immersion at both boundary circles -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The concrete puncture atlases accept any proved pair of actual normal-form parameterizations. -/
theorem puncturedMap_isImmersionAt_of_parameterizations (d : ImmersedDisk K) (x : PuncturedSource d)
    (e₂ : OpenPartialHomeomorph E2 E2) (e₄ : OpenPartialHomeomorph E4 E4)
    (h₂ : ContDiffOn ℝ ∞ e₂ e₂.source) (hi₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target)
    (h₄ : ContDiffOn ℝ ∞ e₄ e₄.source) (hi₄ : ContDiffOn ℝ ∞ e₄.symm e₄.target)
    (hcut₂ : ∀ u ∈ e₂.source, e₂ u ∈ PuncturedSource d ↔ 0 ≤ u 0)
    (hcut₄ : ∀ v ∈ e₄.source, e₄ v ∈ PuncturedSpace d ↔ 0 ≤ v 0)
    (hx : (x : E2) ∈ e₂.target)
    (hpx : sourcePlane (e₂.symm x) ∈ e₄.source)
    (hplane : ∀ q : PuncturedSource d, (q : E2) ∈ e₂.target →
      e₄ (sourcePlane (e₂.symm q)) = d.map q) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (puncturedMap d) x := by
  let g := punctureGeometry d
  exact isImmersionAt_of_halfspace_parameterizations
    (annulusCharts g.center g.radius_pos g.source_ball)
    (annulusCharts_cover g.center g.radius_pos g.source_ball)
    (shellCharts g.chart g.smooth g.smooth_symm g.radius_pos g.chart_ball g.target)
    (shellCharts_cover g.chart g.smooth g.smooth_symm g.radius_pos g.chart_ball g.target)
    (puncturedMap d) x (puncturedMap_smooth d).continuous.continuousAt
    e₂ e₄ h₂ hi₂ h₄ hi₄ hcut₂ hcut₄ hx hpx hplane

/-- The actual outer collar supplies the full half-space immersion normal form. -/
theorem puncturedMap_isImmersionAt_outer (d : ImmersedDisk K) (z : Circle) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (puncturedMap d) (outerSourceCircle d z) := by
  obtain ⟨e₂, e₄, he₂, _, h0₂, h0₄, h₂, hi₂, h₄, hi₄, hcut₂, hcut₄, hplane⟩ :=
    exists_outer_neat_coordinates d z
  have hbase : e₂ 0 = (outerSourceCircle d z : E2) := by
    rw [he₂, radialSource_zero]
    simp [outerSourceCircle]
  have hx : (outerSourceCircle d z : E2) ∈ e₂.target := hbase ▸ e₂.map_source h0₂
  have hpx : sourcePlane (e₂.symm (outerSourceCircle d z)) ∈ e₄.source := by
    rw [← hbase, e₂.left_inv h0₂, map_zero]
    exact h0₄
  apply puncturedMap_isImmersionAt_of_parameterizations d (outerSourceCircle d z)
    e₂ e₄ h₂ hi₂ h₄ hi₄ hcut₂ hcut₄ hx hpx
  intro q hq
  have hu := e₂.map_target hq
  have hpos : 0 ≤ e₂.symm q 0 := (hcut₂ _ hu).mp (by rw [e₂.right_inv hq]; exact q.property)
  have hh := hplane (e₂.symm q) hu hpos
  rw [e₂.right_inv hq] at hh
  exact hh.symm

/-- The actual inner coordinate-ball collar supplies the full half-space immersion normal form. -/
theorem puncturedMap_isImmersionAt_inner (d : ImmersedDisk K) (z : Circle) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (puncturedMap d) (innerSourceCircle d z) := by
  obtain ⟨e₂, e₄, he₂, _, h0₂, h0₄, h₂, hi₂, h₄, hi₄, hcut₂, hcut₄, hplane⟩ :=
    exists_inner_neat_coordinates d z
  have hbase : e₂ 0 = (innerSourceCircle d z : E2) := by
    rw [he₂, radialSource_zero]
    rfl
  have hx : (innerSourceCircle d z : E2) ∈ e₂.target := hbase ▸ e₂.map_source h0₂
  have hpx : sourcePlane (e₂.symm (innerSourceCircle d z)) ∈ e₄.source := by
    rw [← hbase, e₂.left_inv h0₂, map_zero]
    exact h0₄
  apply puncturedMap_isImmersionAt_of_parameterizations d (innerSourceCircle d z)
    e₂ e₄ h₂ hi₂ h₄ hi₄ hcut₂ hcut₄ hx hpx
  intro q hq
  have hh := hplane (e₂.symm q)
  rw [e₂.right_inv hq] at hh
  exact hh.symm

end KnotHolonomy.Dots.Development.ImmersedCobordism

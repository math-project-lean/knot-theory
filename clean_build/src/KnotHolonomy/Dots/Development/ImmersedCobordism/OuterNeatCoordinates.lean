import KnotHolonomy.Dots.Development.ImmersedCobordism.RadialInverseCharts
import KnotHolonomy.Dots.Development.ImmersedCobordism.NeatParameterBridge

/-! # Actual outer-end half-space normal-form parameterizations -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The literal outer source circle is disjoint from the closed removed source disk. -/
theorem outerCircle_not_mem_closedHole (d : ImmersedDisk K) (z : Circle) :
    circlePoint z ∉ Metric.closedBall (punctureGeometry d).center (punctureGeometry d).radius := by
  intro h
  have hh := (punctureGeometry d).source_ball h
  have : ‖circlePoint z‖ < 1 := by simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hh
  simp at this

/-- Genuine source and ambient inverse-function parameterizations at every outer
end point. Their cuts are the literal punctured source and ambient shell; the
retained half-plane identity follows from the supplied disk's actual collar. -/
theorem exists_outer_neat_coordinates (d : ImmersedDisk K) (z : Circle) :
    ∃ (e₂ : OpenPartialHomeomorph E2 E2) (e₄ : OpenPartialHomeomorph E4 E4),
      (∀ u, e₂ u = radialSource 0 z 1 (-1) u) ∧
      (∀ v, e₄ v = radialAmbient K z 1 (-1) v) ∧
      (0 : E2) ∈ e₂.source ∧ (0 : E4) ∈ e₄.source ∧
      ContDiffOn ℝ ∞ e₂ e₂.source ∧ ContDiffOn ℝ ∞ e₂.symm e₂.target ∧
      ContDiffOn ℝ ∞ e₄ e₄.source ∧ ContDiffOn ℝ ∞ e₄.symm e₄.target ∧
      (∀ u ∈ e₂.source, e₂ u ∈ PuncturedSource d ↔ 0 ≤ u 0) ∧
      (∀ v ∈ e₄.source, e₄ v ∈ PuncturedSpace d ↔ 0 ≤ v 0) ∧
      (∀ u ∈ e₂.source, 0 ≤ u 0 → d.map (e₂ u) = e₄ (sourcePlane u)) := by
  let g := punctureGeometry d
  obtain ⟨a, ha, ha0, has, hai⟩ := exists_radial_source_chart 0 z one_ne_zero (by norm_num : (-1 : ℝ) ≠ 0)
  obtain ⟨b, hb, hb0, hbs, hbi⟩ := exists_radial_ambient_chart K z one_ne_zero (by norm_num : (-1 : ℝ) ≠ 0)
  let U₂ : Set E2 := {u | 0 < 1 - u 0 ∧ u 0 < d.collarWidth} ∩
    radialSource 0 z 1 (-1) ⁻¹' (Metric.closedBall g.center g.radius)ᶜ
  have hU₂ : IsOpen U₂ := by
    have hc : Continuous (fun u : E2 => u 0) := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : E2 →L[ℝ] ℝ).continuous
    refine ((isOpen_lt continuous_const (continuous_const.sub hc)).inter
      (isOpen_lt hc continuous_const)).inter ?_
    exact Metric.isClosed_closedBall.isOpen_compl.preimage (radialSource_contDiff 0 z 1 (-1)).continuous
  have h0₂ : (0 : E2) ∈ U₂ := by
    refine ⟨⟨by simp, by simpa using d.collarWidth_pos⟩, ?_⟩
    simpa [U₂, g] using outerCircle_not_mem_closedHole d z
  let U₄ : Set E4 := {v | 0 < 1 - v 0} ∩
    radialAmbient K z 1 (-1) ⁻¹' outerBoundaryNeighborhood d
  have hU₄ : IsOpen U₄ := by
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      ((outerBoundaryNeighborhood_isOpen d).preimage (radialAmbient_contDiff K z 1 (-1)).continuous)
  have h0₄ : (0 : E4) ∈ U₄ := by
    refine ⟨by simp, ?_⟩
    change radialAmbient K z 1 (-1) 0 ∈ outerBoundaryNeighborhood d
    rw [radialAmbient_zero, one_smul]
    exact outerSphere_mem_neighborhood d (K z)
  let e₂ := a.restrOpen U₂ hU₂
  let e₄ := b.restrOpen U₄ hU₄
  have he₂ : ∀ u, e₂ u = radialSource 0 z 1 (-1) u := ha
  have he₄ : ∀ v, e₄ v = radialAmbient K z 1 (-1) v := hb
  refine ⟨e₂, e₄, he₂, he₄, ⟨ha0, h0₂⟩, ⟨hb0, h0₄⟩,
    has.mono inter_subset_left, hai.mono inter_subset_left,
    hbs.mono inter_subset_left, hbi.mono inter_subset_left, ?_, ?_, ?_⟩
  · intro u hu
    have hn : dist (e₂ u) 0 = 1 - u 0 := by
      rw [he₂, radialSource_dist]
      have hp : 0 < 1 + (-1) * u 0 := by linarith [hu.2.1.1]
      rw [abs_of_pos hp]
      ring
    have hhole : e₂ u ∉ Metric.ball g.center g.radius := by
      intro hh
      exact hu.2.2 (by rw [← he₂]; exact Metric.ball_subset_closedBall hh)
    change (dist (e₂ u) 0 ≤ 1 ∧ e₂ u ∉ Metric.ball g.center g.radius) ↔ 0 ≤ u 0
    rw [hn]
    constructor
    · intro h
      linarith [h.1]
    · intro h
      exact ⟨by linarith, hhole⟩
  · intro v hv
    have hpositive : 0 < 1 - v 0 := hv.2.1
    have hn : ‖e₄ v‖ = 1 - v 0 := by
      rw [he₄, radialAmbient_norm]
      have hp : 0 < 1 + (-1) * v 0 := by linarith [hpositive]
      rw [abs_of_pos hp]
      ring
    have hmem : e₄ v ∈ outerBoundaryNeighborhood d := by rw [he₄]; exact hv.2.2
    rw [outerBoundaryLevel_cut d hmem, outerBoundaryLevel, hn]
    constructor <;> intro h <;> nlinarith [hpositive]
  · intro u hu hpos
    rw [he₂, he₄, radialAmbient_sourcePlane]
    have hr : 1 + (-1) * u 0 ∈ Icc (1 - d.collarWidth) 1 :=
      ⟨by linarith [hu.2.1.2], by linarith⟩
    simpa only [radialSource, zero_add, KnotHolonomy.Family.KnotNormalFrame.ambientPosition, ambientKnot] using! d.collar_eq _ hr (z * Circle.exp (u 1))

end KnotHolonomy.Dots.Development.ImmersedCobordism

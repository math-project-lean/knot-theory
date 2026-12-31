import KnotHolonomy.Dots.Development.ImmersedCobordism.InteriorStrongImmersion

/-!
# A genuine proper half-space immersion of the literal punctured disk

The strong local normal form is constructed at all source points, with the same
actual Euclidean normal complement. Boundary behavior and transverse retained
collars are the previously proved literal map facts. No global product, blow-up,
energy, or gauge-theoretic certificate is inferred.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- Every point has a proved actual half-space immersion normal form, with the
fixed standard Euclidean two-plane as complement. -/
theorem puncturedMap_isImmersionOfComplement (d : ImmersedDisk K) :
    IsImmersionOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (puncturedMap d) := by
  intro x
  by_cases hx : (x : E2) ∈ interior (PuncturedSource d)
  · exact puncturedMap_isImmersionAt_interior d x hx
  have hfront : (x : E2) ∈ frontier (PuncturedSource d) := ⟨subset_closure x.property, hx⟩
  rw [frontier_puncturedDomain (punctureGeometry d).radius_pos (punctureGeometry d).source_ball] at hfront
  rcases hfront with hout | hin
  · obtain ⟨z, hz⟩ := exists_circlePoint_of_norm_eq_one (x : E2)
      (by simpa [Metric.mem_sphere, dist_zero_right] using hout)
    have heq : x = outerSourceCircle d z := Subtype.ext hz.symm
    rw [heq]
    exact puncturedMap_isImmersionAt_outer d z
  · have hrange : (x : E2) ∈ range (innerSource (punctureGeometry d).center (punctureGeometry d).radius) := by
      rwa [range_innerSource (punctureGeometry d).center (punctureGeometry d).radius_pos]
    obtain ⟨z, hz⟩ := hrange
    have heq : x = innerSourceCircle d z := Subtype.ext hz.symm
    rw [heq]
    exact puncturedMap_isImmersionAt_inner d z

/-- Mathlib's strong smooth immersion, proved by actual local normal-form charts. -/
theorem puncturedMap_isImmersion (d : ImmersedDisk K) :
    IsImmersion (𝓡∂ 2) (𝓡∂ 4) ∞ (puncturedMap d) :=
  (puncturedMap_isImmersionOfComplement d).isImmersion

/-- The concrete neatness properties of the actual proper strong immersion:
exact intrinsic boundary preimage and nonzero retained-side transverse derivatives.
This is a conjunction of proved properties, not an assumed abstract certificate. -/
theorem actual_punctured_strong_neat_immersion (d : ImmersedDisk K) :
    IsImmersionOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (puncturedMap d) ∧
    IsProperMap (puncturedMap d) ∧
    puncturedMap d ⁻¹' (𝓡∂ 4).boundary (PuncturedSpace d) = (𝓡∂ 2).boundary (PuncturedSource d) ∧
    (∀ z : Circle, HasDerivAt (fun t : ℝ => outerBoundaryLevel (d.map ((1 - t) • circlePoint z))) 2 0) ∧
    (∀ z : Circle, HasDerivAt (fun t : ℝ => innerBoundaryLevel d
      (d.map (innerSource (punctureGeometry d).center ((punctureGeometry d).radius + t) z)))
      (2 * (punctureGeometry d).radius) 0) ∧
    2 * (punctureGeometry d).radius ≠ 0 :=
  ⟨puncturedMap_isImmersionOfComplement d, puncturedMap_isProperMap d,
    puncturedMap_boundary_preimage d, outer_collar_transverse d, inner_collar_transverse d,
    inner_collar_transverse_ne_zero d⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism

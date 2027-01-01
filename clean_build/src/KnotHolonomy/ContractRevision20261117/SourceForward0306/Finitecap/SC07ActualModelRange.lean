import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeCarrier
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07

open KnotHolonomy.Dots.SharedGeometry

theorem actualHalfspace_range :
    range (𝓡∂ 4) = {z : E4 | 0 ≤ (EuclideanSpace.proj (0 : Fin 4)) z} := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact q.property
  · intro hz
    exact ⟨⟨z,hz⟩,rfl⟩

theorem actualHalfspace_range_closed : IsClosed (range (𝓡∂ 4)) := by
  rw [actualHalfspace_range]
  exact isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous

theorem actualHalfspace_range_convex : Convex ℝ (range (𝓡∂ 4)) := by
  rw [actualHalfspace_range]
  exact convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin 4)).toLinearMap.isLinear 0

theorem actualEuclidean_range_closed : IsClosed (range 𝓘(ℝ,E4)) := by simp
theorem actualEuclidean_range_convex : Convex ℝ (range 𝓘(ℝ,E4)) := by simpa using (convex_univ : Convex ℝ (univ : Set E4))

#print axioms actualHalfspace_range_convex
#print axioms actualHalfspace_range_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07

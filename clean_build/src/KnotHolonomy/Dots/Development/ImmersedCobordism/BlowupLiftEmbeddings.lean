import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupExceptionalSphere

/-! # Genuine closed topological embeddings of the actual local lifts -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

/-- Projection to the actual sphere is a continuous left inverse of its zero section. -/
theorem exceptionalPoint_isClosedEmbedding : Topology.IsClosedEmbedding exceptionalPoint := by
  have h : Function.LeftInverse localBlowupSphere exceptionalPoint := fun _ => rfl
  exact h.isClosedEmbedding localBlowupSphere_continuous exceptionalPoint_continuous

/-- The first actual smooth lifted axis is a closed embedding, using its genuine
continuous left inverse rather than a compact-source argument on all of C. -/
theorem firstAxisLift_isClosedEmbedding : Topology.IsClosedEmbedding firstAxisLift := by
  have h : Function.LeftInverse (fun x => (localBlowdown x).1) firstAxisLift := by
    intro u
    simp
  exact h.isClosedEmbedding (continuous_fst.comp localBlowdown_continuous) firstAxisLift_smooth.continuous

theorem secondAxisLift_isClosedEmbedding : Topology.IsClosedEmbedding secondAxisLift := by
  have h : Function.LeftInverse (fun x => (localBlowdown x).2) secondAxisLift := by
    intro u
    simp
  exact h.isClosedEmbedding (continuous_snd.comp localBlowdown_continuous) secondAxisLift_smooth.continuous

end KnotHolonomy.Dots.Development.ImmersedCobordism

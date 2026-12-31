import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperTransformSheetImmersion
import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperTransformExteriorImmersion

/-! # The actual globally neat proper smooth embedding on the unchanged source -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- Every point has a genuine normal-form chart with the fixed E2 complement. -/
theorem globalProperTransform_isImmersionOfComplement (d : ImmersedDisk K) :
    IsImmersionOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (globalProperTransform d) := by
  intro p
  rcases properTransform_source_cover d p with hp | ⟨a, ha⟩
  · exact globalProperTransform_isImmersionAt_exterior d p hp
  · exact globalProperTransform_isImmersionAt_sheet d a ⟨p, ha⟩

theorem globalProperTransform_isImmersion (d : ImmersedDisk K) :
    IsImmersion (𝓡∂ 2) (𝓡∂ 4) ∞ (globalProperTransform d) :=
  (globalProperTransform_isImmersionOfComplement d).isImmersion

/-- Mathlib's genuine smooth-embedding predicate, now with actual normal forms proved. -/
theorem globalProperTransform_isSmoothEmbedding (d : ImmersedDisk K) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ (globalProperTransform d) :=
  ⟨globalProperTransform_isImmersion d, (globalProperTransform_isClosedEmbedding d).isEmbedding⟩

/-- The actual geometric conjunction: proper smooth embedding, exact boundary and unchanged old collars. -/
theorem actual_global_neat_proper_embedding (d : ImmersedDisk K) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ (globalProperTransform d) ∧
      IsProperMap (globalProperTransform d) ∧
      globalProperTransform d ⁻¹' (𝓡∂ 4).boundary (GlobalBlowup d) = (𝓡∂ 2).boundary (PuncturedSource d) ∧
      (∀ w : Circle × CollarTime (globalCollarWidth d),
        globalProperTransform d (restrictedOuterSourceCollar d w) = globalOuterCollar d (K w.1, w.2)) ∧
      (∀ w : Circle × CollarTime (globalCollarWidth d),
        globalProperTransform d (restrictedInnerSourceCollar d w) =
          globalInnerCollar d (unknotRepresentative w.1, w.2)) :=
  ⟨globalProperTransform_isSmoothEmbedding d, globalProperTransform_isProperMap d,
    globalProperTransform_boundary_preimage d, globalProperTransform_outer_collar d,
    globalProperTransform_inner_collar d⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism

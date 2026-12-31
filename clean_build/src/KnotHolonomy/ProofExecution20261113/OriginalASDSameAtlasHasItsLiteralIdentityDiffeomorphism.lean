import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
import Mathlib.Geometry.Manifold.Diffeomorph

noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism

universe u

/-- On an overlap, the identity in a chart common to the two atlases is
represented by the chart composed with its own inverse. -/
private theorem smooth_identity_of_same_atlas
    {M : Type u} [TopologicalSpace M] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : ChartedSpace E M)
    (hA : letI := A; IsManifold 𝓘(ℝ,E) ∞ M)
    (hB : letI := B; IsManifold 𝓘(ℝ,E) ∞ M)
    (hAtlas : B.atlas = A.atlas) :
    @ContMDiff ℝ _ E _ _ E _ 𝓘(ℝ,E) M _ A E _ _ E _ 𝓘(ℝ,E) M _ B ∞ id := by
  intro x
  let c := @chartAt E _ M _ A x
  have hx : x ∈ c.source := by
    let _ := A
    exact mem_chart_source E x
  have hSrc : letI := A; c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M := by
    let _ := A
    let _ := hA
    exact IsManifold.chart_mem_maximalAtlas x
  have hDst : letI := B; c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M := by
    let _ := B
    let _ := hB
    apply IsManifold.subset_maximalAtlas
    change c ∈ B.atlas
    rw [hAtlas]
    let _ := A
    exact chart_mem_atlas E x
  refine (@contMDiffAt_iff_of_mem_maximalAtlas ℝ _ E _ _ E _ 𝓘(ℝ,E) M _ A
    E _ _ E _ 𝓘(ℝ,E) M _ B (e := c) (e' := c) (n := ∞) (f := id) (x := x)
      hSrc hDst hx hx).mpr ⟨continuousAt_id, ?_⟩
  apply (contDiffWithinAt_id (𝕜 := ℝ) (n := ∞)).congr_of_eventuallyEq
  · filter_upwards [c.extend_target_mem_nhdsWithin (I := 𝓘(ℝ,E)) hx] with y hy
    exact (c.extend 𝓘(ℝ,E)).right_inv hy
  · exact (c.extend 𝓘(ℝ,E)).right_inv
      ((c.extend 𝓘(ℝ,E)).map_source (by simpa only [OpenPartialHomeomorph.extend_source] using hx))

theorem the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism :
    ∀ (M : Type u) [hTop : TopologicalSpace M],
      let E := EuclideanSpace ℝ (Fin 4)
      ∀ (A B : ChartedSpace E M),
        (letI := A; IsManifold 𝓘(ℝ,E) ∞ M) →
        B.atlas = A.atlas →
        ∃ e : @Diffeomorph ℝ _ E _ _ E _ _ E _ E _
            𝓘(ℝ,E) 𝓘(ℝ,E) M hTop A M hTop B ∞,
          @Diffeomorph.toEquiv ℝ _ E _ _ E _ _ E _ E _
            𝓘(ℝ,E) 𝓘(ℝ,E) M hTop A M hTop B ∞ e = Equiv.refl M := by
  intro M hTop E A B hA hAtlas
  have hB : letI := B; IsManifold 𝓘(ℝ,E) ∞ M := by
    refine { compatible := ?_ }
    intro c d hc hd
    change c ∈ B.atlas at hc
    change d ∈ B.atlas at hd
    rw [hAtlas] at hc hd
    let _ := A
    let _ := hA
    exact StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ,E)) hc hd
  refine ⟨@Diffeomorph.mk ℝ _ E _ _ E _ _ E _ E _ 𝓘(ℝ,E) 𝓘(ℝ,E) M hTop A M hTop B ∞
      (Equiv.refl M) (smooth_identity_of_same_atlas A B hA hB hAtlas)
      (smooth_identity_of_same_atlas B A hB hA hAtlas.symm), rfl⟩

#print axioms the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism

end KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism

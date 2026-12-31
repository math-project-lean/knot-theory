import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceImmersionTransport

/-! # Actual strong immersion over the unchanged exterior, including both old boundaries -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem properTransformExteriorPoint_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (properTransformExteriorPoint d) :=
  (ContMDiff.subtypeVal_comp_iff (globalExteriorOpen d) _).mp
    ((puncturedMap_smooth d).comp (contMDiff_subtype_val (U := properTransformExteriorOpen d)))

theorem properTransformExteriorMap_isImmersionAt (d : ImmersedDisk K) (q : properTransformExteriorOpen d) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (properTransformExteriorMap d) q := by
  have h0 := halfspace_immersion_restrict_source (properTransformExteriorOpen d) q
    (puncturedMap_isImmersionOfComplement d q.val)
  have h1 := halfspace_immersion_restrict_target (globalExteriorOpen d) q
    ((properTransformExteriorPoint_smooth d q).continuousAt) h0
  exact halfspace_immersion_postcompose_open (globalExteriorInclusion_isOpenEmbedding d)
    (globalExteriorChart_mem_maximalAtlas d) q h1

/-- The original strong boundary normal forms persist through the actual open exterior embedding. -/
theorem globalProperTransform_isImmersionAt_exterior (d : ImmersedDisk K) (q : PuncturedSource d)
    (hq : q ∈ properTransformExteriorOpen d) :
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ (globalProperTransform d) q := by
  have h := properTransformExteriorMap_isImmersionAt d ⟨q, hq⟩
  have heq : (globalProperTransform d ∘ Subtype.val : properTransformExteriorOpen d → GlobalBlowup d) =
      properTransformExteriorMap d := funext (globalProperTransform_on_exterior d)
  apply halfspace_immersion_of_source_restriction (properTransformExteriorOpen d) ⟨q, hq⟩
    (globalProperTransform d).continuous.continuousAt
  rwa [heq]

end KnotHolonomy.Dots.Development.ImmersedCobordism

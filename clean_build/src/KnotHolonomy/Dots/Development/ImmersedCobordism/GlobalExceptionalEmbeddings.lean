import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalHalfspaceEmbedding

/-! # Actual global embedded exceptional spheres and small embedded normal perturbations -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalExceptionalLocal_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalLocal d y) :=
  (ContMDiff.subtypeVal_comp_iff (globalLocalOpen d y) _).mp
    exceptionalPoint_halfspace_isSmoothEmbedding.contMDiff

theorem globalExceptionalLocal_isImmersionOfComplement (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsImmersionOfComplement ℂ 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalLocal d y) := by
  intro s
  exact complex_source_immersion_restrict_target (globalLocalOpen d y) s
    ((globalExceptionalLocal_smooth d y s).continuousAt) (exceptionalPoint_halfspace_isImmersionOfComplement s)

/-- Genuine global strong immersion of the previously retained actual exceptional sphere. -/
theorem globalExceptionalMap_isImmersionOfComplement (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsImmersionOfComplement ℂ 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalMap d y) := by
  intro s
  exact complex_source_immersion_postcompose_open (globalLocalSiteInclusion_isOpenEmbedding d y)
    (globalLocalChart_mem_maximalAtlas d y) s (globalExceptionalLocal_isImmersionOfComplement d y s)

theorem globalExceptionalMap_isSmoothEmbedding (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalMap d y) :=
  ⟨(globalExceptionalMap_isImmersionOfComplement d y).isImmersion,
    (globalExceptionalMap_isClosedEmbedding d y).isEmbedding⟩

/-- The literal small graph is strictly inside the actual local gluing piece. -/
def globalExceptionalPerturbationLocal (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) (s : BlowupSphere) : globalLocalOpen d y :=
  ⟨exceptionalPerturbation ε s, (exceptionalPerturbation_radius_bound ε s).trans_lt hε⟩

def globalExceptionalPerturbation (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) : BlowupSphere → GlobalBlowup d :=
  globalLocalSiteInclusion d y ∘ globalExceptionalPerturbationLocal d y ε hε

theorem globalExceptionalPerturbationLocal_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalPerturbationLocal d y ε hε) :=
  (ContMDiff.subtypeVal_comp_iff (globalLocalOpen d y) _).mp
    (exceptionalPerturbation_halfspace_isSmoothEmbedding ε).contMDiff

theorem globalExceptionalPerturbation_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalPerturbation d y ε hε) :=
  (globalLocalSiteInclusion_smooth d y).comp (globalExceptionalPerturbationLocal_smooth d y ε hε)

theorem globalExceptionalPerturbation_isImmersionOfComplement (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    IsImmersionOfComplement ℂ 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalPerturbation d y ε hε) := by
  intro s
  have hl := complex_source_immersion_restrict_target (globalLocalOpen d y) s
    ((globalExceptionalPerturbationLocal_smooth d y ε hε s).continuousAt)
    (exceptionalPerturbation_halfspace_isImmersionOfComplement ε s)
  exact complex_source_immersion_postcompose_open (globalLocalSiteInclusion_isOpenEmbedding d y)
    (globalLocalChart_mem_maximalAtlas d y) s hl

theorem globalExceptionalPerturbation_injective (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    Injective (globalExceptionalPerturbation d y ε hε) := by
  intro s t h
  have hl := (globalLocalSiteInclusion_isOpenEmbedding d y).injective h
  exact (exceptionalPerturbation_isClosedEmbedding ε).injective (congrArg Subtype.val hl)

theorem globalExceptionalPerturbation_isClosedEmbedding (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    IsClosedEmbedding (globalExceptionalPerturbation d y ε hε) :=
  (globalExceptionalPerturbation_smooth d y ε hε).continuous.isClosedEmbedding
    (globalExceptionalPerturbation_injective d y ε hε)

/-- Both genuine strong normal forms and actual topological embedding are supplied by proofs. -/
theorem globalExceptionalPerturbation_isSmoothEmbedding (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (globalExceptionalPerturbation d y ε hε) :=
  ⟨(globalExceptionalPerturbation_isImmersionOfComplement d y ε hε).isImmersion,
    (globalExceptionalPerturbation_isClosedEmbedding d y ε hε).isEmbedding⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism

import KnotHolonomy.Dots.Development.ImmersedCobordism.PunctureGeometry

/-! # Actual half-space source and ambient manifolds derived from every supplied disk -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

abbrev PuncturedSource (d : ImmersedDisk K) :=
  puncturedDomain (punctureGeometry d).center (punctureGeometry d).radius

abbrev PuncturedSpace (d : ImmersedDisk K) :=
  ambientPuncturedBall (punctureGeometry d).chart (punctureGeometry d).radius

instance puncturedSource_chartedSpace (d : ImmersedDisk K) :
    ChartedSpace (EuclideanHalfSpace 2) (PuncturedSource d) :=
  annulusAtlas (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball

instance puncturedSpace_chartedSpace (d : ImmersedDisk K) :
    ChartedSpace (EuclideanHalfSpace 4) (PuncturedSpace d) :=
  shellAtlas (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
    (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target

instance puncturedSource_isManifold (d : ImmersedDisk K) : IsManifold (𝓡∂ 2) ∞ (PuncturedSource d) :=
  annulus_isManifold (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball

instance puncturedSpace_isManifold (d : ImmersedDisk K) : IsManifold (𝓡∂ 4) ∞ (PuncturedSpace d) :=
  shell_isManifold (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
    (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target

/-- The original disk map, restricted to the actual punctured source and ambient shell. -/
def puncturedMap (d : ImmersedDisk K) (x : PuncturedSource d) : PuncturedSpace d :=
  ⟨d.map x, puncturedImage_subset_ambientPuncturedBall d (punctureGeometry d).chart
    (punctureGeometry d).plane (punctureGeometry d).isolation (punctureGeometry d).chart_ball
    ⟨x, x.property, rfl⟩⟩

@[simp] theorem puncturedMap_val (d : ImmersedDisk K) (x : PuncturedSource d) :
    (puncturedMap d x : E4) = d.map x := rfl

theorem puncturedSource_inclusion_immersion (d : ImmersedDisk K) :
    IsImmersionOfComplement Unit (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (Subtype.val : PuncturedSource d → E2) :=
  HalfspaceAtlas.subtypeVal_isImmersionOfComplement
    (annulusCharts (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball)
    (annulusCharts_cover (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball)

theorem puncturedSource_inclusion_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E2) ∞ (Subtype.val : PuncturedSource d → E2) :=
  (annulus_inclusion_isSmoothEmbedding (punctureGeometry d).center
    (punctureGeometry d).radius_pos (punctureGeometry d).source_ball).contMDiff

theorem puncturedSpace_inclusion_immersion (d : ImmersedDisk K) :
    IsImmersionOfComplement Unit (𝓡∂ 4) 𝓘(ℝ, E4) ∞ (Subtype.val : PuncturedSpace d → E4) :=
  HalfspaceAtlas.subtypeVal_isImmersionOfComplement
    (shellCharts (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
      (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target)
    (shellCharts_cover (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
      (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target)

/-- Genuine manifold smoothness into the constructed compact shell. -/
theorem puncturedMap_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (puncturedMap d) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (puncturedSpace_inclusion_immersion d)]
  constructor
  · apply Continuous.subtype_mk
    exact d.smooth.continuous.comp continuous_subtype_val
  · exact d.smooth.contMDiff.comp (puncturedSource_inclusion_smooth d)

/-- The actual punctured map has injective differential at all source points, including boundary. -/
theorem puncturedMap_isDiffImmersionAt (d : ImmersedDisk K) (x : PuncturedSource d) :
    IsDiffImmersionAt (𝓡∂ 2) (𝓡∂ 4) (puncturedMap d) x := by
  have hsrc := (HalfspaceAtlas.subtypeVal_isImmersionOfComplement
    (annulusCharts (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball)
    (annulusCharts_cover (punctureGeometry d).center (punctureGeometry d).radius_pos
      (punctureGeometry d).source_ball)).isDiffImmersionAt (by simp) x
  have hdi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) d.map (x : E2)) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (d.map (x : E2))).symm.injective.comp
      ((d.regular x x.property.1).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : E2)).injective)
  have hcomp := (IsDiffImmersionAt.of_injective_of_finiteDimensional hdi).comp hsrc
  exact IsDiffImmersionAt.of_comp ((puncturedMap_smooth d x).mdifferentiableAt (by simp))
    (((puncturedSpace_inclusion_immersion d).contMDiff (puncturedMap d x)).mdifferentiableAt (by simp)) hcomp

end KnotHolonomy.Dots.Development.ImmersedCobordism

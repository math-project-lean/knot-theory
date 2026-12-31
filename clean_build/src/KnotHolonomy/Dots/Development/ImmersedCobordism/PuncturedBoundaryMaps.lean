import KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedBoundary

/-! # Actual smooth source and ambient boundary parametrizations, with exact knot squares -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

def outerSourceCircle (d : ImmersedDisk K) (z : Circle) : PuncturedSource d :=
  ⟨circlePoint z, outer_circle_mem_puncturedDomain (punctureGeometry d).source_ball z⟩

def innerSourceCircle (d : ImmersedDisk K) (z : Circle) : PuncturedSource d :=
  ⟨innerSource (punctureGeometry d).center (punctureGeometry d).radius z,
    innerSource_mem_puncturedDomain (punctureGeometry d).radius_pos (punctureGeometry d).source_ball z⟩

/-- The original actual S³, as the shell's outer boundary map. -/
def outerSphereMap (d : ImmersedDisk K) (s : UnitS3) : PuncturedSpace d := by
  let g := punctureGeometry d
  refine ⟨s, ?_, ?_⟩
  · exact Metric.sphere_subset_closedBall s.property
  · rintro ⟨v, hv, heq⟩
    have h := g.target (g.chart.map_source (g.chart_ball (Metric.ball_subset_closedBall hv)))
    rw [heq] at h
    exact Metric.sphere_disjoint_ball.le_bot ⟨s.property, h⟩

/-- The constructed standard-sphere parametrization of the shell's inner boundary. -/
def innerSphereMap (d : ImmersedDisk K) (s : UnitS3) : PuncturedSpace d := by
  let g := punctureGeometry d
  have hs : g.radius • (s : E4) ∈ g.chart.source := by
    apply g.chart_ball
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, abs_of_pos g.radius_pos,
      mem_sphere_zero_iff_norm.mp s.property]
  refine ⟨g.chart (g.radius • (s : E4)), Metric.ball_subset_closedBall (g.target (g.chart.map_source hs)), ?_⟩
  rintro ⟨v, hv, heq⟩
  have hv' := g.chart.injOn (g.chart_ball (Metric.ball_subset_closedBall hv)) hs heq
  have hnorm : ‖v‖ < g.radius := by simpa [Metric.mem_ball, dist_zero_right] using hv
  rw [hv', norm_smul, Real.norm_eq_abs, abs_of_pos g.radius_pos,
    mem_sphere_zero_iff_norm.mp s.property, mul_one] at hnorm
  exact lt_irrefl _ hnorm

@[simp] theorem outerSphereMap_val (d : ImmersedDisk K) (s : UnitS3) :
    (outerSphereMap d s : E4) = (s : E4) := rfl

@[simp] theorem innerSphereMap_val (d : ImmersedDisk K) (s : UnitS3) :
    (innerSphereMap d s : E4) = coordinateSphereParameter (punctureGeometry d).chart (punctureGeometry d).radius s := rfl

theorem outerSourceCircle_smooth (d : ImmersedDisk K) : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (outerSourceCircle d) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (puncturedSource_inclusion_immersion d)]
  refine ⟨?_, KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff⟩
  apply Continuous.subtype_mk
  exact KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous

theorem innerSourceCircle_smooth (d : ImmersedDisk K) : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (innerSourceCircle d) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (puncturedSource_inclusion_immersion d)]
  refine ⟨?_, innerSource_smooth (punctureGeometry d).center (punctureGeometry d).radius⟩
  apply Continuous.subtype_mk
  exact (innerSource_smooth (punctureGeometry d).center (punctureGeometry d).radius).continuous

theorem outerSphereMap_smooth (d : ImmersedDisk K) : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (outerSphereMap d) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (puncturedSpace_inclusion_immersion d)]
  refine ⟨?_, contMDiff_coe_sphere (m := ∞)⟩
  apply Continuous.subtype_mk
  exact continuous_subtype_val

theorem innerSphereMap_smooth (d : ImmersedDisk K) : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (innerSphereMap d) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement (puncturedSpace_inclusion_immersion d)]
  refine ⟨?_, coordinateSphereParameter_smooth (punctureGeometry d).chart
    (punctureGeometry d).smooth (punctureGeometry d).radius⟩
  apply Continuous.subtype_mk
  exact (coordinateSphereParameter_smooth (punctureGeometry d).chart
    (punctureGeometry d).smooth (punctureGeometry d).radius).continuous

/-- The outer smooth boundary square is the original fixed knot, literally. -/
theorem puncturedMap_outer_boundary (d : ImmersedDisk K) (z : Circle) :
    puncturedMap d (outerSourceCircle d z) = outerSphereMap d (K z) := by
  apply Subtype.ext
  exact d.boundary_eq z

/-- The incoming smooth boundary square is the frozen standard unknot, literally. -/
theorem puncturedMap_inner_boundary (d : ImmersedDisk K) (z : Circle) :
    puncturedMap d (innerSourceCircle d z) = innerSphereMap d (unknotRepresentative z) := by
  apply Subtype.ext
  exact (coordinateSphereParameter_unknot d (punctureGeometry d).chart (punctureGeometry d).plane
    (punctureGeometry d).radius z).symm

theorem outerSphereMap_isEmbedding (d : ImmersedDisk K) : Topology.IsEmbedding (outerSphereMap d) :=
  Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal

theorem innerSphereMap_isEmbedding (d : ImmersedDisk K) : Topology.IsEmbedding (innerSphereMap d) :=
  Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (coordinateSphereParameter_isEmbedding (punctureGeometry d).chart (punctureGeometry d).radius_pos
      (punctureGeometry d).chart_ball)


/-- The actual outgoing sphere map is regular as a map into the constructed shell. -/
theorem outerSphereMap_isDiffImmersionAt (d : ImmersedDisk K) (s : UnitS3) :
    IsDiffImmersionAt (𝓡 3) (𝓡∂ 4) (outerSphereMap d) s := by
  have hci : Injective (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : UnitS3 → E4) s) := by
    intro u v huv
    apply injective_mvfderiv_subtypeVal_sphere (E := E4) (n := 3) s
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s : E4)) huv
  exact IsDiffImmersionAt.of_comp ((outerSphereMap_smooth d s).mdifferentiableAt (by simp))
    (((puncturedSpace_inclusion_immersion d).contMDiff (outerSphereMap d s)).mdifferentiableAt (by simp))
    (IsDiffImmersionAt.of_injective_of_finiteDimensional hci)

/-- The actual incoming sphere map is regular as a map into the constructed shell. -/
theorem innerSphereMap_isDiffImmersionAt (d : ImmersedDisk K) (s : UnitS3) :
    IsDiffImmersionAt (𝓡 3) (𝓡∂ 4) (innerSphereMap d) s := by
  have hci := coordinateSphereParameter_mfderiv_injective (punctureGeometry d).chart
    (punctureGeometry d).smooth (punctureGeometry d).positive
    (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball s
  exact IsDiffImmersionAt.of_comp ((innerSphereMap_smooth d s).mdifferentiableAt (by simp))
    (((puncturedSpace_inclusion_immersion d).contMDiff (innerSphereMap d s)).mdifferentiableAt (by simp))
    (IsDiffImmersionAt.of_injective_of_finiteDimensional hci)

/-- The source outgoing circle is regular in the constructed annulus. -/
theorem outerSourceCircle_isDiffImmersionAt (d : ImmersedDisk K) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) (𝓡∂ 2) (outerSourceCircle d) z := by
  have hci : Injective (mfderiv (𝓡 1) 𝓘(ℝ, E2) circlePoint z) := by
    have heq : innerSource (0 : E2) (1 : ℝ) = circlePoint := by
      funext w
      simp [innerSource]
    rw [← heq]
    exact innerSource_mfderiv_injective (0 : E2) (show (0 : ℝ) < 1 by norm_num) z
  exact IsDiffImmersionAt.of_comp ((outerSourceCircle_smooth d z).mdifferentiableAt (by simp))
    (((puncturedSource_inclusion_immersion d).contMDiff (outerSourceCircle d z)).mdifferentiableAt (by simp))
    (IsDiffImmersionAt.of_injective_of_finiteDimensional hci)

/-- The source incoming circle is regular in the constructed annulus. -/
theorem innerSourceCircle_isDiffImmersionAt (d : ImmersedDisk K) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) (𝓡∂ 2) (innerSourceCircle d) z := by
  have hci := innerSource_mfderiv_injective (punctureGeometry d).center (punctureGeometry d).radius_pos z
  exact IsDiffImmersionAt.of_comp ((innerSourceCircle_smooth d z).mdifferentiableAt (by simp))
    (((puncturedSource_inclusion_immersion d).contMDiff (innerSourceCircle d z)).mdifferentiableAt (by simp))
    (IsDiffImmersionAt.of_injective_of_finiteDimensional hci)

end KnotHolonomy.Dots.Development.ImmersedCobordism

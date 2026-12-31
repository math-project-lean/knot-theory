import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExceptionalIntersection

/-! # A genuine global chart retaining the canonical south complex frame convention -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem exceptionalParameterShift_south_zero : exceptionalParameterShift true (southSphere 0) = 1 := by
  change 1 - southSlope (southSphere 0) = 1
  rw [southSlope_southSphere, sub_zero]

theorem exceptionalSouthHalfspaceChart_mem_zero :
    exceptionalPoint (southSphere 0) ∈ (exceptionalHalfspaceNormalChart true (southSphere 0)).source :=
  exceptionalPoint_mem_halfspace_chart true _ _
    (exceptionalSourceNormalChart_mem_source true _ (southSphere_height_ne_one 0))

/-- The actual local south chart, translated in base only and lifted into the actual quotient. -/
def globalExceptionalSouthChart (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    OpenPartialHomeomorph (GlobalBlowup d) (EuclideanHalfSpace 4) :=
  ((exceptionalHalfspaceNormalChart true (southSphere 0)).subtypeRestr
    (show Nonempty (globalLocalOpen d y) from ⟨globalExceptionalLocal d y (southSphere 0)⟩)).lift_openEmbedding
      (globalLocalSiteInclusion_isOpenEmbedding d y)

theorem globalExceptionalSouthChart_mem_maximalAtlas (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalExceptionalSouthChart d y ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (GlobalBlowup d) :=
  halfspace_chart_lift_mem_maximalAtlas (globalLocalSiteInclusion_isOpenEmbedding d y)
    (globalLocalChart_mem_maximalAtlas d y) _
    (halfspace_chart_restrict_mem_maximalAtlas _ (exceptionalHalfspaceNormalChart_mem_maximalAtlas true _)
      (globalLocalOpen d y) ⟨globalExceptionalLocal d y (southSphere 0)⟩)

theorem globalExceptionalSouthChart_mem_intersection (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalExceptionalMap d y (southSphere 0) ∈ (globalExceptionalSouthChart d y).source := by
  refine ⟨globalExceptionalLocal d y (southSphere 0), ?_, rfl⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact exceptionalSouthHalfspaceChart_mem_zero

/-- The genuine global extended coordinates differ from the canonical complex coordinates only by a constant translation. -/
theorem globalExceptionalSouthChart_local_model (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y)
    (hx : x.val ∈ (exceptionalHalfspaceNormalChart true (southSphere 0)).source) :
    (𝓡∂ 4) (globalExceptionalSouthChart d y (globalLocalSiteInclusion d y x)) =
      complexFour (1, 0) + complexFour (southBlowupChart x.val) := by
  change (𝓡∂ 4) (((exceptionalHalfspaceNormalChart true (southSphere 0)).subtypeRestr
    (show Nonempty (globalLocalOpen d y) from ⟨globalExceptionalLocal d y (southSphere 0)⟩)).lift_openEmbedding
      (globalLocalSiteInclusion_isOpenEmbedding d y) (globalLocalSiteInclusion d y x)) = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  change (𝓡∂ 4) (exceptionalHalfspaceNormalChart true (southSphere 0) x.val) = _
  have h := positiveHalfspaceChart_model_apply
    (complexFour (exceptionalParameterShift true (southSphere 0), 0))
    (exceptionalEuclideanChart true x.val) hx.2
  rw [exceptionalParameterShift_south_zero] at h
  change (𝓡∂ 4) (positiveHalfspaceChart (complexFour (exceptionalParameterShift true (southSphere 0), 0))
    (exceptionalEuclideanChart true x.val)) = _
  rw [exceptionalParameterShift_south_zero]
  exact h

def globalExceptionalSouthCoordinates (d : ImmersedDisk K) (y : ActualDoublePoint d) (z : ℂ) : E4 :=
  (𝓡∂ 4) (globalExceptionalSouthChart d y (globalExceptionalMap d y (southSphere z)))

def globalPerturbedSouthCoordinates (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) (z : ℂ) : E4 :=
  (𝓡∂ 4) (globalExceptionalSouthChart d y (globalExceptionalPerturbation d y ε hε (southSphere z)))

theorem globalExceptionalSouthCoordinates_eventuallyEq (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalExceptionalSouthCoordinates d y =ᶠ[𝓝 (0 : ℂ)]
      (fun z => complexFour (1, 0) + complexFour (z, 0)) := by
  have hc : Continuous (fun z : ℂ => exceptionalPoint (southSphere z)) :=
    exceptionalPoint_continuous.comp southSphere_smooth.continuous
  filter_upwards [((exceptionalHalfspaceNormalChart true (southSphere 0)).open_source.preimage hc).mem_nhds
    exceptionalSouthHalfspaceChart_mem_zero] with z hz
  have h := globalExceptionalSouthChart_local_model d y (globalExceptionalLocal d y (southSphere z)) hz
  change globalExceptionalSouthCoordinates d y z = complexFour (1, 0) +
    complexFour (southBlowupChart (exceptionalPoint (southSphere z))) at h
  rw [← southExceptionalPatch_eq, southExceptionalPatch_chart] at h
  exact h

theorem globalPerturbedSouthCoordinates_eventuallyEq (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (ε : ℝ) (hε : |ε| < (disjointDoublePointSites d y).radius) :
    globalPerturbedSouthCoordinates d y ε hε =ᶠ[𝓝 (0 : ℂ)]
      (fun z => complexFour (1, 0) + complexFour (southBlowupChart (exceptionalPerturbation ε (southSphere z)))) := by
  have hc : Continuous (fun z : ℂ => exceptionalPerturbation ε (southSphere z)) :=
    (exceptionalPerturbation_continuous ε).comp southSphere_smooth.continuous
  have hzero : exceptionalPerturbation ε (southSphere 0) ∈
      (exceptionalHalfspaceNormalChart true (southSphere 0)).source := by
    rw [exceptionalPerturbation_south_zero]
    exact exceptionalSouthHalfspaceChart_mem_zero
  filter_upwards [((exceptionalHalfspaceNormalChart true (southSphere 0)).open_source.preimage hc).mem_nhds hzero] with z hz
  exact globalExceptionalSouthChart_local_model d y (globalExceptionalPerturbationLocal d y ε hε (southSphere z)) hz

end KnotHolonomy.Dots.Development.ImmersedCobordism

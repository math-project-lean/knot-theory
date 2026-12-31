import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalMeasureExteriorSupport

/-! # Genuine Borel and differentiable exterior coordinates including boundary targets -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

def globalExteriorCoordinateDomain (d : ImmersedDisk K) (a : globalExteriorOpen d) : Set E4 :=
  ((globalExteriorChart d a).extend (𝓡∂ 4)).target

theorem globalExteriorCoordinateDomain_measurable (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    MeasurableSet (globalExteriorCoordinateDomain d a) := by
  rw [globalExteriorCoordinateDomain, OpenPartialHomeomorph.extend_target]
  exact ((globalExteriorChart d a).open_target.preimage (𝓡∂ 4).continuous_symm).measurableSet.inter
    (𝓡∂ 4).isClosed_range.measurableSet

def globalExteriorCoordinateParameter (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    globalExteriorCoordinateDomain d a → GlobalBlowup d :=
  fun v => ((globalExteriorChart d a).extend (𝓡∂ 4)).symm v.val

def globalExteriorCoordinateAmbient (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    globalExteriorCoordinateDomain d a → E4 := fun v => (oldShellAmbientChartAt d a.val).ambient.symm v.val

theorem globalExteriorCoordinateParameter_measurableEmbedding (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    MeasurableEmbedding (globalExteriorCoordinateParameter d a) := by
  change MeasurableEmbedding ((globalExteriorCoordinateDomain d a).domRestrict
    ((globalExteriorChart d a).extend (𝓡∂ 4)).symm)
  exact ContinuousOn.measurableEmbedding (globalExteriorCoordinateDomain_measurable d a)
    (globalExteriorChart d a).continuousOn_extend_symm
    ((globalExteriorChart d a).extend (𝓡∂ 4)).symm.injOn

theorem globalExteriorCoordinateAmbient_measurableEmbedding (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    MeasurableEmbedding (globalExteriorCoordinateAmbient d a) := by
  change MeasurableEmbedding ((globalExteriorCoordinateDomain d a).domRestrict
    (oldShellAmbientChartAt d a.val).ambient.symm)
  exact ContinuousOn.measurableEmbedding (globalExteriorCoordinateDomain_measurable d a)
    ((oldShellAmbientChartAt d a.val).ambient.continuousOn_symm.mono
      (globalExteriorChart_extended_target_subset d a))
    ((oldShellAmbientChartAt d a.val).ambient.symm.injOn.mono (globalExteriorChart_extended_target_subset d a))

theorem globalExteriorCoordinateParameter_blowdown (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (v : globalExteriorCoordinateDomain d a) :
    globalBlowdown d (globalExteriorCoordinateParameter d a v) = globalExteriorCoordinateAmbient d a v :=
  globalBlowdown_exterior_extended_value d a v.val v.property

theorem globalExteriorChart_source_subset_exterior (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    (globalExteriorChart d a).source ⊆ (globalExteriorImage d : Set (GlobalBlowup d)) := by
  rintro q ⟨z,_,rfl⟩
  exact ⟨z,rfl⟩

theorem globalExteriorChart_source_regular (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    (globalExteriorChart d a).source ⊆ (globalRegularSource d : Set (GlobalBlowup d)) := by
  intro q hq
  obtain ⟨z,rfl⟩ := globalExteriorChart_source_subset_exterior d a hq
  exact globalExteriorInclusion_regular d z

theorem globalExteriorCoordinateParameter_range (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    range (globalExteriorCoordinateParameter d a) = (globalExteriorChart d a).source := by
  ext q
  constructor
  · rintro ⟨v,rfl⟩
    change ((globalExteriorChart d a).extend (𝓡∂ 4)).symm v.val ∈ (globalExteriorChart d a).source
    have h := ((globalExteriorChart d a).extend (𝓡∂ 4)).map_target v.property
    simpa only [OpenPartialHomeomorph.extend_source] using h
  · intro hq
    have hq' : q ∈ ((globalExteriorChart d a).extend (𝓡∂ 4)).source := by
      simpa only [OpenPartialHomeomorph.extend_source] using hq
    refine ⟨⟨((globalExteriorChart d a).extend (𝓡∂ 4)) q,
      ((globalExteriorChart d a).extend (𝓡∂ 4)).map_source hq'⟩,?_⟩
    exact ((globalExteriorChart d a).extend (𝓡∂ 4)).left_inv hq'

def globalExteriorJacobianMeasure (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    Measure (globalExteriorCoordinateDomain d a) :=
  ((volume : Measure E4).withDensity (fun v => ENNReal.ofReal |orientationDensity (oldShellAmbientChartAt d a.val) v|)).comap
    (Subtype.val : globalExteriorCoordinateDomain d a → E4)

theorem globalExteriorJacobianMeasure_map (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    Measure.map (globalExteriorCoordinateAmbient d a) (globalExteriorJacobianMeasure d a) =
      (volume : Measure E4).restrict (range (globalExteriorCoordinateAmbient d a)) := by
  have h := restrict_map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E4)
    (globalExteriorCoordinateDomain_measurable d a)
    (fun v hv => (((oldShellAmbientChartAt d a.val).smooth_symm.contDiffAt
      ((oldShellAmbientChartAt d a.val).ambient.open_target.mem_nhds
        (globalExteriorChart_extended_target_subset d a hv))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    ((oldShellAmbientChartAt d a.val).ambient.symm.injOn.mono (globalExteriorChart_extended_target_subset d a))
  have he : (oldShellAmbientChartAt d a.val).ambient.symm '' globalExteriorCoordinateDomain d a =
      range (globalExteriorCoordinateAmbient d a) := by
    ext p
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,v.property,rfl⟩
  rw [he] at h
  exact h

theorem globalExteriorJacobianMeasure_comap (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    globalExteriorJacobianMeasure d a = (volume : Measure E4).comap (globalExteriorCoordinateAmbient d a) := by
  have hm := globalExteriorCoordinateAmbient_measurableEmbedding d a
  rw [← hm.comap_map (globalExteriorJacobianMeasure d a), globalExteriorJacobianMeasure_map, hm.comap_restrict]
  have he : globalExteriorCoordinateAmbient d a ⁻¹' range (globalExteriorCoordinateAmbient d a) = univ := by
    ext v
    exact ⟨fun _ => mem_univ _, fun _ => ⟨v,rfl⟩⟩
  rw [he, Measure.restrict_univ]

end KnotHolonomy.Dots.Development.ImmersedCobordism

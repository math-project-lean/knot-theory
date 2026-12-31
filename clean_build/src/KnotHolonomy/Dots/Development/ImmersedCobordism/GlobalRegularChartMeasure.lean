import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalRegularMeasureGeometry

/-! # Genuine Jacobian measure on each physical regular native chart -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalNativeRegularParameter (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    globalNativeRegularPhysicalDomain d y b → GlobalBlowup d :=
  fun v => (globalCompactFormNativeChart d y b).symm (complexCoordinates v.val)

def globalNativeRegularAmbient (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    globalNativeRegularPhysicalDomain d y b → E4 :=
  fun v => siteNativePhysicalBlowdown (disjointDoublePointSites d y) b v.val

theorem globalNativeRegularParameter_measurableEmbedding (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    MeasurableEmbedding (globalNativeRegularParameter d y b) := by
  change MeasurableEmbedding ((globalNativeRegularPhysicalDomain d y b).domRestrict
    ((globalCompactFormNativeChart d y b).symm ∘ complexCoordinates))
  apply ContinuousOn.measurableEmbedding (globalNativeRegularPhysicalDomain_isOpen d y b).measurableSet
  · exact (globalCompactFormNativeChart d y b).continuousOn_symm.comp complexCoordinates.continuous.continuousOn
      (fun _ hv => hv.1)
  · intro v hv w hw he
    apply complexCoordinates.injective
    exact (globalCompactFormNativeChart d y b).symm.injOn hv.1 hw.1 he

theorem globalNativeRegularAmbient_measurableEmbedding (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    MeasurableEmbedding (globalNativeRegularAmbient d y b) :=
  ContinuousOn.measurableEmbedding (globalNativeRegularPhysicalDomain_isOpen d y b).measurableSet
    (siteNativePhysicalBlowdown_smooth _ _).continuous.continuousOn (siteNativePhysicalBlowdown_injOn d y b)

theorem globalNativeRegularParameter_blowdown (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : globalNativeRegularPhysicalDomain d y b) :
    globalBlowdown d (globalNativeRegularParameter d y b v) = globalNativeRegularAmbient d y b v := by
  have h := globalBlowdown_native_chart_value d y b (complexCoordinates v.val) v.property.1
  rwa [complexFour_complexCoordinates] at h

theorem globalNativeRegularParameter_range (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    range (globalNativeRegularParameter d y b) =
      (globalCompactFormNativeChart d y b).source ∩ (globalRegularSource d : Set (GlobalBlowup d)) := by
  ext q
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(globalCompactFormNativeChart d y b).map_target v.property.1,
      (globalNative_inverse_regular_iff d y b _ v.property.1).mpr v.property.2⟩
  · intro hq
    let v := globalCompactFormNativeChart d y b q
    have hv := (globalCompactFormNativeChart d y b).map_source hq.1
    have he : (globalCompactFormNativeChart d y b).symm v = q :=
      (globalCompactFormNativeChart d y b).left_inv hq.1
    have hreg : v.2 ≠ 0 := (globalNative_inverse_regular_iff d y b v hv).mp (he.symm ▸ hq.2)
    have hphys : complexFour v ∈ globalNativeRegularPhysicalDomain d y b := by
      change complexCoordinates (complexFour v) ∈ globalNativeRegularDomain d y b
      rw [complexCoordinates_complexFour]
      exact ⟨hv,hreg⟩
    refine ⟨⟨complexFour v,hphys⟩,?_⟩
    change (globalCompactFormNativeChart d y b).symm (complexCoordinates (complexFour v)) = q
    rw [complexCoordinates_complexFour]
    exact he

def globalNativeRegularJacobianMeasure (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    Measure (globalNativeRegularPhysicalDomain d y b) :=
  ((volume : Measure E4).withDensity (fun v => ENNReal.ofReal
    |LinearMap.det (fderiv ℝ (siteNativePhysicalBlowdown (disjointDoublePointSites d y) b) v).toLinearMap|)).comap
      (Subtype.val : globalNativeRegularPhysicalDomain d y b → E4)

theorem globalNativeRegularJacobianMeasure_map (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    Measure.map (globalNativeRegularAmbient d y b) (globalNativeRegularJacobianMeasure d y b) =
      (volume : Measure E4).restrict (range (globalNativeRegularAmbient d y b)) := by
  have h := restrict_map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E4)
    (globalNativeRegularPhysicalDomain_isOpen d y b).measurableSet
    (fun v _ => ((siteNativePhysicalBlowdown_smooth (disjointDoublePointSites d y) b).differentiable (by simp) v).hasFDerivAt.hasFDerivWithinAt)
    (siteNativePhysicalBlowdown_injOn d y b)
  have he : siteNativePhysicalBlowdown (disjointDoublePointSites d y) b '' globalNativeRegularPhysicalDomain d y b =
      range (globalNativeRegularAmbient d y b) := by
    ext p
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v.val,v.property,rfl⟩
  rw [he] at h
  exact h

theorem globalNativeRegularJacobianMeasure_comap (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    globalNativeRegularJacobianMeasure d y b = (volume : Measure E4).comap (globalNativeRegularAmbient d y b) := by
  have hm := globalNativeRegularAmbient_measurableEmbedding d y b
  rw [← hm.comap_map (globalNativeRegularJacobianMeasure d y b), globalNativeRegularJacobianMeasure_map,
    hm.comap_restrict]
  have he : globalNativeRegularAmbient d y b ⁻¹' range (globalNativeRegularAmbient d y b) = univ := by
    ext v
    exact ⟨fun _ => mem_univ _, fun _ => ⟨v,rfl⟩⟩
  rw [he, Measure.restrict_univ]

/-- The genuine Jacobian measure pushes to the actual regular global measure restricted to this native source. -/
theorem globalRegularBlowdownMeasure_native_physical (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    (globalRegularBlowdownMeasure d).restrict (globalCompactFormNativeChart d y b).source =
      Measure.map (globalNativeRegularParameter d y b) (globalNativeRegularJacobianMeasure d y b) := by
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS, globalRegularBlowdownMeasure_apply,
    (globalNativeRegularParameter_measurableEmbedding d y b).map_apply,
    globalNativeRegularJacobianMeasure_comap, (globalNativeRegularAmbient_measurableEmbedding d y b).comap_apply]
  congr 1
  ext p
  constructor
  · rintro ⟨q,⟨⟨hS,hsrc⟩,hreg⟩,rfl⟩
    obtain ⟨v,rfl⟩ := (globalNativeRegularParameter_range d y b).symm ▸ (show q ∈
      (globalCompactFormNativeChart d y b).source ∩ (globalRegularSource d : Set (GlobalBlowup d)) from ⟨hsrc,hreg⟩)
    exact ⟨v,hS,(globalNativeRegularParameter_blowdown d y b v).symm⟩
  · rintro ⟨v,hS,rfl⟩
    have hv : globalNativeRegularParameter d y b v ∈
        (globalCompactFormNativeChart d y b).source ∩ (globalRegularSource d : Set (GlobalBlowup d)) := by
      rw [← globalNativeRegularParameter_range d y b]
      exact ⟨v,rfl⟩
    exact ⟨globalNativeRegularParameter d y b v,⟨⟨hS,hv.1⟩,hv.2⟩,globalNativeRegularParameter_blowdown d y b v⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism

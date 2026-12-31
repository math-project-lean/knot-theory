import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalReferenceMeasure

/-! # Exact regular transport sets for later genuine change of variables -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalRegularInverseValue_blowdown_point (d : ImmersedDisk K) (q : GlobalBlowup d)
    (hq : q ∈ globalRegularSource d) :
    globalRegularInverseValue d ⟨globalBlowdownToShell d q,hq⟩ = q := by
  exact congrArg Subtype.val ((globalRegularHomeomorph d).symm_apply_apply ⟨q,hq⟩)

theorem globalRegularAmbientMap_inverse_preimage (d : ImmersedDisk K) (S : Set (GlobalBlowup d)) :
    globalRegularAmbientMap d '' (globalRegularInverseValue d ⁻¹' S) =
      globalBlowdown d '' (S ∩ (globalRegularSource d : Set (GlobalBlowup d))) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨globalRegularInverseValue d q,⟨hq,((globalRegularHomeomorph d).symm q).property⟩,?_⟩
    exact congrFun (globalRegularInverseValue_ambient d) q
  · rintro ⟨q,⟨hS,hq⟩,rfl⟩
    refine ⟨⟨globalBlowdownToShell d q,hq⟩,?_,rfl⟩
    change globalRegularInverseValue d ⟨globalBlowdownToShell d q,hq⟩ ∈ S
    rw [globalRegularInverseValue_blowdown_point d q hq]
    exact hS

theorem globalRegularBlowdownMeasure_apply (d : ImmersedDisk K) (S : Set (GlobalBlowup d)) :
    globalRegularBlowdownMeasure d S =
      (volume : Measure E4) (globalBlowdown d '' (S ∩ (globalRegularSource d : Set (GlobalBlowup d)))) := by
  rw [globalRegularBlowdownMeasure, (globalRegularInverseValue_measurableEmbedding d).map_apply,
    globalRegularAmbientMeasure, (globalRegularAmbientMap_measurableEmbedding d).comap_apply,
    globalRegularAmbientMap_inverse_preimage]

def globalNativeRegularDomain (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) : Set (ℂ × ℂ) :=
  (globalCompactFormNativeChart d y b).target ∩ {v | v.2 ≠ 0}

theorem globalNativeRegularDomain_isOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    IsOpen (globalNativeRegularDomain d y b) :=
  (globalCompactFormNativeChart d y b).open_target.inter (isOpen_ne.preimage continuous_snd)

theorem compactFormLocalChart_realBlowdown_zero_iff (b : Bool) (v : ℂ × ℂ) :
    realBlowdown ((compactFormLocalChart b).symm v) = 0 ↔ v.2 = 0 := by
  cases b
  · have h := northPhysicalBlowdown_eq_zero_iff (complexFour v)
    change realBlowdown (northBlowupFrom v) = 0 ↔ v.2 = 0
    simpa only [northPhysicalBlowdown, complexCoordinates_complexFour] using h
  · have h := southPhysicalBlowdown_eq_zero_iff (complexFour v)
    change realBlowdown (southBlowupFrom v) = 0 ↔ v.2 = 0
    simpa only [southPhysicalBlowdown, complexCoordinates_complexFour] using h

theorem globalNative_inverse_regular_iff (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    (globalCompactFormNativeChart d y b).symm v ∈ globalRegularSource d ↔ v.2 ≠ 0 := by
  rw [globalCompactFormNativeChart_inverse, globalLocalSiteInclusion_regular_iff]
  have he : ((globalCompactFormRestrictedChart d y b).symm v).val = (compactFormLocalChart b).symm v :=
    OpenPartialHomeomorph.subtypeRestr_symm_apply _ _ hv
  rw [he]
  exact not_congr (compactFormLocalChart_realBlowdown_zero_iff b v)

def globalNativeRegularPhysicalDomain (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) : Set E4 :=
  complexCoordinates ⁻¹' globalNativeRegularDomain d y b

theorem globalNativeRegularPhysicalDomain_isOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    IsOpen (globalNativeRegularPhysicalDomain d y b) :=
  (globalNativeRegularDomain_isOpen d y b).preimage complexCoordinates.continuous

theorem siteNativePhysicalBlowdown_injOn (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    InjOn (siteNativePhysicalBlowdown (disjointDoublePointSites d y) b) (globalNativeRegularPhysicalDomain d y b) := by
  intro v hv w hw he
  have hv' := globalBlowdown_native_chart_value d y b (complexCoordinates v) hv.1
  have hw' := globalBlowdown_native_chart_value d y b (complexCoordinates w) hw.1
  rw [complexFour_complexCoordinates] at hv' hw'
  have hq : (globalCompactFormNativeChart d y b).symm (complexCoordinates v) =
      (globalCompactFormNativeChart d y b).symm (complexCoordinates w) := by
    apply globalBlowdown_injective_off_double d
    · exact hv'.trans (he.trans hw'.symm)
    · exact (globalNative_inverse_regular_iff d y b _ hv.1).mpr hv.2
  apply complexCoordinates.injective
  exact (globalCompactFormNativeChart d y b).symm.injOn hv.1 hw.1 hq

end KnotHolonomy.Dots.Development.ImmersedCobordism

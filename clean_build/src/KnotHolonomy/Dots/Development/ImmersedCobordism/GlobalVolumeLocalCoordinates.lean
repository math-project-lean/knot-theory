import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalVolumeExterior

/-! # Literal affine coordinates relating old local half-space and native charts -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

def localVolumeNativeChoice (x : LocalBlowup) : Bool :=
  if blowupHeight x.val.2 ≠ -1 then false else true

theorem localVolumeNativeChoice_chart (x : LocalBlowup) :
    compactFormLocalChart (localVolumeNativeChoice x) = chartAt (ℂ × ℂ) x := by
  change compactFormLocalChart (if blowupHeight x.val.2 ≠ -1 then false else true) =
    if blowupHeight x.val.2 ≠ -1 then northBlowupChart else southBlowupChart
  split_ifs <;> rfl

def localVolumeAffineCoordinates (x : LocalBlowup) (v : E4) : ℂ × ℂ :=
  complexCoordinates (-selectedLocalChartShift x + v)

theorem localVolumeAffineCoordinates_hasFDerivAt (x : LocalBlowup) (v : E4) :
    HasFDerivAt (localVolumeAffineCoordinates x) complexCoordinates.toContinuousLinearMap v := by
  have h := complexCoordinates.hasFDerivAt.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).const_add (-selectedLocalChartShift x))
  change HasFDerivAt (localVolumeAffineCoordinates x) _ v at h
  simpa only [ContinuousLinearMap.comp_id] using h

/-- The actual old local chart and the native chart have this literal affine inverse square. -/
theorem globalLocalVolume_coordinate_data (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (v : E4)
    (hv : v ∈ ((globalLocalChart d y x).extend (𝓡∂ 4)).target) :
    localVolumeAffineCoordinates x.val v ∈ (globalCompactFormNativeChart d y (localVolumeNativeChoice x.val)).target ∧
      ((globalLocalChart d y x).extend (𝓡∂ 4)).symm v =
        (globalCompactFormNativeChart d y (localVolumeNativeChoice x.val)).symm (localVolumeAffineCoordinates x.val v) := by
  have hv' := hv
  rw [OpenPartialHomeomorph.extend_target] at hv'
  let z := (chartAt (EuclideanHalfSpace 4) x).symm ((𝓡∂ 4).symm v)
  have hz : z.val = (compactFormLocalChart (localVolumeNativeChoice x.val)).symm (localVolumeAffineCoordinates x.val v) := by
    rw [localVolumeNativeChoice_chart]
    change ((chartAt (EuclideanHalfSpace 4) x).symm ((𝓡∂ 4).symm v)).val = _
    rw [open_halfspace_chart_inverse_val x ((𝓡∂ 4).symm v) hv'.1]
    exact selectedLocalHalfspace_inverse x.val v hv'.2
  have ht : localVolumeAffineCoordinates x.val v ∈ (compactFormLocalChart (localVolumeNativeChoice x.val)).target := by
    rw [localVolumeNativeChoice_chart, selectedComplexChart_target_univ]
    exact mem_univ _
  have hzsrc : z.val ∈ (compactFormLocalChart (localVolumeNativeChoice x.val)).source := by
    rw [hz]
    exact (compactFormLocalChart (localVolumeNativeChoice x.val)).map_target ht
  have hsrc : globalLocalSiteInclusion d y z ∈
      (globalCompactFormNativeChart d y (localVolumeNativeChoice x.val)).source := by
    refine ⟨z,?_,rfl⟩
    simpa only [globalCompactFormRestrictedChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hzsrc
  have hvalue : globalCompactFormNativeChart d y (localVolumeNativeChoice x.val) (globalLocalSiteInclusion d y z) =
      localVolumeAffineCoordinates x.val v := by
    rw [globalCompactFormNativeChart_apply, hz]
    exact (compactFormLocalChart (localVolumeNativeChoice x.val)).right_inv ht
  constructor
  · rw [← hvalue]
    exact (globalCompactFormNativeChart d y (localVolumeNativeChoice x.val)).map_source hsrc
  · change globalLocalSiteInclusion d y z = _
    rw [← hvalue]
    exact ((globalCompactFormNativeChart d y (localVolumeNativeChoice x.val)).left_inv hsrc).symm

theorem globalLocalVolume_inverse_eventuallyEq (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (v : E4)
    (hv : v ∈ ((globalLocalChart d y x).extend (𝓡∂ 4)).target) :
    ((globalLocalChart d y x).extend (𝓡∂ 4)).symm =ᶠ[𝓝[range (𝓡∂ 4)] v]
      (globalCompactFormNativeChart d y (localVolumeNativeChoice x.val)).symm ∘ localVolumeAffineCoordinates x.val := by
  filter_upwards [globalExtendedChart_target_nhds d (.inr ⟨y,x⟩) v hv] with w hw
  exact (globalLocalVolume_coordinate_data d y x w hw).2

end KnotHolonomy.Dots.Development.ImmersedCobordism

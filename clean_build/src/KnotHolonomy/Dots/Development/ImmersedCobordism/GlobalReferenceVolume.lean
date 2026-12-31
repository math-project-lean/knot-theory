import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowdownVolume

/-! # A genuine global reference four-covector, positive in both native charts -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Actual physical blowdown volume plus compact nonnegative local corrections. -/
def globalReferenceFourVolume (d : ImmersedDisk K) (q : GlobalBlowup d) :
    (TangentSpace (𝓡∂ 4) q) [⋀^Fin 4]→L[ℝ] ℝ :=
  globalBlowdownVolume d q + ∑ y : ActualDoublePoint d, globalSiteVolumeCorrection d y q

theorem globalReferenceFourVolume_on_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    globalReferenceFourVolume d q = globalBlowdownVolume d q + globalSiteVolumeCorrection d y q := by
  unfold globalReferenceFourVolume
  congr 1
  apply Finset.sum_eq_single y
  · intro j _ hj
    exact globalSiteVolumeCorrection_other_site_zero d j y hj q hq
  · simp

theorem globalReferenceFourVolume_exterior (d : ImmersedDisk K) (q : globalExteriorOpen d) :
    globalReferenceFourVolume d (globalExteriorInclusion d q) =
      globalBlowdownVolume d (globalExteriorInclusion d q) := by
  unfold globalReferenceFourVolume
  have he : (∑ y : ActualDoublePoint d, globalSiteVolumeCorrection d y (globalExteriorInclusion d q)) = 0 :=
    Finset.sum_eq_zero (fun y _ => globalSiteVolumeCorrection_exterior_zero d y q)
  rw [he, add_zero]

def globalReferenceNativeDensity (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) : ℝ :=
  globalNativeAttachmentJacobian d y b v * Complex.normSq v.2 +
    localBlowupVolumeWeight (globalFormCutoffParameter d y) ((compactFormLocalChart b).symm v) *
      canonicalBlowupDensity v

theorem globalReferenceFourVolume_native_chart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    globalFourFormNativeChart d (globalReferenceFourVolume d) (globalCompactFormNativeChart d y b) v =
      globalReferenceNativeDensity d y b v • complexPairVolume := by
  have hmem := globalCompactFormNativeChart_source_subset d y b
    ((globalCompactFormNativeChart d y b).map_target hv)
  have hβ := globalBlowdownVolume_native_chart d y b v hv
  have hχ := globalSiteVolumeCorrection_native_chart d y b v hv
  apply ContinuousAlternatingMap.ext
  intro t
  rw [globalFourFormNativeChart, globalReferenceFourVolume_on_image d y _ hmem]
  change globalFourFormNativeChart d (globalBlowdownVolume d) (globalCompactFormNativeChart d y b) v t +
    globalFourFormNativeChart d (globalSiteVolumeCorrection d y) (globalCompactFormNativeChart d y b) v t = _
  rw [hβ,hχ]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, globalReferenceNativeDensity]
  ring

theorem compactFormLocalChart_physical_radius (b : Bool) (v : ℂ × ℂ) :
    blowupPhysicalRadiusSq ((compactFormLocalChart b).symm v) =
      (1 + Complex.normSq v.1) * Complex.normSq v.2 := by
  rw [blowupPhysicalRadiusSq_eq]
  cases b
  · exact northBlowupFrom_physical_radius_sq v
  · exact southBlowupFrom_physical_radius_sq v

theorem globalReferenceNativeDensity_pos (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    0 < globalReferenceNativeDensity d y b v := by
  unfold globalReferenceNativeDensity
  by_cases hu : v.2 = 0
  · have hr : blowupPhysicalRadiusSq ((compactFormLocalChart b).symm v) = 0 := by
      rw [compactFormLocalChart_physical_radius, hu, Complex.normSq_zero, mul_zero]
    have hw := localBlowupVolumeWeight_near_zero (globalFormCutoffParameter d y)
      (globalFormCutoffParameter_pos d y) ((compactFormLocalChart b).symm v)
      (by rw [hr]; exact (half_pos (globalFormCutoffParameter_pos d y)).le)
    rw [hu, Complex.normSq_zero, mul_zero, zero_add, hw, one_mul]
    exact canonicalBlowupDensity_pos v
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (globalNativeAttachmentJacobian_pos d y b v hv) (Complex.normSq_pos.mpr hu))
      (mul_nonneg (localBlowupVolumeWeight_bounds _ _).1 (canonicalBlowupDensity_pos v).le)

theorem globalReferenceFourVolume_native_positive (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    0 < globalFourFormNativeChart d (globalReferenceFourVolume d) (globalCompactFormNativeChart d y b) v complexPairRealBasis := by
  rw [globalReferenceFourVolume_native_chart d y b v hv,
    ContinuousAlternatingMap.smul_apply, complexPairVolume_basis]
  simpa only [smul_eq_mul, mul_one] using globalReferenceNativeDensity_pos d y b v hv

theorem globalReferenceFourVolume_ne_zero_on_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) : globalReferenceFourVolume d q ≠ 0 := by
  intro hz
  rcases globalCompactFormNativeCharts_cover_image d y q hq with hn | hs
  · have hp := globalReferenceFourVolume_native_positive d y false _
      ((globalCompactFormNativeChart d y false).map_source hn)
    unfold globalFourFormNativeChart at hp
    rw [(globalCompactFormNativeChart d y false).left_inv hn, hz] at hp
    simp at hp
  · have hp := globalReferenceFourVolume_native_positive d y true _
      ((globalCompactFormNativeChart d y true).map_source hs)
    unfold globalFourFormNativeChart at hp
    rw [(globalCompactFormNativeChart d y true).left_inv hs, hz] at hp
    simp at hp

end KnotHolonomy.Dots.Development.ImmersedCobordism

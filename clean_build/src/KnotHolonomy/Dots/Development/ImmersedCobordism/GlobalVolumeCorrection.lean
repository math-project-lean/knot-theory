import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupWedgeSquares

/-! # Actual compact local volume corrections on the unchanged global blow-up -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

/-- The nonnegative radial weight equals one near the exceptional sphere. -/
def localBlowupVolumeWeight (b : ℝ) (x : LocalBlowup) : ℝ := -localBlowupCutoff b x

theorem localBlowupVolumeWeight_bounds (b : ℝ) (x : LocalBlowup) :
    0 ≤ localBlowupVolumeWeight b x ∧ localBlowupVolumeWeight b x ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (2 * blowupPhysicalRadiusSq x / b - 1)
  have h1 := Real.smoothTransition.le_one (2 * blowupPhysicalRadiusSq x / b - 1)
  unfold localBlowupVolumeWeight localBlowupCutoff blowupRadialCutoff
  constructor <;> linarith

theorem localBlowupVolumeWeight_smooth (b : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (localBlowupVolumeWeight b) :=
  (localBlowupCutoff_smooth b).neg

theorem localBlowupVolumeWeight_near_zero (b : ℝ) (hb : 0 < b) (x : LocalBlowup)
    (hx : blowupPhysicalRadiusSq x ≤ b / 2) : localBlowupVolumeWeight b x = 1 := by
  unfold localBlowupVolumeWeight localBlowupCutoff
  rw [blowupRadialCutoff_near_zero b _ hb hx]
  ring

theorem localBlowupVolumeWeight_outside (b : ℝ) (hb : 0 < b) (x : LocalBlowup)
    (hx : b ≤ blowupPhysicalRadiusSq x) : localBlowupVolumeWeight b x = 0 := by
  unfold localBlowupVolumeWeight localBlowupCutoff
  rw [blowupRadialCutoff_outside b _ hb hx, neg_zero]

def globalSiteFourFormExtension (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (α : LocalBlowupFourForm) (q : GlobalBlowup d) :
    (TangentSpace (𝓡∂ 4) q) [⋀^Fin 4]→L[ℝ] ℝ :=
  if q ∈ globalLocalSiteImage d y then
    (α (globalFormSiteInverse d y q)).compContinuousLinearMap
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalFormSiteInverse d y) q)
  else 0

theorem globalSiteFourFormExtension_on_image (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (α : LocalBlowupFourForm) (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    globalSiteFourFormExtension d y α q =
      (α (globalFormSiteInverse d y q)).compContinuousLinearMap
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalFormSiteInverse d y) q) := by
  simp only [globalSiteFourFormExtension, hq, ite_true]

theorem globalSiteFourFormExtension_native_chart (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (α : LocalBlowupFourForm) (b : Bool) (v : ℂ × ℂ)
    (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    globalFourFormNativeChart d (globalSiteFourFormExtension d y α) (globalCompactFormNativeChart d y b) v =
      localBlowupFourFormChart α (compactFormLocalChart b).symm v := by
  have hmem := globalCompactFormNativeChart_source_subset d y b
    ((globalCompactFormNativeChart d y b).map_target hv)
  have hφ := ((globalCompactFormNativeChart_inverse_smooth d y b).contMDiffAt
    ((globalCompactFormNativeChart d y b).open_target.mem_nhds hv)).mdifferentiableAt (by simp)
  have hi := (globalFormSiteInverse_smoothAt d y _ hmem).mdifferentiableAt (by simp)
  have he : globalFormSiteInverse d y ∘ (globalCompactFormNativeChart d y b).symm =ᶠ[𝓝 v]
      (compactFormLocalChart b).symm := by
    filter_upwards [(globalCompactFormNativeChart d y b).open_target.mem_nhds hv] with w hw
    exact globalCompactFormNativeChart_inverse_coordinates d y b w hw
  have hc := mfderiv_comp v hi hφ
  rw [he.mfderiv_eq] at hc
  apply ContinuousAlternatingMap.ext
  intro t
  rw [globalFourFormNativeChart, globalSiteFourFormExtension_on_image d y α _ hmem]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [globalCompactFormNativeChart_inverse_coordinates d y b v hv]
  change α ((compactFormLocalChart b).symm v)
    (fun i => (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) (globalFormSiteInverse d y) ((globalCompactFormNativeChart d y b).symm v))
      ((mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (globalCompactFormNativeChart d y b).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (t i)))) =
    α ((compactFormLocalChart b).symm v)
      (fun i => (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (compactFormLocalChart b).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (t i)))
  congr 1
  funext i
  exact (congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (t i))) hc).symm

def globalSiteVolumeCorrection (d : ImmersedDisk K) (y : ActualDoublePoint d) : GlobalBlowupFourForm d :=
  globalSiteFourFormExtension d y (fun x =>
    localBlowupVolumeWeight (globalFormCutoffParameter d y) x • canonicalLocalBlowupVolume x)

theorem globalSiteVolumeCorrection_native_chart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : ℂ × ℂ) (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    globalFourFormNativeChart d (globalSiteVolumeCorrection d y) (globalCompactFormNativeChart d y b) v =
      (localBlowupVolumeWeight (globalFormCutoffParameter d y) ((compactFormLocalChart b).symm v) *
        canonicalBlowupDensity v) • complexPairVolume := by
  rw [globalSiteVolumeCorrection, globalSiteFourFormExtension_native_chart d y _ b v hv]
  have he : localBlowupFourFormChart canonicalLocalBlowupVolume (compactFormLocalChart b).symm v =
      canonicalBlowupDensity v • complexPairVolume := by
    cases b
    · exact canonicalLocalBlowupVolume_north_chart v
    · exact canonicalLocalBlowupVolume_south_chart v
  apply ContinuousAlternatingMap.ext
  intro t
  have ht := congrArg (fun A => A t) he
  change localBlowupVolumeWeight (globalFormCutoffParameter d y) ((compactFormLocalChart b).symm v) *
    localBlowupFourFormChart canonicalLocalBlowupVolume (compactFormLocalChart b).symm v t = _
  rw [ht]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

theorem globalSiteVolumeCorrection_outside_region (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hn : q ∉ globalFormSiteRegion d y) : globalSiteVolumeCorrection d y q = 0 := by
  unfold globalSiteVolumeCorrection globalSiteFourFormExtension
  split_ifs with hq
  · have hlarge := globalFormSiteInverse_large_outside_region d y q hq hn
    have hr := (globalFormSupportRadius_properties d y).1
    have hsq : globalFormCutoffParameter d y ≤ blowupPhysicalRadiusSq (globalFormSiteInverse d y q) := by
      rw [blowupPhysicalRadiusSq_eq]
      unfold globalFormCutoffParameter
      nlinarith
    dsimp only
    rw [localBlowupVolumeWeight_outside _ (globalFormCutoffParameter_pos d y) _ hsq, zero_smul]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  · rfl

theorem globalSiteVolumeCorrection_zero_neighborhood (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hn : q ∉ globalFormSiteRegion d y) :
    ∀ᶠ z in 𝓝 q, globalSiteVolumeCorrection d y z = 0 := by
  filter_upwards [(globalFormSiteRegion_isCompact d y).isClosed.isOpen_compl.mem_nhds hn] with z hz
  exact globalSiteVolumeCorrection_outside_region d y z hz

theorem globalSiteVolumeCorrection_exterior_zero (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : globalExteriorOpen d) : globalSiteVolumeCorrection d y (globalExteriorInclusion d q) = 0 := by
  apply globalSiteVolumeCorrection_outside_region
  intro h
  exact Set.disjoint_left.mp (globalFormSiteRegion_disjoint_exterior d y) h ⟨q,rfl⟩

theorem globalSiteVolumeCorrection_other_site_zero (d : ImmersedDisk K) (i j : ActualDoublePoint d)
    (hij : i ≠ j) (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d j) :
    globalSiteVolumeCorrection d i q = 0 := by
  have hi : q ∉ globalLocalSiteImage d i := fun h =>
    Set.disjoint_left.mp (globalLocalSiteImages_disjoint d i j hij) h hq
  simp only [globalSiteVolumeCorrection, globalSiteFourFormExtension, hi, ite_false]

end KnotHolonomy.Dots.Development.ImmersedCobordism

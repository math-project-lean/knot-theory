import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalVolumeLocalOrientation

/-! # Smoothness and nonvanishing of the actual reference four-volume -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

theorem physicalFourVolume_det (L : E4 →L[ℝ] E4) :
    physicalFourVolume (L ∘ (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) = LinearMap.det L.toLinearMap := by
  rw [physicalFourVolume_map, physicalFourVolume_basis, mul_one]

theorem physicalFourVolume_determinant_smooth :
    ContDiff ℝ ∞ (fun L : E4 →L[ℝ] E4 => LinearMap.det L.toLinearMap) := by
  have hs : ContDiff ℝ ∞ (fun L : E4 →L[ℝ] E4 =>
      physicalFourVolume (fun i => L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i))) :=
    physicalFourVolume.toContinuousMultilinearMap.contDiff.comp
      (contDiff_pi.mpr (fun _ => contDiff_id.clm_apply contDiff_const))
  convert hs using 1
  funext L
  exact (physicalFourVolume_det L).symm

theorem compactFormLocalChart_inverse_smooth (b : Bool) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (compactFormLocalChart b).symm := by
  cases b
  · exact northBlowupFrom_smooth
  · exact southBlowupFrom_smooth

theorem globalNativeAttachmentJacobian_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    ContDiff ℝ ∞ (globalNativeAttachmentJacobian d y b) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ (normalizedSiteChart (disjointDoublePointSites d y))) :=
    (normalizedSiteChart_smooth _).fderiv_right (by simp)
  have hr : ContDiff ℝ ∞ (realBlowdown ∘ (compactFormLocalChart b).symm) :=
    (realBlowdown_smooth.comp (compactFormLocalChart_inverse_smooth b)).contDiff
  exact physicalFourVolume_determinant_smooth.comp (hf.comp hr)

theorem globalReferenceNativeDensity_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    ContDiff ℝ ∞ (globalReferenceNativeDensity d y b) := by
  have hw : ContDiff ℝ ∞ (localBlowupVolumeWeight (globalFormCutoffParameter d y) ∘ (compactFormLocalChart b).symm) :=
    ((localBlowupVolumeWeight_smooth _).comp (compactFormLocalChart_inverse_smooth b)).contDiff
  exact ((globalNativeAttachmentJacobian_smooth d y b).mul (complex_normSq_smooth.comp contDiff_snd)).add
    (hw.mul canonicalBlowupDensity_smooth)

theorem globalReferenceFourVolume_native_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    ContDiffOn ℝ ∞ (globalFourFormNativeChart d (globalReferenceFourVolume d) (globalCompactFormNativeChart d y b))
      (globalCompactFormNativeChart d y b).target := by
  apply ((globalReferenceNativeDensity_smooth d y b).smul contDiff_const).contDiffOn.congr
  intro v hv
  exact globalReferenceFourVolume_native_chart d y b v hv

theorem globalReferenceFourVolume_exterior_smooth (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    ContDiffOn ℝ ∞ (globalFourFormExtendedChart d (globalReferenceFourVolume d) (.inl a))
      ((globalExteriorChart d a).extend (𝓡∂ 4)).target := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ (oldShellAmbientChartAt d a.val).ambient.symm)
      (oldShellAmbientChartAt d a.val).ambient.target :=
    (oldShellAmbientChartAt d a.val).smooth_symm.fderiv_of_isOpen
      (oldShellAmbientChartAt d a.val).ambient.open_target (by simp)
  have hd : ContDiffOn ℝ ∞ (orientationDensity (oldShellAmbientChartAt d a.val))
      ((globalExteriorChart d a).extend (𝓡∂ 4)).target :=
    (physicalFourVolume_determinant_smooth.comp_contDiffOn hf).mono
      (globalExteriorChart_extended_target_subset d a)
  apply (hd.smul contDiffOn_const).congr
  intro v hv
  exact globalReferenceFourVolume_exterior_chart d a v hv

theorem globalReferenceFourVolume_local_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) :
    ContDiffOn ℝ ∞ (globalFourFormExtendedChart d (globalReferenceFourVolume d) (.inr ⟨y,x⟩))
      ((globalLocalChart d y x).extend (𝓡∂ 4)).target := by
  have hg : ContDiff ℝ ∞ (localVolumeAffineCoordinates x.val) :=
    complexCoordinates.contDiff.comp (contDiff_const.add contDiff_id)
  apply (((globalReferenceNativeDensity_smooth d y (localVolumeNativeChoice x.val)).comp hg).smul
    contDiff_const).contDiffOn.congr
  intro v hv
  exact globalReferenceFourVolume_local_chart d y x v hv

/-- Smooth actual chart coefficients on the complete unchanged global atlas. -/
theorem globalReferenceFourVolume_smooth_charts (d : ImmersedDisk K) (a : GlobalBlowupPieces d) :
    ContDiffOn ℝ ∞ (globalFourFormExtendedChart d (globalReferenceFourVolume d) a)
      ((globalPieceChart d a).extend (𝓡∂ 4)).target := by
  cases a with
  | inl a => exact globalReferenceFourVolume_exterior_smooth d a
  | inr a => exact globalReferenceFourVolume_local_smooth d a.1 a.2

theorem globalReferenceFourVolume_ne_zero (d : ImmersedDisk K) (q : GlobalBlowup d) :
    globalReferenceFourVolume d q ≠ 0 := by
  intro hz
  obtain ⟨a,rfl⟩ := globalBlowupQuotient_surjective d q
  have hx := globalPieceChart_mem_source d a
  have hx' : globalBlowupQuotient d a ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).source := by
    simpa only [OpenPartialHomeomorph.extend_source] using hx
  have ht := ((globalPieceChart d a).extend (𝓡∂ 4)).map_source hx'
  have hp := globalReferenceFourVolume_orientation d a _ ht
  unfold globalFourFormExtendedChart at hp
  rw [((globalPieceChart d a).extend (𝓡∂ 4)).left_inv hx', hz] at hp
  simp at hp

end KnotHolonomy.Dots.Development.ImmersedCobordism

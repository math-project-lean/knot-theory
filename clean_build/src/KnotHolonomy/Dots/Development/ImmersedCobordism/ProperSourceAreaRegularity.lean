import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperSourceBoundaryArea

/-! # Genuine smooth source area in the actual old boundary atlas -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

theorem physicalSourceArea_det (L : E2 →L[ℝ] E2) :
    physicalSourceArea (L ∘ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) = LinearMap.det L.toLinearMap := by
  rw [physicalSourceArea_map, physicalSourceArea_basis, mul_one]

theorem physicalSourceArea_determinant_smooth :
    ContDiff ℝ ∞ (fun L : E2 →L[ℝ] E2 => LinearMap.det L.toLinearMap) := by
  have hs : ContDiff ℝ ∞ (fun L : E2 →L[ℝ] E2 =>
      physicalSourceArea (fun i => L ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i))) :=
    physicalSourceArea.toContinuousMultilinearMap.contDiff.comp
      (contDiff_pi.mpr (fun _ => contDiff_id.clm_apply contDiff_const))
  convert hs using 1
  funext L
  exact (physicalSourceArea_det L).symm

theorem properSourceReferenceArea_smooth_charts (d : ImmersedDisk K) (p : PuncturedSource d) :
    ContDiffOn ℝ ∞ (properSourceTwoFormExtended d (properSourceReferenceArea d) p) (extChartAt (𝓡∂ 2) p).target := by
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ (properSourceAmbientChartAt d p).ambient.symm)
      (properSourceAmbientChartAt d p).ambient.target :=
    (properSourceAmbientChartAt d p).smooth_symm.fderiv_of_isOpen
      (properSourceAmbientChartAt d p).ambient.open_target (by simp)
  have hd : ContDiffOn ℝ ∞ (orientationDensity (properSourceAmbientChartAt d p)) (extChartAt (𝓡∂ 2) p).target :=
    (physicalSourceArea_determinant_smooth.comp_contDiffOn hf).mono (properSourceExtended_target_ambient d p)
  apply (hd.smul contDiffOn_const).congr
  intro v hv
  exact properSourceReferenceArea_extended d p v hv

theorem properSourceReferenceArea_sheet_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    ContDiffOn ℝ ∞ (properSourceTwoFormChart d (properSourceReferenceArea d) (sourceSheetComplexChart d y b).symm)
      (sourceSheetComplexChart d y b).target := by
  apply contDiffOn_const.congr
  intro u hu
  exact properSourceReferenceArea_sheet d y b u hu

end KnotHolonomy.Dots.Development.ImmersedCobordism

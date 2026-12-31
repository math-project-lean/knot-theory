import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalFourFormRatio

/-! # Actual top-form coefficients and the unique intrinsic scalar ratio -/
noncomputable section
open Set Manifold
open scoped Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

def globalFourFormNativeCoefficient (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (e : OpenPartialHomeomorph (GlobalBlowup d) (ℂ × ℂ)) (v : ℂ × ℂ) : ℝ :=
  globalFourFormNativeChart d α e v complexPairRealBasis

def globalFourFormExtendedCoefficient (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (a : GlobalBlowupPieces d) (v : E4) : ℝ :=
  globalFourFormExtendedChart d α a v (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

theorem globalFourFormNativeCoefficient_ratio (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (y : ActualDoublePoint d) (b : Bool) (v : ℂ × ℂ)
    (hv : v ∈ (globalCompactFormNativeChart d y b).target) :
    globalFourFormNativeCoefficient d α (globalCompactFormNativeChart d y b) v =
      globalBlowupFourFormRatio d ((globalCompactFormNativeChart d y b).symm v)
        (α ((globalCompactFormNativeChart d y b).symm v)) * globalReferenceNativeDensity d y b v := by
  have h := congrArg (fun A => (A.compContinuousLinearMap
    (globalFormChartTangent d (globalCompactFormNativeChart d y b).symm v)) complexPairRealBasis)
      (globalBlowupFourFormRatio_smul d ((globalCompactFormNativeChart d y b).symm v)
        (α ((globalCompactFormNativeChart d y b).symm v)))
  change globalFourFormNativeCoefficient d α (globalCompactFormNativeChart d y b) v =
    globalBlowupFourFormRatio d ((globalCompactFormNativeChart d y b).symm v)
      (α ((globalCompactFormNativeChart d y b).symm v)) *
        globalFourFormNativeChart d (globalReferenceFourVolume d) (globalCompactFormNativeChart d y b) v complexPairRealBasis at h
  rw [globalReferenceFourVolume_native_chart d y b v hv, ContinuousAlternatingMap.smul_apply, complexPairVolume_basis] at h
  simpa only [smul_eq_mul, mul_one] using h

theorem globalFourFormExtendedCoefficient_ratio (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (a : GlobalBlowupPieces d) (v : E4) :
    globalFourFormExtendedCoefficient d α a v =
      globalBlowupFourFormRatio d (((globalPieceChart d a).extend (𝓡∂ 4)).symm v)
        (α (((globalPieceChart d a).extend (𝓡∂ 4)).symm v)) *
          globalFourFormExtendedCoefficient d (globalReferenceFourVolume d) a v := by
  have h := congrArg (fun A => (A.compContinuousLinearMap (globalExtendedChartTangent d a v))
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
      (globalBlowupFourFormRatio_smul d (((globalPieceChart d a).extend (𝓡∂ 4)).symm v)
        (α (((globalPieceChart d a).extend (𝓡∂ 4)).symm v)))
  exact h

theorem globalFourFormExtendedCoefficient_exterior (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (a : globalExteriorOpen d) (v : E4)
    (hv : v ∈ ((globalExteriorChart d a).extend (𝓡∂ 4)).target) :
    globalFourFormExtendedCoefficient d α (.inl a) v =
      globalBlowupFourFormRatio d (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v)
        (α (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v)) *
          orientationDensity (oldShellAmbientChartAt d a.val) v := by
  rw [globalFourFormExtendedCoefficient_ratio]
  have he : globalFourFormExtendedCoefficient d (globalReferenceFourVolume d) (.inl a) v =
      orientationDensity (oldShellAmbientChartAt d a.val) v := by
    rw [globalFourFormExtendedCoefficient, globalReferenceFourVolume_exterior_chart d a v hv,
      ContinuousAlternatingMap.smul_apply, physicalFourVolume_basis, smul_eq_mul, mul_one]
  rw [he]
  rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism

import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalVolumeLocalCoordinates

/-! # Actual local half-space pullbacks and their positive orientation -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalFourForm_tangent_cast (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (p q : GlobalBlowup d) (hpq : p = q) (t : Fin 4 → TangentSpace (𝓡∂ 4) q) :
    α p ((tangentSpaceCast (𝓡∂ 4) q p) ∘ t) = α q t := by
  subst q
  rfl

theorem globalFourFormExtendedChart_local_native (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) (v : E4)
    (hv : v ∈ ((globalLocalChart d y x).extend (𝓡∂ 4)).target) :
    globalFourFormExtendedChart d α (.inr ⟨y,x⟩) v =
      (globalFourFormNativeChart d α (globalCompactFormNativeChart d y (localVolumeNativeChoice x.val))
        (localVolumeAffineCoordinates x.val v)).compContinuousLinearMap complexCoordinates.toContinuousLinearMap := by
  let e := globalCompactFormNativeChart d y (localVolumeNativeChoice x.val)
  let g := localVolumeAffineCoordinates x.val
  let φ := ((globalLocalChart d y x).extend (𝓡∂ 4)).symm
  have hd := globalLocalVolume_coordinate_data d y x v hv
  have hg := localVolumeAffineCoordinates_hasFDerivAt x.val v
  have hφ := ((globalCompactFormNativeChart_inverse_smooth d y (localVolumeNativeChoice x.val)).contMDiffAt
    (e.open_target.mem_nhds hd.1)).mdifferentiableAt (by simp)
  have hu := (𝓡∂ 4).uniqueMDiffOn v ((globalLocalChart d y x).extend_target_subset_range hv)
  have hcomp := mfderiv_comp_mfderivWithin v hφ hg.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hu
  have hder := (globalLocalVolume_inverse_eventuallyEq d y x v hv).mfderivWithin_eq (I := 𝓘(ℝ, E4)) (I' := 𝓡∂ 4) hd.2
  have hgwithin := hg.hasFDerivWithinAt.fderivWithin ((𝓡∂ 4).uniqueDiffOn v ((globalLocalChart d y x).extend_target_subset_range hv))
  rw [hcomp, mfderivWithin_eq_fderivWithin, hgwithin] at hder
  apply ContinuousAlternatingMap.ext
  intro t
  change α (φ v) (fun i =>
    (mfderivWithin 𝓘(ℝ, E4) (𝓡∂ 4) φ (range (𝓡∂ 4)) v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (t i))) = _
  have ht : (fun i => (mfderivWithin 𝓘(ℝ, E4) (𝓡∂ 4) φ (range (𝓡∂ 4)) v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (t i))) =
      (tangentSpaceCast (𝓡∂ 4) (e.symm (g v)) (φ v)) ∘
        (fun i => globalFormChartTangent d e.symm (g v) (complexCoordinates (t i))) := by
    funext i
    have ht := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (t i))) hder
    change (mfderivWithin 𝓘(ℝ, E4) (𝓡∂ 4) φ (range (𝓡∂ 4)) v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (t i)) =
      (tangentSpaceCast (𝓡∂ 4) (e.symm (g v)) (φ v))
        ((mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) e.symm (g v))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g v)).symm
            (complexCoordinates ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm (t i)))))) at ht
    rw [ContinuousLinearEquiv.apply_symm_apply] at ht
    exact ht
  rw [ht, globalFourForm_tangent_cast d α (φ v) (e.symm (g v)) hd.2]
  rfl

theorem globalReferenceFourVolume_local_chart (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (v : E4)
    (hv : v ∈ ((globalLocalChart d y x).extend (𝓡∂ 4)).target) :
    globalFourFormExtendedChart d (globalReferenceFourVolume d) (.inr ⟨y,x⟩) v =
      globalReferenceNativeDensity d y (localVolumeNativeChoice x.val) (localVolumeAffineCoordinates x.val v) • physicalFourVolume := by
  rw [globalFourFormExtendedChart_local_native d _ y x v hv,
    globalReferenceFourVolume_native_chart d y _ _ (globalLocalVolume_coordinate_data d y x v hv).1]
  apply ContinuousAlternatingMap.ext
  intro t
  rfl

theorem globalReferenceFourVolume_local_orientation (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (v : E4)
    (hv : v ∈ ((globalLocalChart d y x).extend (𝓡∂ 4)).target) :
    0 < globalOrientationCoefficient d (.inr ⟨y,x⟩) v *
      globalFourFormExtendedChart d (globalReferenceFourVolume d) (.inr ⟨y,x⟩) v
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
  rw [globalReferenceFourVolume_local_chart d y x v hv, globalOrientationCoefficient_local,
    one_mul, ContinuousAlternatingMap.smul_apply, physicalFourVolume_basis, smul_eq_mul, mul_one]
  exact globalReferenceNativeDensity_pos d y _ _ (globalLocalVolume_coordinate_data d y x v hv).1

/-- Compatibility with every chart of the already proved global orientation, including the boundary. -/
theorem globalReferenceFourVolume_orientation (d : ImmersedDisk K) (a : GlobalBlowupPieces d)
    (v : E4) (hv : v ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target) :
    0 < globalOrientationCoefficient d a v * globalFourFormExtendedChart d (globalReferenceFourVolume d) a v
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
  cases a with
  | inl a => exact globalReferenceFourVolume_exterior_orientation d a v hv
  | inr a => exact globalReferenceFourVolume_local_orientation d a.1 a.2 v hv

end KnotHolonomy.Dots.Development.ImmersedCobordism

import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalReferenceVolume
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalOrientationCoefficients

/-! # Actual volume coefficient on the old exterior, including its boundaries -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

def globalExtendedChartTangent (d : ImmersedDisk K) (a : GlobalBlowupPieces d) (v : E4) :
    E4 →L[ℝ] TangentSpace (𝓡∂ 4) (((globalPieceChart d a).extend (𝓡∂ 4)).symm v) :=
  (mfderivWithin 𝓘(ℝ, E4) (𝓡∂ 4) ((globalPieceChart d a).extend (𝓡∂ 4)).symm
    (range (𝓡∂ 4)) v).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm.toContinuousLinearMap

def globalFourFormExtendedChart (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (a : GlobalBlowupPieces d) (v : E4) : E4 [⋀^Fin 4]→L[ℝ] ℝ :=
  (α (((globalPieceChart d a).extend (𝓡∂ 4)).symm v)).compContinuousLinearMap (globalExtendedChartTangent d a v)

theorem globalExtendedChart_target_nhds (d : ImmersedDisk K) (a : GlobalBlowupPieces d)
    (v : E4) (hv : v ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target) :
    ((globalPieceChart d a).extend (𝓡∂ 4)).target ∈ 𝓝[range (𝓡∂ 4)] v := by
  rw [OpenPartialHomeomorph.extend_target] at hv ⊢
  exact inter_mem (mem_nhdsWithin_of_mem_nhds
    (((globalPieceChart d a).open_target.preimage (𝓡∂ 4).continuous_symm).mem_nhds hv.1)) self_mem_nhdsWithin

/-- The chart differential is a genuine within-differential even on the old boundary. -/
theorem globalVector_extended_derivative (d : ImmersedDisk K) (a : GlobalBlowupPieces d)
    (f : GlobalBlowup d → E4) (v h : E4)
    (hv : v ∈ ((globalPieceChart d a).extend (𝓡∂ 4)).target)
    (hf : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, E4) f (((globalPieceChart d a).extend (𝓡∂ 4)).symm v)) :
    mvfderiv (𝓡∂ 4) f (((globalPieceChart d a).extend (𝓡∂ 4)).symm v)
      (globalExtendedChartTangent d a v h) =
      fderivWithin ℝ (f ∘ ((globalPieceChart d a).extend (𝓡∂ 4)).symm) (range (𝓡∂ 4)) v h := by
  have hm : globalPieceChart d a ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨a,rfl⟩
  have hφ := mdifferentiableWithinAt_extend_symm hm hv
  have hu := (𝓡∂ 4).uniqueMDiffOn v ((globalPieceChart d a).extend_target_subset_range hv)
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) v
  have hc := congrArg (fun L => L (e.symm h)) (mvfderiv_comp_mfderivWithin v hf hφ hu)
  rw [mvfderivWithin_eq_fderivWithin] at hc
  have hid : e.toContinuousLinearMap (e.symm h) = h := e.apply_symm_apply h
  change (fderivWithin ℝ (f ∘ ((globalPieceChart d a).extend (𝓡∂ 4)).symm) (range (𝓡∂ 4)) v)
    (e.toContinuousLinearMap (e.symm h)) = _ at hc
  rw [hid] at hc
  exact hc.symm

theorem globalBlowdown_exterior_extended_value (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (v : E4) (hv : v ∈ ((globalExteriorChart d a).extend (𝓡∂ 4)).target) :
    globalBlowdown d (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v) =
      (oldShellAmbientChartAt d a.val).ambient.symm v := by
  have hv' := hv
  rw [OpenPartialHomeomorph.extend_target] at hv'
  change (((chartAt (EuclideanHalfSpace 4) a).symm ((𝓡∂ 4).symm v)).val : E4) = _
  rw [open_halfspace_chart_inverse_val a ((𝓡∂ 4).symm v) hv'.1]
  have ht : v ∈ (((oldShellAmbientChartAt d a.val).chart a.val).extend (𝓡∂ 4)).target := by
    rw [OpenPartialHomeomorph.extend_target]
    exact ⟨(chartAt (EuclideanHalfSpace 4) a.val).subtypeRestr_target_subset ⟨a⟩ hv'.1, hv'.2⟩
  exact coordinateInclusion_eq (oldShellAmbientChartAt d a.val) a.val ht

theorem globalBlowdown_exterior_extended_derivative (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (v : E4) (hv : v ∈ ((globalExteriorChart d a).extend (𝓡∂ 4)).target) :
    fderivWithin ℝ (globalBlowdown d ∘ ((globalExteriorChart d a).extend (𝓡∂ 4)).symm) (range (𝓡∂ 4)) v =
      fderiv ℝ (oldShellAmbientChartAt d a.val).ambient.symm v := by
  have he : globalBlowdown d ∘ ((globalExteriorChart d a).extend (𝓡∂ 4)).symm =ᶠ[𝓝[range (𝓡∂ 4)] v]
      (oldShellAmbientChartAt d a.val).ambient.symm := by
    filter_upwards [globalExtendedChart_target_nhds d (.inl a) v hv] with w hw
    exact globalBlowdown_exterior_extended_value d a w hw
  rw [he.fderivWithin_eq (globalBlowdown_exterior_extended_value d a v hv)]
  exact (((oldShellAmbientChartAt d a.val).smooth_symm.contDiffAt
    ((oldShellAmbientChartAt d a.val).ambient.open_target.mem_nhds
      (globalExteriorChart_extended_target_subset d a hv))).differentiableAt (by simp)).fderivWithin
        ((𝓡∂ 4).uniqueDiffOn v ((globalExteriorChart d a).extend_target_subset_range hv))

theorem globalReferenceFourVolume_exterior_chart (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (v : E4) (hv : v ∈ ((globalExteriorChart d a).extend (𝓡∂ 4)).target) :
    globalFourFormExtendedChart d (globalReferenceFourVolume d) (.inl a) v =
      orientationDensity (oldShellAmbientChartAt d a.val) v • physicalFourVolume := by
  apply ContinuousAlternatingMap.ext
  intro t
  unfold globalFourFormExtendedChart
  change (globalReferenceFourVolume d (globalExteriorInclusion d
    ((chartAt (EuclideanHalfSpace 4) a).symm ((𝓡∂ 4).symm v)))).compContinuousLinearMap
      (globalExtendedChartTangent d (.inl a) v) t = _
  rw [globalReferenceFourVolume_exterior]
  simp only [globalBlowdownVolume, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : mvfderiv (𝓡∂ 4) (globalBlowdown d)
      (((globalPieceChart d (.inl a)).extend (𝓡∂ 4)).symm v) ∘ globalExtendedChartTangent d (.inl a) v ∘ t =
      (fderiv ℝ (oldShellAmbientChartAt d a.val).ambient.symm v) ∘ t := by
    funext i
    rw [Function.comp_apply, Function.comp_apply,
      globalVector_extended_derivative d (.inl a) (globalBlowdown d) v (t i) hv
        ((globalBlowdown_smooth d _).mdifferentiableAt (by simp))]
    change (fderivWithin ℝ (globalBlowdown d ∘ ((globalExteriorChart d a).extend (𝓡∂ 4)).symm)
      (range (𝓡∂ 4)) v) (t i) = _
    rw [globalBlowdown_exterior_extended_derivative d a v hv]
    rfl
  change physicalFourVolume (mvfderiv (𝓡∂ 4) (globalBlowdown d)
      (((globalPieceChart d (.inl a)).extend (𝓡∂ 4)).symm v) ∘ globalExtendedChartTangent d (.inl a) v ∘ t) = _
  rw [he, physicalFourVolume_map]
  rfl

theorem physicalFourVolume_basis : physicalFourVolume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis = 1 := by
  rw [physicalFourVolume_apply]
  have he : (fun i j : Fin 4 => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j i) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    simp [EuclideanSpace.basisFun_apply, Matrix.one_apply]
  rw [he, Matrix.det_one]

theorem globalReferenceFourVolume_exterior_orientation (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (v : E4) (hv : v ∈ ((globalExteriorChart d a).extend (𝓡∂ 4)).target) :
    0 < globalOrientationCoefficient d (.inl a) v *
      globalFourFormExtendedChart d (globalReferenceFourVolume d) (.inl a) v
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
  rw [globalReferenceFourVolume_exterior_chart d a v hv, ContinuousAlternatingMap.smul_apply,
    physicalFourVolume_basis, smul_eq_mul, mul_one, globalOrientationCoefficient_exterior]
  exact mul_self_pos.mpr (orientationDensity_ne_zero _ (globalExteriorChart_extended_target_subset d a hv))

end KnotHolonomy.Dots.Development.ImmersedCobordism

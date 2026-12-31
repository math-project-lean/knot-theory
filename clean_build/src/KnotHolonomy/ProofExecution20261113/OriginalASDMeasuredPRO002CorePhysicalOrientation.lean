import KnotHolonomy.FullContracts20261013.Completion
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalVolumeRegularity

noncomputable section
open Set Function Filter Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CorePhysicalOrientation

variable {K : Representative} {disk : ImmersedDisk K}

/-- The actual extended-chart tangent and actual chart differential cancel.
This uses the original half-space atlas, including its within-derivative. -/
theorem same_global_chart_tangent_returns_the_original_vector
    (a : GlobalBlowupPieces disk) (p : GlobalBlowup disk)
    (hp : p ∈ (globalPieceChart disk a).source)
    (v : TangentSpace (𝓡∂ 4) p) :
    globalExtendedChartTangent disk a ((globalPieceChart disk a).extend (𝓡∂ 4) p)
      (mvfderiv (𝓡∂ 4) ((globalPieceChart disk a).extend (𝓡∂ 4)) p v) = v := by
  have he : globalPieceChart disk a ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1
      (GlobalBlowup disk) := IsManifold.subset_maximalAtlas ⟨a,rfl⟩
  have h := congrArg (fun L => L v)
    (mfderivWithin_extend_symm_comp_mfderiv_extend' he hp)
  calc
    _ = (ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 4) p)) v := by
      simpa only [globalExtendedChartTangent,mvfderiv,
        ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,TangentSpace] using h
    _ = v := rfl

/-- The original reference form in the original chart evaluates the very
same native frame after the actual chart differential. -/
theorem same_global_reference_volume_has_its_literal_chart_evaluation
    (a : GlobalBlowupPieces disk) (p : GlobalBlowup disk)
    (hp : p ∈ (globalPieceChart disk a).source)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) p) :
    globalFourFormExtendedChart disk (globalReferenceFourVolume disk) a
      ((globalPieceChart disk a).extend (𝓡∂ 4) p)
      (fun i => mvfderiv (𝓡∂ 4) ((globalPieceChart disk a).extend (𝓡∂ 4)) p (v i)) =
      globalReferenceFourVolume disk p v := by
  have hp' : p ∈ ((globalPieceChart disk a).extend (𝓡∂ 4)).source := by
    simpa only [OpenPartialHomeomorph.extend_source] using hp
  unfold globalFourFormExtendedChart
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,same_global_chart_tangent_returns_the_original_vector a p hp]
  exact congrArg (fun q : GlobalBlowup disk => globalReferenceFourVolume disk q v)
    (((globalPieceChart disk a).extend (𝓡∂ 4)).left_inv hp')

/-- Positivity of the fixed physical reference volume supplies the original
existential chart definition of PositiveAmbientFrame. No orientation is chosen. -/
theorem same_positive_physical_reference_frame_is_an_original_positive_frame
    (p : GlobalBlowup disk) (v : Fin 4 → TangentSpace (𝓡∂ 4) p)
    (hv : 0 < globalReferenceFourVolume disk p v) :
    Completion.PositiveAmbientFrame disk p v := by
  obtain ⟨a,ha⟩ := (actual_global_oriented_atlas disk).1 p
  refine ⟨a,ha,?_⟩
  let e := (globalPieceChart disk a).extend (𝓡∂ 4)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let w : Fin 4 → E4 := fun i => mvfderiv (𝓡∂ 4) e p (v i)
  let f := globalFourFormExtendedChart disk (globalReferenceFourVolume disk) a (e p)
  have hp' : p ∈ e.source := by
    simpa only [e,OpenPartialHomeomorph.extend_source] using ha
  have hCoeff : 0 < globalOrientationCoefficient disk a (e p) * f b :=
    globalReferenceFourVolume_orientation disk a (e p) (e.map_source hp')
  have hValue : 0 < f b * b.det w := by
    have hdet := congrArg (fun g => g w) (f.toAlternatingMap.eq_smul_basis_det b)
    have hf : 0 < f w := by
      simpa only [f,w,e,
        same_global_reference_volume_has_its_literal_chart_evaluation a p ha] using hv
    have heq : f w = f b * b.det w := by
      simpa only [AlternatingMap.smul_apply,smul_eq_mul,
        ContinuousAlternatingMap.coe_toAlternatingMap] using hdet
    rw [←heq]
    exact hf
  change 0 < globalOrientationCoefficient disk a (e p) * b.det w
  rcases mul_pos_iff.mp hCoeff with ⟨hc,hm⟩ | ⟨hc,hm⟩
  · rcases mul_pos_iff.mp hValue with ⟨_,hd⟩ | ⟨hn,_⟩
    · exact mul_pos hc hd
    · linarith
  · rcases mul_pos_iff.mp hValue with ⟨hn,_⟩ | ⟨_,hd⟩
    · linarith
    · exact mul_pos_of_neg_of_neg hc hd

/-- The original completion orientation is positive on every positive
physical core frame through its original ambientCore derivative. -/
theorem same_completion_orientation_is_positive_on_the_physical_core_frame
    (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (p : GlobalBlowup disk) (v : Fin 4 → TangentSpace (𝓡∂ 4) p),
      0 < globalReferenceFourVolume disk p v →
      0 < G.ambientOrientation.topForm (Completion.ambientCore disk p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore disk) p (v i)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p v hv
  exact G.ambientOrientation_core p v
    (same_positive_physical_reference_frame_is_an_original_positive_frame p v hv)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CorePhysicalOrientation

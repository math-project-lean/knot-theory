import P044ProjectedPullbackRegularity
import P044CompensatedReference

/-! Core and finite-end regularity of the literal projected ambient surface
curvature. All evaluations use actual source derivatives and original area. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold Topology MeasureTheory
open scoped Topology Manifold ContDiff Bundle
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ProjectedSurface
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261024.NativeProperSourceFrame
open KnotHolonomy.ContractRevision20261025.NativeNormalFullSurfaceIntegrability
open KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureThomForm
open P044Compensated P044ProjectedPullback
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : ChartedSpace (EuclideanHalfSpace 2) (PuncturedSource d) := puncturedSource_chartedSpace d

def projectedCoreForm (p : PuncturedSource d) :
    TangentSpace (modelWithCornersEuclideanHalfSpace 2) p [⋀^Fin 2]→L[ℝ] ℝ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  exact (actualProjectedCurvatureTwoForm S.completion S.bundle S.ambientReference hS.ambient_smooth
    (surfaceMap d (surfaceCore d p))
    (S.normalReduction.projection ⟨surfaceMap d (surfaceCore d p),S.normalReduction.contains_surface (mem_range_self (surfaceCore d p))⟩)).compContinuousLinearMap
      (mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 4) (surfaceMap d ∘ surfaceCore d) p)

def projectedCoreFrameDensity (p : PuncturedSource d) : ℝ :=
  projectedCoreForm S hS p (sourceCoordinateFrame d p)

theorem projectedCoreForm_apply (p : PuncturedSource d)
    (v : Fin 2 → TangentSpace (modelWithCornersEuclideanHalfSpace 2) p) :
    letI := S.completion.surfaceCharts
    projectedCoreForm S hS p v =
      physicalSurfaceProjectedCurvature S hS (surfaceCore d p)
        (fun i => mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 2) (surfaceCore d) p (v i)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  have hd := mfderiv_comp p
    (S.completion.surfaceEmbedding.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (S.completion.surfaceCore_smooth.mdifferentiable (by simp)).mdifferentiableAt
  unfold projectedCoreForm physicalSurfaceProjectedCurvature
  simp only [hd,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearMap.comp_apply]
  rfl

theorem projectedCoreFrameDensity_continuous : Continuous (projectedCoreFrameDensity S hS) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.surfaceCharts
  letI := S.completion.surfaceManifold
  have hf : ContMDiff (modelWithCornersEuclideanHalfSpace 2) (𝓡 4) ∞
      (surfaceMap d ∘ surfaceCore d) :=
    S.completion.surfaceEmbedding.contMDiff.comp S.completion.surfaceCore_smooth
  rw [continuous_iff_continuousAt]
  intro p
  have hc := projectedPullback_continuousAt_surface (modelWithCornersEuclideanHalfSpace 2)
    S.completion S.bundle S.normalReduction S.ambientReference hS.ambient_smooth
    hS.ambient_su2 hS.parallelReduction (surfaceMap d ∘ surfaceCore d) univ isOpen_univ
    (fun q _ => hf.contMDiffAt) p (mem_univ p) (surfaceCore d p) rfl
    (sourceCoordinateField d (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (sourceCoordinateField d (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    (sourceCoordinateField_smooth d _).contMDiffAt (sourceCoordinateField_smooth d _).contMDiffAt
  have heq : projectedCoreFrameDensity S hS =
      projectedPullback (modelWithCornersEuclideanHalfSpace 2)
        S.completion S.bundle S.normalReduction S.ambientReference hS.ambient_smooth
        (surfaceMap d ∘ surfaceCore d)
        (sourceCoordinateField d (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (sourceCoordinateField d (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
    funext q
    unfold projectedPullback projectedCoreFrameDensity projectedCoreForm
    simp only [Function.comp_apply]
    split_ifs with hq
    · let D := mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 4)
        (surfaceMap d ∘ surfaceCore d) q
      have heqv : (fun i : Fin 2 => D (sourceCoordinateFrame d q i)) =
          ![D (sourceCoordinateField d (EuclideanSpace.basisFun (Fin 2) ℝ 0) q),
            D (sourceCoordinateField d (EuclideanSpace.basisFun (Fin 2) ℝ 1) q)] := by
        funext i
        fin_cases i <;> rfl
      change (actualProjectedCurvatureTwoForm S.completion S.bundle S.ambientReference
        hS.ambient_smooth (surfaceMap d (surfaceCore d q))
        (S.normalReduction.projection ⟨_,hq⟩)) (fun i => D (sourceCoordinateFrame d q i)) = _
      rw [heqv]
      rfl
    · exact (hq (S.normalReduction.contains_surface (mem_range_self (surfaceCore d q)))).elim
  rwa [heq]

theorem projectedCoreDensity_eq_frame (p : PuncturedSource d) :
    surfaceCoreDensity S.completion (physicalSurfaceProjectedCurvature S hS) p =
      projectedCoreFrameDensity S hS p := by
  letI := S.completion.surfaceCharts
  change (physicalSurfaceProjectedCurvature S hS (surfaceCore d p)
    (fun i => mfderiv (modelWithCornersEuclideanHalfSpace 2) (𝓡 2) (surfaceCore d) p (sourceBasis p i))) /
    properSourceReferenceArea d p (sourceBasis p) = _
  rw [← projectedCoreForm_apply S hS p (sourceBasis p)]
  exact (properSourceFormRatio_any_frame d p (projectedCoreForm S hS p)
    (sourceBasis p) (properSourceReferenceArea_basis_ne_zero d p)).trans
    (sourceFormRatio_coordinateFrame d p (projectedCoreForm S hS p))

theorem physicalSurfaceProjectedCurvature_core_integrable :
    Integrable (surfaceCoreDensity S.completion (physicalSurfaceProjectedCurvature S hS))
      (properSourceAreaMeasure d) := by
  have heq : surfaceCoreDensity S.completion (physicalSurfaceProjectedCurvature S hS) =
      projectedCoreFrameDensity S hS := funext (projectedCoreDensity_eq_frame S hS)
  rw [heq]
  exact properSource_continuous_integrable d (projectedCoreFrameDensity_continuous S hS)
#print axioms physicalSurfaceProjectedCurvature_core_integrable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044ProjectedSurface

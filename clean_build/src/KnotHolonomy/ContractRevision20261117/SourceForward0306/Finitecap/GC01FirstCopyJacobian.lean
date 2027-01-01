import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01OriginalInteriorStandardReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Literal coordinate expression of the original first-copy inclusion.
The original F atlas and actual standard-coordinate double chart are retained. -/
def originalFirstCopyCoordinateMap (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact fun u => linearPostChart tangentNormalSplit4.symm
    (actualDoubleInteriorChart x d n hn true p)
    (inclusion (actualBoundary x d n hn) true
      ((extChartAt (modelWithCornersEuclideanHalfSpace 4) p).symm u))

theorem originalFirstCopyCoordinateMap_eq_id (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ u ∈ (extChartAt I p).target ∩ {z : EuclideanSpace ℝ (Fin 4) | 0 < z.ofLp 0},
      originalFirstCopyCoordinateMap x d n hn p u = u := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro u hu
  have hs : (extChartAt I p).symm u ∈ (chartAt (EuclideanHalfSpace 4) p).source :=
    (chartAt (EuclideanHalfSpace 4) p).symm.map_source hu.1.2
  have hb := actualChart_positive_inverse_interior x d n hn p u hu.1 hu.2
  change linearPostChart tangentNormalSplit4.symm (actualDoubleInteriorChart x d n hn true p)
    (inclusion (actualBoundary x d n hn) true ((extChartAt I p).symm u)) = u
  rw [originalInterior_standard_coordinates x d n hn true p _ ⟨hs,hb⟩]
  exact (extChartAt I p).right_inv hu.1

/-- Actual first-copy Jacobian is exactly identity, hence +1. This proves
relative positivity in these matched original coordinates; it does not
pretend that an unrelated original cap chart was globally positive. -/
theorem originalFirstCopyCoordinateMap_derivative (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ u ∈ (extChartAt I p).target ∩ {z : EuclideanSpace ℝ (Fin 4) | 0 < z.ofLp 0},
      fderiv ℝ (originalFirstCopyCoordinateMap x d n hn p) u =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro u hu
  have he : originalFirstCopyCoordinateMap x d n hn p =ᶠ[𝓝 u] (fun z => z) := by
    filter_upwards [(actualInteriorChart_target_open x d n hn p).mem_nhds hu] with z hz
    exact originalFirstCopyCoordinateMap_eq_id x d n hn p z hz
  exact ((hasFDerivAt_id u).congr_of_eventuallyEq he).fderiv

theorem originalFirstCopyCoordinateMap_det_pos (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ u ∈ (extChartAt I p).target ∩ {z : EuclideanSpace ℝ (Fin 4) | 0 < z.ofLp 0},
      (fderiv ℝ (originalFirstCopyCoordinateMap x d n hn p) u).toLinearMap.det = 1 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  dsimp only
  intro u hu
  rw [originalFirstCopyCoordinateMap_derivative x d n hn p u hu]
  exact LinearMap.det_id

#print axioms originalFirstCopyCoordinateMap_eq_id
#print axioms originalFirstCopyCoordinateMap_derivative
#print axioms originalFirstCopyCoordinateMap_det_pos
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

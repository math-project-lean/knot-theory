import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOriginalSignedAtlas
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOriginalBoundaryNormal
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility


open SourceCapAxisCoverCompatibility

open SourceActualCapCyclicCover SourceCapCoverChartReadback SourceActualBallSmoothAtlas






def actualOriginalEuclideanTransition (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i j : CapFilledCarrier x d n) (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let I := modelWithCornersEuclideanHalfSpace 4
  I (((capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)) (I.symm v))

theorem actualOriginalInteriorTransition_hasFDerivAt (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i j : CapFilledCarrier x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)).source)
    (hpos : 0 < z.val.ofLp 0) :
    HasFDerivAt (actualOriginalEuclideanTransition x d n hn i j)
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
        ((capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)) z) z.val := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let T := (capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)
  have hm := ((actualFilledChartAt_transition_smooth x d n hn i j z hz).contMDiffAt
    (T.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hd := hm.hasMFDerivAt.2
  change HasFDerivWithinAt (fun a : EuclideanSpace ℝ (Fin 4) => I (T (I.symm a)))
    (mfderiv I I T z) (range I) (I z) at hd
  have hmem : I z ∈ interior (range I) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hpos
  exact hd.hasFDerivAt (mem_interior_iff_mem_nhds.mp hmem)

set_option backward.isDefEq.respectTransparency false in
theorem actualOriginalInteriorTransition_canonical_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i j : CapFilledCarrier x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)).source)
    (hpos : 0 < z.val.ofLp 0) :
    let T := (capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)
    0 < actualFilledCoordinateCalibration x d n j (T z) *
      (fderiv ℝ (actualOriginalEuclideanTransition x d n hn i j) z.val).toLinearMap.det *
      actualFilledCoordinateCalibration x d n i z := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let T := (capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv I I T z
  have hd : HasFDerivAt (actualOriginalEuclideanTransition x d n hn i j) L z.val :=
    actualOriginalInteriorTransition_hasFDerivAt x d n hn i j z hz hpos
  have hdeq : fderiv ℝ (actualOriginalEuclideanTransition x d n hn i j) z.val = L := hd.fderiv
  have he := congrArg (fun M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
    actualFilledCoordinateCalibration x d n j (T z) * M.toLinearMap.det *
      actualFilledCoordinateCalibration x d n i z) hdeq
  exact lt_of_lt_of_eq (actualFilledChartAt_calibrated_positive x d n hn i j z hz) he.symm

#print axioms actualOriginalInteriorTransition_hasFDerivAt
#print axioms actualOriginalInteriorTransition_canonical_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

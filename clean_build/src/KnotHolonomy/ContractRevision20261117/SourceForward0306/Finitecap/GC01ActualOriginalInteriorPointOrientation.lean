import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOriginalInteriorOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualPointCalibrationNeighborhood
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarChartConjugacy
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








theorem actualOriginalInteriorTransition_point_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i j y : CapFilledCarrier x d n)
    (hi : y ∈ (capFilledChartAt x d n hn i).source)
    (hj : y ∈ (capFilledChartAt x d n hn j).source)
    (hpos : 0 < (capFilledChartAt x d n hn i y).val.ofLp 0) :
    letI := capFilledChartedSpace x d n hn
    0 < actualFilledPointCalibration x d n hn j y *
      (fderiv ℝ (actualOriginalEuclideanTransition x d n hn i j)
        (extChartAt (modelWithCornersEuclideanHalfSpace 4) i y)).toLinearMap.det *
      actualFilledPointCalibration x d n hn i y := by
  letI := capFilledChartedSpace x d n hn
  let ci := capFilledChartAt x d n hn i
  let cj := capFilledChartAt x d n hn j
  let T := ci.symm.trans cj
  have hleft : ci.symm (ci y) = y := ci.left_inv hi
  have hs : ci y ∈ T.source := ⟨ci.map_source hi,(congrArg (fun b => b ∈ cj.source) hleft).mpr hj⟩
  have hp := actualOriginalInteriorTransition_canonical_positive x d n hn i j (ci y) hs hpos
  have hv : T (ci y) = cj y := congrArg cj hleft
  dsimp only at hp
  have he := congrArg (fun z : EuclideanHalfSpace 4 => actualFilledCoordinateCalibration x d n j z *
    (fderiv ℝ (actualOriginalEuclideanTransition x d n hn i j) (ci y).val).toLinearMap.det *
      actualFilledCoordinateCalibration x d n i (ci y)) hv
  exact lt_of_lt_of_eq hp he

#print axioms actualOriginalInteriorTransition_point_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

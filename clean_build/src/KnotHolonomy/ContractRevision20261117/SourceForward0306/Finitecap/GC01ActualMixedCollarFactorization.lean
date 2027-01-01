import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOriginalInteriorOrientation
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







theorem actualOriginalEuclideanTransition_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i j y : CapFilledCarrier x d n)
    (hy : y ∈ (capFilledChartAt x d n hn i).source) :
    letI := capFilledChartedSpace x d n hn
    actualOriginalEuclideanTransition x d n hn i j
      (extChartAt (modelWithCornersEuclideanHalfSpace 4) i y) =
      extChartAt (modelWithCornersEuclideanHalfSpace 4) j y := by
  letI := capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let ci := capFilledChartAt x d n hn i
  let cj := capFilledChartAt x d n hn j
  change I (cj (ci.symm (I.symm (I (ci y))))) = I (cj y)
  rw [I.left_inv,ci.left_inv hy]

def actualMixedCollarFullCoordinateMap (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (q : CapFilledCarrier x d n)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) :
    EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  letI := capFilledChartedSpace x d n hn
  fun z => extChartAt (modelWithCornersEuclideanHalfSpace 4) q
    (γ (((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val,z.ofLp 0))

/-- Literal three-map factorization of SAME global collar coordinates:
original boundary change, produced local collar, original output chart change. -/
theorem actualMixedCollar_threeMap_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p k : actualBoundary x d n hn) (q : CapFilledCarrier x d n)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (z : EuclideanSpace ℝ (Fin 4))
    (hz : tangentialProjectCLM4 z ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn k)).source)
    (hy : γ (((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val,z.ofLp 0) ∈
      (capFilledChartAt x d n hn k.val).source) :
    actualMixedCollarFullCoordinateMap x d n hn p q γ z =
      actualOriginalEuclideanTransition x d n hn k.val q
        (actualCollarFullCoordinateMap x d n hn k γ (actualBoundaryChangeFull x d n hn p k z)) := by
  letI := capFilledChartedSpace x d n hn
  rw [actualCollar_coordinate_change_readback x d n hn p k γ z hz,
    actualOriginalEuclideanTransition_readback x d n hn k.val q _ hy]
  rfl

#print axioms actualOriginalEuclideanTransition_readback
#print axioms actualMixedCollar_threeMap_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

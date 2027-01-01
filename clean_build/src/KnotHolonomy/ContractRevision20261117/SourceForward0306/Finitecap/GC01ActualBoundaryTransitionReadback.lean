import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryModelDifferential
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





open SourceCapCoverAxisCompatibility



theorem actualBoundaryTransition_full_value (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : actualBoundary x d n hn) (u : Fin 3 → ℝ)
    (hu : u ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn q)).source) :
    ((capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val))
      (actualBoundaryModelInsert u) =
    actualBoundaryModelInsert
      (((actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn q)) u) := by
  letI := capFilledChartedSpace x d n hn
  let ep := actualBoundaryPartialChart x d n hn p
  let eq := actualBoundaryPartialChart x d n hn q
  let b := ep.symm u
  let ci := capFilledChartAt x d n hn p.val
  let cj := capFilledChartAt x d n hn q.val
  have hbp : b ∈ ep.source := ep.map_target hu.1
  have hpi : ci b.val = actualBoundaryModelInsert u :=
    (actualBoundaryPartialChart_forward_model x d n hn p b hbp).trans
      (congrArg actualBoundaryModelInsert (ep.right_inv hu.1))
  have hi : ci.symm (actualBoundaryModelInsert u) = b.val :=
    (congrArg ci.symm hpi).symm.trans (ci.left_inv hbp)
  exact (congrArg cj hi).trans (actualBoundaryPartialChart_forward_model x d n hn q b hu.2)

theorem actualBoundaryTransition_full_source (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : actualBoundary x d n hn) (u : Fin 3 → ℝ)
    (hu : u ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn q)).source) :
    actualBoundaryModelInsert u ∈
      ((capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val)).source := by
  letI := capFilledChartedSpace x d n hn
  let ep := actualBoundaryPartialChart x d n hn p
  let b := ep.symm u
  let ci := capFilledChartAt x d n hn p.val
  let cj := capFilledChartAt x d n hn q.val
  have hbp : b ∈ ep.source := ep.map_target hu.1
  have hpi : ci b.val = actualBoundaryModelInsert u :=
    (actualBoundaryPartialChart_forward_model x d n hn p b hbp).trans
      (congrArg actualBoundaryModelInsert (ep.right_inv hu.1))
  have hi : ci.symm (actualBoundaryModelInsert u) = b.val :=
    (congrArg ci.symm hpi).symm.trans (ci.left_inv hbp)
  refine ⟨(congrArg (fun y => y ∈ ci.target) hpi).mp (ci.map_source hbp),?_⟩
  exact (congrArg (fun w => w ∈ cj.source) hi).mpr hu.2

#print axioms actualBoundaryTransition_full_value
#print axioms actualBoundaryTransition_full_source
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

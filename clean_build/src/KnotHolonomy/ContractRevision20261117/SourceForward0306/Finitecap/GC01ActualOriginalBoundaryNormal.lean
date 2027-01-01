import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryNormalRow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualChartCalibrationFamily
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCoverOverlapOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualReverseMixedOrientation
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

theorem actualFilledChartAt_transition_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i j : CapFilledCarrier x d n) :
    let T := (capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)
    ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ T T.source := by
  cases i with
  | inl e =>
    cases j with
    | inl f => exact capCoverChartTransition_smoothOn x d n e f
    | inr q => exact capCoverAxisTransition_smoothOn x d n hn q e
  | inr p =>
    cases j with
    | inl f => exact capAxisCoverTransition_smoothOn x d n hn p f
    | inr q => exact capAxisChartTransition_smoothOn x d n hn p q

/-- The positive normal row is now instantiated on the SAME actual original
full-F chart transition at a SAME actual boundary point. Boundary zero and
source membership are proved from the original atlas, not supplied signs. -/
theorem actualOriginalBoundaryTransition_normal_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i j b : CapFilledCarrier x d n) (hb : b ∈ actualBoundary x d n hn)
    (hbi : b ∈ (capFilledChartAt x d n hn i).source)
    (hbj : b ∈ (capFilledChartAt x d n hn j).source) :
    let T := (capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)
    0 < actualHalfspaceNormalCovector T (capFilledChartAt x d n hn i b)
      (WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)) := by
  letI := capFilledChartedSpace x d n hn
  let ci := capFilledChartAt x d n hn i
  let cj := capFilledChartAt x d n hn j
  let T := ci.symm.trans cj
  have hi : ci.symm (ci b) = b := ci.left_inv hbi
  have hs : ci b ∈ T.source := ⟨ci.map_source hbi,(congrArg (fun w => w ∈ cj.source) hi).mpr hbj⟩
  have hz0 : (ci b).val.ofLp 0 = 0 := actualBoundary_normal_zero_in_chart x d n hn i b hb hbi
  have hj0 : (cj b).val.ofLp 0 = 0 := actualBoundary_normal_zero_in_chart x d n hn j b hb hbj
  have ht0 : (T (ci b)).val.ofLp 0 = 0 :=
    (congrArg (fun w : EuclideanHalfSpace 4 => w.val.ofLp 0) (congrArg cj hi)).trans hj0
  exact actualHalfspaceNormalCovector_positive T
    (actualFilledChartAt_transition_smooth x d n hn i j)
    (actualFilledChartAt_transition_smooth x d n hn j i) (ci b) hs hz0 ht0

#print axioms actualFilledChartAt_transition_smooth
#print axioms actualOriginalBoundaryTransition_normal_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

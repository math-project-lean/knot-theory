import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryOverlapSmooth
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





open SourceCapCoverAxisCompatibility


def actualBoundaryModelInsert (u : Fin 3 → ℝ) : EuclideanHalfSpace 4 :=
  (nativeBoundaryEuclideanHomeomorph.symm u).val

theorem actualBoundaryModelInsert_smooth :
    ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (modelWithCornersEuclideanHalfSpace 4) ∞
      actualBoundaryModelInsert :=
  smooth_model_of_coordinates (modelWithCornersSelf ℝ (Fin 3 → ℝ))
    (modelWithCornersEuclideanHalfSpace 4) actualBoundaryModelInsert tangentialInsertCLM4.contMDiff

theorem actualBoundaryModelInsert_tangent (u v : Fin 3 → ℝ) :
    (mfderiv (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (modelWithCornersEuclideanHalfSpace 4)
      actualBoundaryModelInsert u) v = tangentialInsertCLM4 v := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  have hi : ContMDiff I (modelWithCornersSelf ℝ E4) ∞ I := I.contMDiff
  have hc := ((hi (actualBoundaryModelInsert u)).mdifferentiableAt (by simp)).hasMFDerivAt.comp u
    ((actualBoundaryModelInsert_smooth u).mdifferentiableAt (by simp)).hasMFDerivAt
  have hr : HasMFDerivAt J (modelWithCornersSelf ℝ E4) tangentialInsertCLM4 u tangentialInsertCLM4 :=
    tangentialInsertCLM4.hasMFDerivAt
  have hl := congrArg (fun L => L v) hc.mfderiv
  have hh := congrArg (fun L => L v) hr.mfderiv
  have hil := congrArg (fun L => L ((mfderiv J I actualBoundaryModelInsert u) v))
    (actualModelInclusion_tangent I (actualBoundaryModelInsert u))
  exact hil.symm.trans (hl.symm.trans hh)

theorem actualBoundaryPartialChart_forward_insert (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p b : actualBoundary x d n hn)
    (hb : b ∈ (actualBoundaryPartialChart x d n hn p).source) :
    tangentialInsertCLM4 (actualBoundaryPartialChart x d n hn p b) =
      (modelWithCornersEuclideanHalfSpace 4) (capFilledChartAt x d n hn p.val b.val) := by
  letI := capFilledChartedSpace x d n hn
  apply (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).injective
  funext i
  cases i using Fin.cases with
  | zero => exact (actualBoundary_normal_zero_in_chart x d n hn p.val b.val b.property hb).symm
  | succ j => exact actualBoundaryPartialChart_forward x d n hn p b hb j

theorem actualBoundaryPartialChart_forward_model (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p b : actualBoundary x d n hn)
    (hb : b ∈ (actualBoundaryPartialChart x d n hn p).source) :
    capFilledChartAt x d n hn p.val b.val =
      actualBoundaryModelInsert (actualBoundaryPartialChart x d n hn p b) :=
  (modelWithCornersEuclideanHalfSpace 4).injective
    (actualBoundaryPartialChart_forward_insert x d n hn p b hb).symm

#print axioms actualBoundaryModelInsert_smooth
#print axioms actualBoundaryModelInsert_tangent
#print axioms actualBoundaryPartialChart_forward_insert
#print axioms actualBoundaryPartialChart_forward_model
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualModelTubeCoordinates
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


def actualModelTubeLinear (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (z : EuclideanHalfSpace 4) : E4 →ₗ[ℝ] E4 :=
  (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ E4)
    (actualModelTubeAmbient x d p) z).toLinearMap

theorem actualModelTube_tangent_chain (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) (v : E2 × E2) :
    (actualModelTubeLinear x d p (capFullModelEmbedding x d p a))
      ((mfderiv NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4)
        (fun b : CapSmoothFullDomain x d p => capFullModelEmbedding x d p b) a) v) =
    (mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
      (fun b : CapSmoothFullDomain x d p => (capLocalNativeTube x d p b).val) a) v := by
  have ha : a ∈ (capFullModelChart x d p).source := by
    rw [capFullModelChart_source]
    trivial
  have ht := (capFullModelChart x d p).map_source ha
  have hg := ((actualModelTubeAmbient_smoothOn x d p _ ht).contMDiffAt
    ((capFullModelChart x d p).open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have hc := hg.hasMFDerivAt.comp a
    ((capFullModelEmbedding_smooth x d p a).mdifferentiableAt (by simp)).hasMFDerivAt
  have he : (fun b : CapSmoothFullDomain x d p =>
      (capLocalNativeTube x d p b).val) =ᶠ[𝓝 a]
      (fun b : CapSmoothFullDomain x d p =>
        actualModelTubeAmbient x d p (capFullModelEmbedding x d p b)) :=
    Filter.Eventually.of_forall (fun b => (actualModelTubeAmbient_at_model x d p b).symm)
  exact (congrArg (fun L => L v) (hc.congr_of_eventuallyEq he).mfderiv).symm

theorem actualModelTube_linear_factor (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    (actualModelTubeLinear x d p (capFullModelEmbedding x d p a)).comp
      (actualFullModelLinear x d p a) = actualTubeAmbientLinear x d p a := by
  apply LinearMap.ext
  intro v
  exact actualModelTube_tangent_chain x d p a (nativeCapModelCoordinates.symm v)

theorem actualModelTube_det_factor (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    (actualModelTubeLinear x d p (capFullModelEmbedding x d p a)).det *
      (actualFullModelLinear x d p a).det = actualTubeAmbientJacobian x d p a := by
  exact (LinearMap.det_comp _ _).symm.trans
    (congrArg LinearMap.det (actualModelTube_linear_factor x d p a))

theorem actualModelTube_det_ne_zero (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    (actualModelTubeLinear x d p (capFullModelEmbedding x d p a)).det ≠ 0 := by
  intro hz
  have h := actualModelTube_det_factor x d p a
  rw [hz,zero_mul] at h
  exact actualTubeAmbientJacobian_ne_zero x d p a h.symm

#print axioms actualModelTube_tangent_chain
#print axioms actualModelTube_det_factor
#print axioms actualModelTube_det_ne_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

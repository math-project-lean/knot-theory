import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualProjectionJacobian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualAxisCalibrationModelReadback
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

theorem actualFullChartProjection_smoothAt (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0) :
    ContMDiffAt NativeCapProductModel (modelWithCornersSelf ℝ E4) ∞
      (actualFullChartProjectionAmbient x d n p) a := by
  have h := (actualOriginalTube_ambient_smooth x d p
    (capFullLocalProductCover x d n p a)).comp a
      (capFullLocalProductCover_smoothAt x d n p a ha)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun b =>
    congrArg Subtype.val (capBranchedProjection_chart x d n p b)))

def actualModelProjectionAmbient (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (z : EuclideanHalfSpace 4) : E4 :=
  actualFullChartProjectionAmbient x d n p ((capFullModelChart x d p).symm z)

theorem actualModelProjection_at_model (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    actualModelProjectionAmbient x d n p (capFullModelEmbedding x d p a) =
      actualFullChartProjectionAmbient x d n p a := by
  have ha : a ∈ (capFullModelChart x d p).source := by
    rw [capFullModelChart_source]
    trivial
  exact congrArg (actualFullChartProjectionAmbient x d n p)
    ((capFullModelChart x d p).left_inv ha)

theorem actualModelProjection_smoothAt (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (z : EuclideanHalfSpace 4) (hz : z ∈ (capFullModelChart x d p).target)
    (ha : ((capFullModelChart x d p).symm z).2.val ≠ 0) :
    ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ E4) ∞
      (actualModelProjectionAmbient x d n p) z :=
  (actualFullChartProjection_smoothAt x d n p _ ha).comp z
    (((capFullModelPartialDiffeomorph x d p).symm.contMDiffOn_toFun z hz).contMDiffAt
      ((capFullModelChart x d p).open_target.mem_nhds hz))

def actualModelProjectionLinear (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (z : EuclideanHalfSpace 4) : E4 →ₗ[ℝ] E4 :=
  (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ E4)
    (actualModelProjectionAmbient x d n p) z).toLinearMap

theorem actualModelProjection_tangent_chain (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0) (v : E2 × E2) :
    (actualModelProjectionLinear x d n p (capFullModelEmbedding x d p a))
      ((mfderiv NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4)
        (fun b : CapSmoothFullDomain x d p => capFullModelEmbedding x d p b) a) v) =
    (mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
      (actualFullChartProjectionAmbient x d n p) a) v := by
  have hs : a ∈ (capFullModelChart x d p).source := by
    rw [capFullModelChart_source]
    trivial
  have hi := (capFullModelChart x d p).left_inv hs
  have hn : ((capFullModelChart x d p).symm (capFullModelEmbedding x d p a)).2.val ≠ 0 :=
    fun h => ha ((congrArg (fun b => b.2.val) hi).symm.trans h)
  have hg := (actualModelProjection_smoothAt x d n p _
    ((capFullModelChart x d p).map_source hs) hn).mdifferentiableAt (by simp)
  have hc := hg.hasMFDerivAt.comp a
    ((capFullModelEmbedding_smooth x d p a).mdifferentiableAt (by simp)).hasMFDerivAt
  have he : (actualFullChartProjectionAmbient x d n p) =ᶠ[𝓝 a]
      (fun b : CapSmoothFullDomain x d p =>
        actualModelProjectionAmbient x d n p (capFullModelEmbedding x d p b)) :=
    Filter.Eventually.of_forall (fun b => (actualModelProjection_at_model x d n p b).symm)
  exact (congrArg (fun L => L v) (hc.congr_of_eventuallyEq he).mfderiv).symm

#print axioms actualFullChartProjection_smoothAt
#print axioms actualModelProjection_smoothAt
#print axioms actualModelProjection_tangent_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

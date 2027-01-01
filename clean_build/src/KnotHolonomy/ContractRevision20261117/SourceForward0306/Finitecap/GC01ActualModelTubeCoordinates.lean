import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFullModelJacobian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFixedTubeCenter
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

/-- The actual full tube written in its original H4 model chart. This is
smooth only on the actual model target, not a global extension hypothesis. -/
def actualModelTubeAmbient (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (z : EuclideanHalfSpace 4) : E4 :=
  (capLocalNativeTube x d p ((capFullModelChart x d p).symm z)).val

theorem actualModelTubeAmbient_smoothOn (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x) :
    ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ E4) ∞
      (actualModelTubeAmbient x d p) (capFullModelChart x d p).target := by
  exact (actualOriginalTube_ambient_smooth x d p).comp_contMDiffOn
    (capFullModelPartialDiffeomorph x d p).symm.contMDiffOn_toFun

theorem actualModelTubeAmbient_at_model (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    actualModelTubeAmbient x d p (capFullModelEmbedding x d p a) =
      (capLocalNativeTube x d p a).val := by
  have ha : a ∈ (capFullModelChart x d p).source := by
    rw [capFullModelChart_source]
    trivial
  exact congrArg (fun b => (capLocalNativeTube x d p b).val)
    ((capFullModelChart x d p).left_inv ha)

#print axioms actualModelTubeAmbient_smoothOn
#print axioms actualModelTubeAmbient_at_model
#check inTangentCoordinates_model_space
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

import KnotHolonomy.ContractRevision20261110.SourceNativeOutgoingProductMetric
import KnotHolonomy.ContractRevision20261110.SourceActualOutgoingNativeLift

/-! The literal complex-normal parameter of the original covered tube.
It maps into the actual native punctured source, with the original
positive exponential time. Its physical projection is exactly the map
already lifted to S.atlas; no substitute base map is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Bundle
open scoped Topology Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ContractRevision20261110.SourceNativeComplexTubeParameter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261109.SourceActualCapNativeFullMetric
open KnotHolonomy.ContractRevision20261109.SourceActualCapCoveredCollar
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open SourceOriginalEndTubeFrame SourceOriginalEndTubeOrientations
open SourceOriginalOutgoingNormalRatio SourceNativeComplexCover SourceNativeLiftCoordinates
open SourceNativeOutgoingProductMetric

abbrev NativeComplexVariables := Model 2 × ℂ

def nativeComplexPhase : NativeComplexVariables →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (Model 2) ℂ)

def complexNativeTime (z : Model 2) (hz : 0<z 1) (q : NativeComplexVariables) : PositiveTime :=
  (originalEndAngleTime z hz q.1).2

theorem complexNativeTime_smooth (z : Model 2) (hz : 0<z 1) :
    ContMDiff 𝓘(ℝ,NativeComplexVariables) 𝓘(ℝ,ℝ) ∞ (complexNativeTime z hz) :=
  (contMDiff_snd.comp (originalEndAngleTime_smooth z hz)).comp contDiff_fst.contMDiff
end KnotHolonomy.ContractRevision20261110.SourceNativeComplexTubeParameter

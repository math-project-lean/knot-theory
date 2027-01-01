import IncomingPhysicalOrbitCriterion
import OriginalGlobalCoverLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u
open SourceActualIncomingMetricRestriction001 SourceActualTwoCapComplement SourceActualIncomingMetricDeck001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingMetricDescent001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingNativeDeckIsotropy001
theorem actualIncoming_downstairsDistance_eq_filledOrbit (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS:S.GeometryConditions) (hn:0<n)
    (V:Set incomingCapBall) (ov:IsOpen V) (a b:incomingComplementOpen)
    (ha:incomingNativeBallMap n a.val∈V) (hb:incomingNativeBallMap n b.val∈V)
    :
    let I:=𝓘(ℝ,E4)
    let G:=incomingGlobalTensor x d S hn
    let prj:=incomingNativeBallMap n
    let dn:=actualIncomingNativeCapProjection n
    ambientIntrinsic I (incomingDownstairsTensor x d S hn) (Subtype.val ⁻¹' V) (dn a) (dn b)=
      finiteDeckDistance n (incomingMetricDeck n 1) (ambientIntrinsic I G (prj ⁻¹' V)) a.val b.val :=
  actualIncoming_orbitEquality_of_joinedCoverLift x d S hS hn V ov a b ha hb
    (fun _ h=>Incoming716.original_downstairs_joined_lift x d S hn hS _ h a rfl)
#print axioms actualIncoming_downstairsDistance_eq_filledOrbit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

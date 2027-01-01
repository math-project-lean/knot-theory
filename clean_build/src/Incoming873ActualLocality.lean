import Relative873NearbyPairs
import Incoming863CanonicalConsumer

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001





open SourceActualIncomingBallNative001 SourceOpenCollarGluing


open SourceActualIncomingMetricDeck001

open SourceActualIncomingGlobalMetric001
open SourceOpenInclusionSmooth001
theorem incoming873_actual_nearby_all_pairs (hn:0<n) (hS:S.GeometryConditions)
 (p:incomingCapBall) (U:Set incomingCapBall) (op:IsOpen U) (hp:p∈U) :
 ∃V:Set incomingCapBall,IsOpen V ∧ p∈V ∧ V⊆U ∧
 ∀B:Set incomingCapBall,U⊆B→∀a∈V,∀b∈V,
 ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) B a b=
 ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) U a b ∧
 ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) univ a b=
 ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) U a b := by
 letI:LocallyCompactSpace incomingCapBall:=incomingCapBall.isOpen.locallyCompactSpace
 exact relative873_nearby_all_pairs 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn)
  (incomingGlobalTensor_positive x d S hn)
  (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous p U op hp

theorem incoming873_same_L_chart_locality (hn:0<n) (hS:S.GeometryConditions)
 {a:axisPlane} {δ:ℝ} (L:C(axisBox a δ,IncomingNativeFilledSeam x d n))
 (q:axisBox a δ) (U:Set incomingCapBall) (op:IsOpen U)
 (hp:incoming773LiftPoint x d n (L q)∈U)
 (sub:U⊆range (fun z=>incoming773LiftPoint x d n (L z))) :
 ∃V:Set incomingCapBall,IsOpen V ∧ incoming773LiftPoint x d n (L q)∈V ∧ V⊆U ∧
 ∀a∈V,∀b∈V,
 ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn)
 (range (fun z=>incoming773LiftPoint x d n (L z))) a b=
 ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) U a b := by
 obtain ⟨V,ov,pv,vu,eq⟩:=incoming873_actual_nearby_all_pairs x d n S hn hS _ U op hp
 exact ⟨V,ov,pv,vu,fun a ha b hb=>(eq _ sub a ha b hb).1⟩
#print axioms incoming873_actual_nearby_all_pairs
#print axioms incoming873_same_L_chart_locality
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

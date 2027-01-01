import Incoming863ChartGeometry
import Incoming863ChartTensor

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
set_option linter.style.haveILetI false

def Incoming863PhysicalChart (hn:0<n) (center:incomingCapBall) : Prop :=
 ∃j:OpenPartialHomeomorph E4 incomingCapBall,
 j.source=(incomingCapBall:Set E4) ∧ j.target=univ ∧
 center.val∈j.source ∧ j center.val=center ∧
 (∀y∈j.source,Function.Injective (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) j y)) ∧
 (let J:E4→E4→L[ℝ] E4:=fun y=>mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) j y
  let G:E4→E4→L[ℝ] E4→L[ℝ] ℝ:=fun y=>((J y).precomp ℝ).comp ((incomingGlobalTensor x d S hn (j y)).comp (J y))
  ContDiffOn ℝ ∞ G j.source ∧
  (∀y∈j.source,∀v:E4,v≠0→0<G y v v))

theorem incoming863_physical_chart (hn:0<n) (hS:S.GeometryConditions) (center:incomingCapBall) :
 Incoming863PhysicalChart x d n S hn center := by
 let j:=incoming863InverseChart center
 obtain ⟨src,tgt,hc,atc,inj⟩:=incoming863_chart_geometry center
 refine ⟨j,src,tgt,hc,atc,inj,?_,?_⟩
 · exact incoming863_chart_tensor x d n S hn hS center
 · intro y hy v hv
   apply incomingGlobalTensor_positive x d S hn
   intro hz
   exact hv (inj y hy (hz.trans (map_zero _).symm))

theorem incoming863_same_L_chart (hn:0<n) (hS:S.GeometryConditions)
 {a:axisPlane} {δ:ℝ} (L:C(axisBox a δ,IncomingNativeFilledSeam x d n)) (q:axisBox a δ) :
 (incoming773LiftPoint x d n (L q)).val∈interior (incomingCapBall:Set E4) ∧
 Incoming863PhysicalChart x d n S hn (incoming773LiftPoint x d n (L q)) := by
 refine ⟨?_,incoming863_physical_chart x d n S hn hS _⟩
 rw [incomingCapBall.isOpen.interior_eq]
 exact (incoming773LiftPoint x d n (L q)).property
#print axioms incoming863_physical_chart
#print axioms incoming863_same_L_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

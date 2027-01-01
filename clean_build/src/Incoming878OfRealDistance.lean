import Inf878Nonempty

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
open GC03 GC06

theorem inf878_ofReal_transfer (P Q:ℝ→Prop) (eq:∀l,P l↔Q l) (ne:∃l,P l) :
 ENNReal.ofReal (sInf {l|P l}) = ⨅l:{t:ℝ//Q t},ENNReal.ofReal l.val := by
 have h:P=Q:=funext (fun l=>propext (eq l))
 subst Q
 exact inf878_ofReal_costs P ne

theorem incoming878_ofReal_actual_distance (hn:0<n) (center:incomingCapBall)
 (e:Coord 4≃L[ℝ]E4) (O:Set (Coord 4))
 (sub:O⊆(incoming872CoordinateChart center e).source)
 (a b:Coord 4) (ha:a∈O) (hb:b∈O)
 (ne:∃l,ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn)
  ((incoming872CoordinateChart center e) '' O)
  (incoming872CoordinateChart center e a) (incoming872CoordinateChart center e b) l) :
 let j:=incoming872CoordinateChart center e
 let G:=incomingGlobalTensor x d S hn
 let T:=fun y=>tensorMatrix (chart872Tensor 𝓘(ℝ,E4) G j y)
 ENNReal.ofReal (intrinsicBoxDistance T O a b)=ambientIntrinsic 𝓘(ℝ,E4) G (j '' O) (j a) (j b) := by
 intro j G T
 have iff:=incoming878_same_chart_cost_smoke x d n S hn center e O sub a b ha hb
 change ENNReal.ofReal (sInf {l|PiecewiseLength T O a b l})=⨅l:{t:ℝ//ambientPathLength 𝓘(ℝ,E4) G (j '' O) (j a) (j b) t},ENNReal.ofReal l.val
 exact inf878_ofReal_transfer _ _ iff ⟨ne.choose,(iff ne.choose).2 ne.choose_spec⟩
#print axioms incoming878_ofReal_actual_distance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

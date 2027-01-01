import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG03
import Incoming856Actual844Consumer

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
open Bundle
open scoped ContDiff
set_option maxHeartbeats 1500000

def incoming863InverseChart (center:incomingCapBall) : OpenPartialHomeomorph E4 incomingCapBall :=
 (openInclusionPartialDiffeomorph 𝓘(ℝ,E4) incomingCapBall center).symm.toOpenPartialHomeomorph

theorem incoming863_chart_geometry (center:incomingCapBall) :
 let j:=incoming863InverseChart center
 j.source=(incomingCapBall:Set E4) ∧ j.target=univ ∧
 center.val∈j.source ∧ j center.val=center ∧
 (∀y∈j.source,Function.Injective (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) j y)) := by
 intro j
 let e:=(openInclusionPartialDiffeomorph 𝓘(ℝ,E4) incomingCapBall center).symm
 have src:j.source=(incomingCapBall:Set E4) := openInclusionPartialDiffeomorph_target 𝓘(ℝ,E4) incomingCapBall center
 refine ⟨src,rfl,?_,openInclusionPartialDiffeomorph_inverse 𝓘(ℝ,E4) incomingCapBall center center,?_⟩
 · rw [src];exact center.property
 · intro y hy
   have md:OpenPartialHomeomorph.MDifferentiable 𝓘(ℝ,E4) 𝓘(ℝ,E4) j :=
    ⟨e.mdifferentiableOn (by simp),e.symm.mdifferentiableOn (by simp)⟩
   exact (md.mfderiv_bijective hy).1
#print axioms incoming863_chart_geometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

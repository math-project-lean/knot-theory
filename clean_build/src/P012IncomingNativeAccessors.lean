/- P012 fixed-radius/fixed-L replay against the hash-locked current GG05 inputs. Old C0 resynthesis wrappers and unused unavailable imports are omitted. -/
import P012IncomingSelected

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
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
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance p012IncomingNativeAccessor_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012IncomingNativeAccessor_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012IncomingNativeAccessor_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012IncomingNativeAccessor_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012IncomingNativeAccessor_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint KnotHolonomy.FullContracts20261013.ASDSectors
open Geometry.GP01
open Geometry.GG02.Native911
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm



set_option linter.defProp false
namespace P012IncomingSelection
variable {x d n S} {p : Completion.Surface d.disk} {a : axisPlane}
  (N : P012IncomingSelection x d S p a) (q₀ : axisBox a N.radius)

/-- Exact native chart domain from the same original D5 witness. -/
def nativeDomain : Set (GC03.Coord 4) := (N.nativePacket q₀).choose
def nativeProperties := (N.nativePacket q₀).choose_spec
def nativeFourCoordinates := (N.nativeProperties q₀).1
def nativeSmoothForward := (N.nativeProperties q₀).2.1
def nativeSmoothInverse := (N.nativeProperties q₀).2.2.1
def nativeOpenSource := (N.nativeProperties q₀).2.2.2.1
def nativeOpenTarget := (N.nativeProperties q₀).2.2.2.2.1
def nativeLeftInv := (N.nativeProperties q₀).2.2.2.2.2.1
def nativeRightInv := (N.nativeProperties q₀).2.2.2.2.2.2.1
def nativeSlots := (N.nativeProperties q₀).2.2.2.2.2.2.2.1
def nativeSignedJacobian := (N.nativeProperties q₀).2.2.2.2.2.2.2.2.1
def nativeClock := (N.nativeProperties q₀).2.2.2.2.2.2.2.2.2.1
def nativeAxisDeck := (N.nativeProperties q₀).2.2.2.2.2.2.2.2.2.2

/-- The literal native forward map, with no change to the selected root. -/
def nativeForward : Model 4 → incomingCapBall :=
  let es := original891SourceFrame
  let et := original891TargetFrame
  let s := fun q : axisBox a N.radius => es.symm (originalBoxPos q)
  let hs := es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a N.radius)
  let t := fun q : axisBox a N.radius => incoming773LiftPoint x d n (N.L q)
  let j := incoming872CoordinateChart (t q₀) et
  let E := Geometry.GG02.coordinate880Partial q₀ s hs t N.embedding j
  native895Forward es E j

/-- The true inverse already supplied by the same original native packet. -/
def nativeInverse : incomingCapBall → Model 4 :=
  let es := original891SourceFrame
  let et := original891TargetFrame
  let s := fun q : axisBox a N.radius => es.symm (originalBoxPos q)
  let hs := es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a N.radius)
  let t := fun q : axisBox a N.radius => incoming773LiftPoint x d n (N.L q)
  let j := incoming872CoordinateChart (t q₀) et
  let E := Geometry.GG02.coordinate880Partial q₀ s hs t N.embedding j
  native895Inverse es E j

end P012IncomingSelection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingSelection.nativeSmoothForward
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingSelection.nativeSmoothInverse
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingSelection.nativeSlots
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812.P012IncomingSelection.nativeClock

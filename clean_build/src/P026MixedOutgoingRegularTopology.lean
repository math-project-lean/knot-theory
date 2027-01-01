import P026MixedOutgoingData

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingRegularTopology
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Window812
open GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1000

open GG02.Reentry1002 GG02.Reentry1007 GG02.Outgoing809 GG02.OriginalWeight809
open GG02.Reentry1008 GG02.Reentry995 P012Original

open P026GG28RetainedGlobal Filter


open P026MixedOutgoingData
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {q : actual962FullPiece x d n}
  (A : FixedArrow x d n S hn β p bp q)

theorem regularSet_open : IsOpen A.regularSet :=
  isOpen_ne.preimage (normalProjection.continuous.comp A.gauge.symm.continuous)

theorem capPoint_continuousAt (u : E4) (hu : u ∈ A.base.source) :
    ContinuousAt A.capPoint u := by
  have hm := A.target (A.base.map_source hu)
  have hj := GG08Reentry1031.raw1031_source x d n S hn q (A.capGauge.symm (A.base u)) hm.1
  have inner : ContinuousAt (fun y => A.capGauge.symm (A.base y)) u :=
    A.capGauge.symm.continuous.continuousAt.comp (A.base.continuousAt hu)
  change ContinuousAt (fun y => actual962Chart x d n hn q (A.capGauge.symm (A.base y))) u
  exact ContinuousAt.comp (f := fun y => A.capGauge.symm (A.base y))
    ((actual962Chart x d n hn q).continuousAt hj) inner

def regularArgument (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet)
    (u : E4) : {w : E4 // w ∈ A.base.source ∧ w ∈ A.regularSet} := by
  classical
  exact if h : u ∈ A.base.source ∧ u ∈ A.regularSet then ⟨u,h⟩ else ⟨z,hz,hr⟩

theorem regularArgument_read (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet)
    (u : E4) (hu : u ∈ A.base.source ∧ u ∈ A.regularSet) :
    (regularArgument A z hz hr u).val = u := by
  simp only [regularArgument, dite_eq_left hu]

def sourceReader (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet) (u : E4) :
    OffAxisSource n (S.atlas.charts p).chart :=
  let a := regularArgument A z hz hr u
  (A.regularPair a.val a.property.1 a.property.2).source

def seamReader (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet) (u : E4) :
    regularInterior x d n :=
  let a := regularArgument A z hz hr u
  (A.regularPair a.val a.property.1 a.property.2).seam

theorem sourceReader_value (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet)
    (u : E4) (hu : u ∈ A.base.source ∧ u ∈ A.regularSet) :
    (sourceReader A z hz hr u).val = A.gauge.symm u := by
  have h := (A.regularPair (regularArgument A z hz hr u).val
    (regularArgument A z hz hr u).property.1 (regularArgument A z hz hr u).property.2).source_value
  exact h.trans (congrArg A.gauge.symm (regularArgument_read A z hz hr u hu))

theorem seamReader_cap (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet)
    (u : E4) (hu : u ∈ A.base.source ∧ u ∈ A.regularSet) :
    (seamReader A z hz hr u).val.val.2 = A.capPoint u := by
  have h := (A.regularPair (regularArgument A z hz hr u).val
    (regularArgument A z hz hr u).property.1 (regularArgument A z hz hr u).property.2).target_value
  exact h.trans (congrArg A.capPoint (regularArgument_read A z hz hr u hu))

theorem sourceReader_smoothAt (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet)
    (u : E4) (hu : u ∈ A.base.source ∧ u ∈ A.regularSet) :
    ContDiffAt ℝ ∞ (fun y => (sourceReader A z hz hr y).val) u := by
  have near : (fun y => (sourceReader A z hz hr y).val) =ᶠ[𝓝 u] A.gauge.symm := by
    filter_upwards [(A.base.open_source.inter (regularSet_open A)).mem_nhds hu] with y hy
    exact sourceReader_value A z hz hr y hy
  exact A.gauge.symm.contDiff.contDiffAt.congr_of_eventuallyEq near

theorem seamReader_continuousAt (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet)
    (u : E4) (hu : u ∈ A.base.source ∧ u ∈ A.regularSet) :
    ContinuousAt (seamReader A z hz hr) u := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  apply (outgoing792_fullSeam_capComponent_openEmbedding x d n).isEmbedding.isInducing.continuousAt_iff.mpr
  have near : (fun y => (seamReader A z hz hr y).val.val.2) =ᶠ[𝓝 u] A.capPoint := by
    filter_upwards [(A.base.open_source.inter (regularSet_open A)).mem_nhds hu] with y hy
    exact seamReader_cap A z hz hr y hy
  exact (capPoint_continuousAt A u hu.1).congr_of_eventuallyEq near

#print axioms capPoint_continuousAt
#print axioms seamReader_continuousAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingRegularTopology

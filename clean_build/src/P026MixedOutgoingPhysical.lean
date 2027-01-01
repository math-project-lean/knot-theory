import P026MixedOutgoingData
import P026MixedOutgoingRegular

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingPhysical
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


open P026MixedOutgoingData P026MixedOutgoingRegular GG26CanonicalFibre
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {q : actual962FullPiece x d n}
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (A : FixedArrow x d n S hn β p bp q)

local instance : NormedAddCommGroup (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace

def physicalForward (u : E4) (r : A.RegularPair u) : V S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel :=
  ((regularFrame x d n S hS hAb anchor r.seam).trans
    (equalityIsometry (Fiber S.bundle) r.base_eq)).trans
      ((S.atlas.charts p).fiberIsometry r.source)

theorem physicalForward_read (u : E4) (r : A.RegularPair u) (v : V S hS hAb anchor) :
    HEq (regularFrame x d n S hS hAb anchor r.seam v)
      (((S.atlas.charts p).fiberIsometry r.source).symm
        (physicalForward hS hAb anchor A u r v)) := by
  simp only [physicalForward, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, equalityIsometry_apply]
  exact (eqRec_heq r.base_eq _).symm

def regularEquiv (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    AdjointModel ≃ₗᵢ[ℝ] V S hS hAb anchor :=
  (physicalForward hS hAb anchor A u (A.regularPair u hu hr)).symm

theorem regularEquiv_read (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (v : V S hS hAb anchor) :
    HEq (regularFrame x d n S hS hAb anchor (A.regularPair u hu hr).seam v)
      (((S.atlas.charts p).fiberIsometry (A.regularPair u hu hr).source).symm
        ((regularEquiv hS hAb anchor A u hu hr).symm v)) :=
  physicalForward_read hS hAb anchor A u (A.regularPair u hu hr) v

theorem regularEquiv_eq_of_read (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (E : AdjointModel ≃ₗᵢ[ℝ] V S hS hAb anchor)
    (read : ∀ v, HEq (regularFrame x d n S hS hAb anchor (A.regularPair u hu hr).seam v)
      (((S.atlas.charts p).fiberIsometry (A.regularPair u hu hr).source).symm (E.symm v))) :
    regularEquiv hS hAb anchor A u hu hr = E := by
  have hi : (regularEquiv hS hAb anchor A u hu hr).symm = E.symm := by
    apply LinearIsometryEquiv.ext
    intro v
    apply ((S.atlas.charts p).fiberIsometry (A.regularPair u hu hr).source).symm.injective
    exact eq_of_heq ((regularEquiv_read hS hAb anchor A u hu hr v).symm.trans (read v))
  exact congrArg LinearIsometryEquiv.symm hi

def raw (u : E4) : AdjointModel →L[ℝ] V S hS hAb anchor := by
  classical
  exact if h : u ∈ A.base.source ∧ u ∈ A.regularSet then
    (regularEquiv hS hAb anchor A u h.1 h.2).toContinuousLinearEquiv.toContinuousLinearMap
  else (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap

theorem raw_regular (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    raw hS hAb anchor A u =
      (regularEquiv hS hAb anchor A u hu hr).toContinuousLinearEquiv.toContinuousLinearMap := by
  simp only [raw, dif_pos (And.intro hu hr)]

#print axioms physicalForward_read
#print axioms regularEquiv_eq_of_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingPhysical

import P026MixedOutgoingBase
import P026MixedOutgoingSelection
import P026MixedOutgoingPhysical
import P026MixedOutgoingAxisRead
import P026MixedOutgoingReference

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingAxisGlue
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

open P026MixedOutgoingBase P026MixedOutgoingSelection P026MixedOutgoingCompare
open GG02.Reentry1006 Filter GG25Axis

open P026MixedOutgoingData P026MixedOutgoingPhysical P026MixedOutgoingReference
open P026MixedOutgoingOperators P026MixedOutgoingAxisRead P026MixedOutgoingRegular
open GG28Construction P026GG28MixedPhysical GG26CanonicalFibre
variable {x d n S} [NeZero n] {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {q : actual962FullPiece x d n}
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)
  (A : FixedArrow x d n S hn β p bp q)

local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedSpace

include g D5 hPositive D20

theorem local_axis_exists (z : E4) (hz : z ∈ A.base.source)
    (axis : (retained809NormalizedChart x d n S hn β p bp).projection z ∈
      actualTwoCapDivisor x d S.completion) :
    ∃ G : LocalFibreExtension A.base.source A.regularSet (raw hS hAb anchor A) z,
      ContDiffOn ℝ ∞ (fun u => (G.equiv u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        G.domain := by
  classical
  obtain ⟨T,hp,Q,m,U,oU,zU,sub,box,reads⟩ := outgoing_axis_local_reference
    x d n S g β D5 hS hAb hPositive anchor D20 p bp q A.base A.smooth A.source A.target
      A.projection z hz axis
  subst p
  have bounds (u : E4) (hu : u ∈ U) :
      A.gauge.symm u ∈ outgoingSource x d S hS hAb anchor T :=
    selected_box_source x d n S hS hAb hPositive anchor D20 T g β Q _ (box u hu)
  let E : E4 → AdjointModel ≃ₗᵢ[ℝ] V S hS hAb anchor := fun u =>
    if ht : A.gauge.symm u ∈ outgoingSource x d S hS hAb anchor T then
      (isometry x d S hS hAb anchor T hPositive D20 g β Q m (A.gauge.symm u) ht).symm
    else initialFrame S hS hAb anchor
  have Eread (u : E4) (hu : u ∈ U) :
      (E u).toContinuousLinearEquiv.toContinuousLinearMap =
        inverse x d S hS hAb anchor T hPositive D20 g β Q m (A.gauge.symm u) := by
    apply ContinuousLinearMap.ext
    intro v
    change E u v = _
    dsimp only [E]
    rw [dite_eq_left (bounds u hu)]
    exact (inverse_apply x d S hS hAb anchor T hPositive D20 g β Q m _ (bounds u hu) v).symm
  have Iread (u : E4) (hu : u ∈ U) :
      (E u).symm.toContinuousLinearEquiv.toContinuousLinearMap =
        forward x d S hS hAb anchor T hPositive D20 g β Q m (A.gauge.symm u) := by
    apply ContinuousLinearMap.ext
    intro v
    change (E u).symm v = _
    dsimp only [E]
    rw [dite_eq_left (bounds u hu)]
    exact isometry_apply x d S hS hAb anchor T hPositive D20 g β Q m _ (bounds u hu) v
  have sm : ContDiffOn ℝ ∞
      (fun u => (E u).toContinuousLinearEquiv.toContinuousLinearMap) U :=
    ((inverse_smooth x d S hS hAb anchor T hPositive D20 g β Q m).comp
      A.gauge.symm.contDiff.contDiffOn bounds).congr Eread
  have inv : ContDiffOn ℝ ∞
      (fun u => (E u).symm.toContinuousLinearEquiv.toContinuousLinearMap) U :=
    ((forward_smooth x d S hS hAb anchor T hPositive D20 g β Q m).comp
      A.gauge.symm.contDiff.contDiffOn bounds).congr Iread
  refine ⟨⟨U,oU,zU,sub,E,sm,?_⟩,inv⟩
  intro u hu hr
  rw [raw_regular hS hAb anchor A u (sub hu) hr]
  have eqE : regularEquiv hS hAb anchor A u (sub hu) hr = E u := by
    apply regularEquiv_eq_of_read hS hAb anchor A u (sub hu) hr (E u)
    intro v
    have iv := congrArg (fun L : V S hS hAb anchor →L[ℝ] AdjointModel => L v) (Iread u hu)
    change (E u).symm v = _ at iv
    rw [iv]
    exact selected_regular_read x d n S hS hAb hPositive anchor D20 T g β Q m
      (A.gauge.symm u) (box u hu) hr (A.regularPair u (sub hu) hr).source
      (A.regularPair u (sub hu) hr).source_value (A.regularPair u (sub hu) hr).seam
      ((A.regularPair u (sub hu) hr).target_value.trans (reads u hu)) v
  rw [eqE]

#print axioms local_axis_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingAxisGlue

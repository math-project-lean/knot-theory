import P026IncomingCommonFrame
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096


namespace P026IncomingCommonFrame
open P026FullOriginalRead P026Ordinary Geometry.GG26CanonicalFibre
open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open Geometry.GG21PositiveAxisPoint Geometry.GG02.Incoming809
open P026MixedIncomingAxisRead P026GG28MixedPhysical
open ASDCharacteristicNumbers Window812 P012Original
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
variable [NeZero n]
variable (hPositive : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)

include hPositive D20 in
/-- The literal same-cap model transition factors through the same common
incoming frame on every regular source point.  No original-image or collar
coverage assumption is used. -/
theorem incoming_transition_frame {hn : 0 < n} {a b : incomingCapBall}
    (A : P026GG28CapGlobalIncoming.FixedArrow x d n S hn a b)
    (u : E4) (hu : u ∈ A.base.source) (hr : incomingNormalCoordinate u ≠ 0)
    (T : AdjointModel) :
    GG26.originalFiniteIsometry S.bundle
      (S.atlas.charts (positiveAxisSurface (d:=d.disk) anchor)) (A.index u)
      (frame x d n S hS hAb anchor hR hn a u T) =
    frame x d n S hS hAb anchor hR hn b (A.base u) T := by
  let q : incomingComplementOpen :=
    ⟨incoming863InverseChart a u, regular_point x d n S hn a u (A.source hu) hr⟩
  let r := actualIncomingNativeCapRotation (deckCircle n ((A.index u).val : ℤ)) q
  have hv : r.val = incoming863InverseChart b (A.base u) := by
    apply Subtype.ext
    change (actualIncomingNativeCapRotation (deckCircle n ((A.index u).val : ℤ)) q).val.val = _
    rw [actualIncomingNativeCapRotation_value]
    change actual958AmbientCLE n (A.index u) (incoming863InverseChart a u).val =
      (incoming863InverseChart b (A.base u)).val
    rw [(incoming949_chart_exact a).2.2 u (A.source hu),
      (incoming949_chart_exact b).2.2 (A.base u) (A.target (A.base.map_source hu))]
    exact (A.index_base_readback u hu).symm
  rw [frame_read x d n S hS hAb anchor hR hn a u q rfl,
    frame_read x d n S hS hAb anchor hR hn b (A.base u) r hv]
  have hp := congrArg (originalPoint x d n S hS hAb anchor) (A.projection u hu)
  rw [hp]
  apply (P026IncomingGlobal.isometry x d S hS hAb anchor hR
    (originalPoint x d n S hS hAb anchor ((incoming949Chart x d n S hn a).projection u)) r).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h := isometry_model_action x d n S hS hAb anchor hR hPositive D20
    (originalPoint x d n S hS hAb anchor ((incoming949Chart x d n S hn a).projection u))
    q (A.index u)
    ((P026IncomingGlobal.isometry x d S hS hAb anchor hR
      (originalPoint x d n S hS hAb anchor ((incoming949Chart x d n S hn a).projection u)) q).symm T)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h

omit [NeZero n] in
theorem retained_regular_target {hn : 0 < n} {β : ℝ}
    {p : Completion.Surface d.disk} {bp : retained949Domain x d n S p} {center : incomingCapBall}
    (A : P026MixedIncomingData.FixedArrow x d n S hn β p bp center)
    (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    incomingNormalCoordinate (A.base u) ≠ 0 := by
  intro h
  apply (A.capPoint u hu hr).property
  change (A.capPoint u hu hr).val.val 2 = 0 ∧ (A.capPoint u hu hr).val.val 3 = 0
  rw [A.capPoint_value u hu hr]
  exact (incomingNormalCoordinate_zero_iff _).mp h

omit [NeZero n] in
theorem incoming_regular_target {hn : 0 < n} {a b : incomingCapBall}
    (A : P026GG28CapGlobalIncoming.FixedArrow x d n S hn a b)
    (u : E4) (hu : u ∈ A.base.source) (hr : incomingNormalCoordinate u ≠ 0) :
    incomingNormalCoordinate (A.base u) ≠ 0 := by
  rw [A.index_base_readback u hu]
  change incomingNormalCoordinate (incomingNormalRotation (deckCircle n ((A.index u).val : ℤ)) u) ≠ 0
  rw [incomingNormalRotation_normal]
  exact mul_ne_zero (Circle.coe_ne_zero _) hr

#print axioms incoming_transition_frame
#print axioms retained_regular_target
#print axioms incoming_regular_target
end P026IncomingCommonFrame
end KnotHolonomy.ContractRevision20261117.SourceForward0306

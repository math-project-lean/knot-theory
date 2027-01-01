import P026FullMixedConnection
import P026FullRegularityReadback
import P026IncomingCommonFrameLaws
import P026OutgoingCommonFrameLaws
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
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


namespace P026FullModelPieces
open Filter ASDCharacteristicNumbers
open GG28Construction P026Connection Geometry.GG26CanonicalFibre P026FullBundle
open P026FullRegularity
variable {x d n S} {hn : 0 < n} {β : ℝ}

section Incoming
variable [NeZero n]
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D20 : GG20Data x d S anchor)
  {p : Completion.Surface d.disk} {a : retained949Domain x d n S p} {b : incomingCapBall}

theorem retainedIncoming_frame
    (A : Arrow x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) (.inr (.inl b)))
    (u : E4) (hu : u ∈ A.base.source)
    (hr : Regular x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) u) (v : AdjointModel) :
    retainedIncoming g D5 hS hAb pos anchor hR D20 A u (P026NoncapBundle.frame x d n S (.inl ⟨p,a⟩) u v) =
      P026IncomingCommonFrame.frame x d n S hS hAb anchor hR hn b (A.base u) v := by
  have hr' := retained_regular x d n S hn β p a u (A.source hu) hr
  exact P026IncomingCommonFrame.retained_transition_frame hS hAb anchor hR
    g D5 pos D20 A.retainedIncoming u hu hr' v

theorem incomingRetained_frame
    (A : Arrow x d n S hn β (.inr (.inl b)) (.inr (.inr (.inl ⟨p,a⟩))))
    (u : E4) (hu : u ∈ A.base.source)
    (hr : Regular x d n S hn β (.inr (.inl b)) u) (v : AdjointModel) :
    incomingRetained g D5 hS hAb pos anchor hR D20 A u (P026IncomingCommonFrame.frame x d n S hS hAb anchor hR hn b u v) =
      P026NoncapBundle.frame x d n S (.inl ⟨p,a⟩) (A.base u) v := by
  have hr' := regular_target x d n S A u hu hr
  have h := retainedIncoming_frame g D5 hS hAb pos anchor hR D20 A.inverse (A.base u) (A.base.map_source hu) hr' v
  change retainedIncoming g D5 hS hAb pos anchor hR D20 A.inverse (A.base u)
    (P026NoncapBundle.frame x d n S (.inl ⟨p,a⟩) (A.base u) v) =
      P026IncomingCommonFrame.frame x d n S hS hAb anchor hR hn b (A.base.symm (A.base u)) v at h
  rw [A.base.left_inv hu] at h
  unfold incomingRetained
  apply (retainedIncoming g D5 hS hAb pos anchor hR D20 A.inverse (A.base u)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact h.symm
end Incoming

section Outgoing
variable [NeZero n]
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)
  {p : Completion.Surface d.disk} {a : retained949Domain x d n S p} {b : actual962FullPiece x d n}

theorem retainedOutgoing_frame
    (A : Arrow x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) (.inl b))
    (u : E4) (hu : u ∈ A.base.source)
    (hr : Regular x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) u) (v : AdjointModel) :
    retainedOutgoing g D5 hS hAb pos anchor D20 A u (P026NoncapBundle.frame x d n S (.inl ⟨p,a⟩) u v) =
      P026OutgoingCommonFrame.frame x d n S hS hAb anchor hn b (A.base u) v := by
  have hr' := retained_regular x d n S hn β p a u (A.source hu) hr
  exact P026OutgoingCommonFrame.retained_transition_frame hS hAb anchor
    g D5 pos D20 A.retainedOutgoing u hu hr' v

theorem outgoingRetained_frame
    (A : Arrow x d n S hn β (.inl b) (.inr (.inr (.inl ⟨p,a⟩))))
    (u : E4) (hu : u ∈ A.base.source)
    (hr : Regular x d n S hn β (.inl b) u) (v : AdjointModel) :
    outgoingRetained g D5 hS hAb pos anchor D20 A u (P026OutgoingCommonFrame.frame x d n S hS hAb anchor hn b u v) =
      P026NoncapBundle.frame x d n S (.inl ⟨p,a⟩) (A.base u) v := by
  have hr' := regular_target x d n S A u hu hr
  have h := retainedOutgoing_frame g D5 hS hAb pos anchor D20 A.inverse (A.base u) (A.base.map_source hu) hr' v
  change retainedOutgoing g D5 hS hAb pos anchor D20 A.inverse (A.base u)
    (P026NoncapBundle.frame x d n S (.inl ⟨p,a⟩) (A.base u) v) =
      P026OutgoingCommonFrame.frame x d n S hS hAb anchor hn b (A.base.symm (A.base u)) v at h
  rw [A.base.left_inv hu] at h
  unfold outgoingRetained
  apply (retainedOutgoing g D5 hS hAb pos anchor D20 A.inverse (A.base u)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact h.symm
end Outgoing

end P026FullModelPieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306

import P026FullArrow
import P026CoordinateConnectionTransport
import P026ArrowInverseConnection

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
variable {x d n S} {hn : 0 < n} {β : ℝ}

def capAction (anchor : Circle) (k : ZMod n) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  Geometry.GG26.originalFiniteIsometry S.bundle
    (S.atlas.charts (Geometry.GG21PositiveAxisPoint.positiveAxisSurface (d := d.disk) anchor)) k

def incoming (anchor : Circle) {a b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl b))) (u : E4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel := capAction (S := S) anchor (A.incoming.index u)

def outgoing (anchor : Circle) {a b : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl a) (.inl b)) (u : E4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel := capAction (S := S) anchor (A.outgoing.index u)

theorem incoming_smooth (anchor : Circle) {a b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl b))) :
    ContDiffOn ℝ ∞ (fun u => (incoming anchor A u).toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  intro u hu
  have he : (fun v => (incoming anchor A v).toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 u]
      (fun _ => (incoming anchor A u).toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [A.incoming.index_locally_constant u hu] with v hv
    simp only [incoming, hv]
  exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

theorem outgoing_smooth (anchor : Circle) {a b : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl a) (.inl b)) :
    ContDiffOn ℝ ∞ (fun u => (outgoing anchor A u).toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  intro u hu
  have he : (fun v => (outgoing anchor A v).toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 u]
      (fun _ => (outgoing anchor A u).toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [A.outgoing.index_locally_constant u hu] with v hv
    simp only [outgoing, hv]
  exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

theorem incoming_bracket (anchor : Circle) {a b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl b))) (u : E4) (v w : AdjointModel) :
    incoming anchor A u (nativeBracket v w) = nativeBracket (incoming anchor A u v) (incoming anchor A u w) :=
  Geometry.GG26.originalFiniteIsometry_bracket _ _ _ v w

theorem outgoing_bracket (anchor : Circle) {a b : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl a) (.inl b)) (u : E4) (v w : AdjointModel) :
    outgoing anchor A u (nativeBracket v w) = nativeBracket (outgoing anchor A u v) (outgoing anchor A u w) :=
  Geometry.GG26.originalFiniteIsometry_bracket _ _ _ v w

variable [NeZero n]
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D20 : GG20Data x d S anchor)

def retainedIncoming {p : Completion.Surface d.disk} {a : retained949Domain x d n S p}
    {b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) (.inr (.inl b))) (u : E4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (P026MixedIncomingGlue.transition g D5 hS hAb pos anchor hR D20 A.retainedIncoming u).trans
    (initialFrame S hS hAb anchor).symm

def incomingRetained {p : Completion.Surface d.disk} {a : retained949Domain x d n S p}
    {b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl b)) (.inr (.inr (.inl ⟨p,a⟩)))) (u : E4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (retainedIncoming g D5 hS hAb pos anchor hR D20 A.inverse (A.base u)).symm

theorem retainedIncoming_smooth {p : Completion.Surface d.disk} {a : retained949Domain x d n S p}
    {b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) (.inr (.inl b))) :
    ContDiffOn ℝ ∞ (fun u => (retainedIncoming g D5 hS hAb pos anchor hR D20 A u
      ).toContinuousLinearEquiv.toContinuousLinearMap) A.base.source :=
  (contDiffOn_const : ContDiffOn ℝ ∞
    (fun _ : E4 => (initialFrame S hS hAb anchor).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    A.base.source).clm_comp
    (P026MixedIncomingGlue.transition_smooth g D5 hS hAb pos anchor hR D20 A.retainedIncoming)

theorem retainedIncoming_inverse_smooth {p : Completion.Surface d.disk}
    {a : retained949Domain x d n S p} {b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) (.inr (.inl b))) :
    ContDiffOn ℝ ∞ (fun u => (retainedIncoming g D5 hS hAb pos anchor hR D20 A u
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap) A.base.source :=
  (P026MixedIncomingGlue.transition_inverse_smooth g D5 hS hAb pos anchor hR D20 A.retainedIncoming
    ).clm_comp (contDiffOn_const : ContDiffOn ℝ ∞
      (fun _ : E4 => (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap) A.base.source)

theorem retainedIncoming_bracket {p : Completion.Surface d.disk}
    {a : retained949Domain x d n S p} {b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inr (.inl ⟨p,a⟩))) (.inr (.inl b)))
    (u : E4) (hu : u ∈ A.base.source) (v w : AdjointModel) :
    retainedIncoming g D5 hS hAb pos anchor hR D20 A u (nativeBracket v w) =
      nativeBracket (retainedIncoming g D5 hS hAb pos anchor hR D20 A u v)
        (retainedIncoming g D5 hS hAb pos anchor hR D20 A u w) := by
  change (initialFrame S hS hAb anchor).symm
    (P026MixedIncomingGlue.transition g D5 hS hAb pos anchor hR D20 A.retainedIncoming u (nativeBracket v w)) = _
  rw [P026MixedIncomingReadback.transition_bracket g D5 hS hAb pos anchor hR D20 A.retainedIncoming u hu v w]
  exact initialFrame_inverse_bracket S hS hAb anchor _ _

theorem incomingRetained_smooth {p : Completion.Surface d.disk} {a : retained949Domain x d n S p}
    {b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl b)) (.inr (.inr (.inl ⟨p,a⟩)))) :
    ContDiffOn ℝ ∞ (fun u => (incomingRetained g D5 hS hAb pos anchor hR D20 A u
      ).toContinuousLinearEquiv.toContinuousLinearMap) A.base.source :=
  (retainedIncoming_inverse_smooth g D5 hS hAb pos anchor hR D20 A.inverse
    ).comp A.smooth (fun _ h => A.base.map_source h)

theorem incomingRetained_inverse_smooth {p : Completion.Surface d.disk}
    {a : retained949Domain x d n S p} {b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl b)) (.inr (.inr (.inl ⟨p,a⟩)))) :
    ContDiffOn ℝ ∞ (fun u => (incomingRetained g D5 hS hAb pos anchor hR D20 A u
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap) A.base.source :=
  (retainedIncoming_smooth g D5 hS hAb pos anchor hR D20 A.inverse
    ).comp A.smooth (fun _ h => A.base.map_source h)

end P026FullModelPieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306

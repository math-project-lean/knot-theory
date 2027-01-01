import P026FullCapsLaws
import P026FullMixedConnection
import P026IncomingOrdinaryFull
import P026OutgoingOrdinaryFull
import P026NoncapConnection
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


namespace P026FullTransition
open Filter ASDCharacteristicNumbers
open GG28Construction P026Connection Geometry.GG26CanonicalFibre P026FullBundle P026FullModelPieces
open Geometry.GG02.NormalizedFamily809
variable {x d n S} {hn : 0 < n} {β : ℝ} [NeZero n]
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (D20 : GG20Data x d S anchor)

/-- The actual complete transition family on the unchanged normalized atlas.
Each retained or ordinary branch reads the same original physical adjoint fibre;
both cap branches use the same original initial fibre coordinates. -/
def transition {i j : Normalized809Index x d n S}
    (A : Arrow x d n S hn β i j) (u : E4) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel := by
  rcases i with a | a | ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with b | b | ⟨q,b⟩ | ⟨q,b⟩
  · exact outgoing anchor A u
  · exact LinearIsometryEquiv.refl ℝ _
  · exact outgoingRetained g D5 hS hAb pos anchor D20 A u
  · exact P026OutgoingOrdinary.FixedArrow.transition hS hAb anchor (P026OutgoingOrdinary.ofFull A) u
  · exact LinearIsometryEquiv.refl ℝ _
  · exact incoming anchor A u
  · exact incomingRetained g D5 hS hAb pos anchor hR D20 A u
  · exact P026IncomingOrdinary.FixedArrow.transition hS hAb anchor hR (P026IncomingOrdinary.ofFull A) u
  · exact retainedOutgoing g D5 hS hAb pos anchor D20 A u
  · exact retainedIncoming g D5 hS hAb pos anchor hR D20 A u
  · exact A.noncap.transition u
  · exact A.noncap.transition u
  · exact P026OutgoingOrdinary.FixedArrow.reversed hS hAb anchor (P026OutgoingOrdinary.ofFull A.inverse) u
  · exact P026IncomingOrdinary.FixedArrow.reversed hS hAb anchor hR (P026IncomingOrdinary.ofFull A.inverse) u
  · exact A.noncap.transition u
  · exact A.noncap.transition u

theorem transition_smooth {i j : Normalized809Index x d n S}
    (A : Arrow x d n S hn β i j) :
    ContDiffOn ℝ ∞ (fun u => (transition g D5 hS hAb pos anchor hR D20 A u).toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  rcases i with a | a | ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with b | b | ⟨q,b⟩ | ⟨q,b⟩
  · exact outgoing_smooth anchor A
  · change ContDiffOn ℝ ∞ (fun _ : E4 => ContinuousLinearMap.id ℝ AdjointModel) A.base.source
    exact contDiffOn_const
  · exact outgoingRetained_smooth g D5 hS hAb pos anchor D20 A
  · exact P026OutgoingOrdinary.FixedArrow.transition_smooth hS hAb anchor pos D20 (P026OutgoingOrdinary.ofFull A)
  · change ContDiffOn ℝ ∞ (fun _ : E4 => ContinuousLinearMap.id ℝ AdjointModel) A.base.source
    exact contDiffOn_const
  · exact incoming_smooth anchor A
  · exact incomingRetained_smooth g D5 hS hAb pos anchor hR D20 A
  · exact P026IncomingOrdinary.FixedArrow.transition_smooth hS hAb anchor hR (P026IncomingOrdinary.ofFull A)
  · exact retainedOutgoing_smooth g D5 hS hAb pos anchor D20 A
  · exact retainedIncoming_smooth g D5 hS hAb pos anchor hR D20 A
  · exact A.noncap.transition_smooth
  · exact A.noncap.transition_smooth
  · exact P026OutgoingOrdinary.FixedArrow.reversed_smooth hS hAb anchor pos D20 (P026OutgoingOrdinary.ofFull A.inverse)
  · exact P026IncomingOrdinary.FixedArrow.reversed_smooth hS hAb anchor hR (P026IncomingOrdinary.ofFull A.inverse)
  · exact A.noncap.transition_smooth
  · exact A.noncap.transition_smooth

theorem transition_inverse_smooth {i j : Normalized809Index x d n S}
    (A : Arrow x d n S hn β i j) :
    ContDiffOn ℝ ∞ (fun u => (transition g D5 hS hAb pos anchor hR D20 A u).symm.toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  rcases i with a | a | ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with b | b | ⟨q,b⟩ | ⟨q,b⟩
  · exact outgoing_inverse_smooth anchor A
  · change ContDiffOn ℝ ∞ (fun _ : E4 => ContinuousLinearMap.id ℝ AdjointModel) A.base.source
    exact contDiffOn_const
  · exact outgoingRetained_inverse_smooth g D5 hS hAb pos anchor D20 A
  · exact P026OutgoingOrdinary.FixedArrow.transition_inverse_smooth hS hAb anchor pos D20 (P026OutgoingOrdinary.ofFull A)
  · change ContDiffOn ℝ ∞ (fun _ : E4 => ContinuousLinearMap.id ℝ AdjointModel) A.base.source
    exact contDiffOn_const
  · exact incoming_inverse_smooth anchor A
  · exact incomingRetained_inverse_smooth g D5 hS hAb pos anchor hR D20 A
  · exact P026IncomingOrdinary.FixedArrow.transition_inverse_smooth hS hAb anchor hR (P026IncomingOrdinary.ofFull A)
  · exact retainedOutgoing_inverse_smooth g D5 hS hAb pos anchor D20 A
  · exact retainedIncoming_inverse_smooth g D5 hS hAb pos anchor hR D20 A
  · exact A.noncap.transition_inverse_smooth
  · exact A.noncap.transition_inverse_smooth
  · exact P026OutgoingOrdinary.FixedArrow.reversed_inverse_smooth hS hAb anchor pos D20 (P026OutgoingOrdinary.ofFull A.inverse)
  · exact P026IncomingOrdinary.FixedArrow.reversed_inverse_smooth hS hAb anchor hR (P026IncomingOrdinary.ofFull A.inverse)
  · exact A.noncap.transition_inverse_smooth
  · exact A.noncap.transition_inverse_smooth

theorem transition_bracket {i j : Normalized809Index x d n S}
    (A : Arrow x d n S hn β i j)
    (u : E4) (hu : u ∈ A.base.source) (v w : AdjointModel) :
    transition g D5 hS hAb pos anchor hR D20 A u (nativeBracket v w) =
      nativeBracket (transition g D5 hS hAb pos anchor hR D20 A u v) (transition g D5 hS hAb pos anchor hR D20 A u w) := by
  rcases i with a | a | ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with b | b | ⟨q,b⟩ | ⟨q,b⟩
  · exact outgoing_bracket anchor A u v w
  · rfl
  · exact outgoingRetained_bracket g D5 hS hAb pos anchor D20 A u hu v w
  · exact P026OutgoingOrdinary.FixedArrow.transition_bracket hS hAb anchor (P026OutgoingOrdinary.ofFull A) u v w
  · rfl
  · exact incoming_bracket anchor A u v w
  · exact incomingRetained_bracket g D5 hS hAb pos anchor hR D20 A u hu v w
  · exact P026IncomingOrdinary.FixedArrow.transition_bracket hS hAb anchor hR (P026IncomingOrdinary.ofFull A) u v w
  · exact retainedOutgoing_bracket g D5 hS hAb pos anchor D20 A u hu v w
  · exact retainedIncoming_bracket g D5 hS hAb pos anchor hR D20 A u hu v w
  · exact A.noncap.transition_bracket u hu v w
  · exact A.noncap.transition_bracket u hu v w
  · exact P026OutgoingOrdinary.FixedArrow.reversed_bracket hS hAb anchor (P026OutgoingOrdinary.ofFull A.inverse) u v w
  · exact P026IncomingOrdinary.FixedArrow.reversed_bracket hS hAb anchor hR (P026IncomingOrdinary.ofFull A.inverse) u v w
  · exact A.noncap.transition_bracket u hu v w
  · exact A.noncap.transition_bracket u hu v w

end P026FullTransition
end KnotHolonomy.ContractRevision20261117.SourceForward0306

import P026FullTransition
import P026FullMixedFrames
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

def commonFrame (hn : 0 < n) : Normalized809Index x d n S → E4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel
  | .inl a => P026OutgoingCommonFrame.frame x d n S hS hAb anchor hn a
  | .inr (.inl a) => P026IncomingCommonFrame.frame x d n S hS hAb anchor hR hn a
  | .inr (.inr i) => P026NoncapBundle.frame x d n S i

theorem transition_factor {i j : Normalized809Index x d n S}
    (A : Arrow x d n S hn β i j) (u : E4) (hu : u ∈ A.base.source)
    (hr : P026FullRegularity.Regular x d n S hn β i u)
    (hl : ∃ p, P026FullOriginalRead.OriginalLift x d n S
      ((normalized809Family x d n S hn β i).projection u) p) (v : AdjointModel) :
    transition g D5 hS hAb pos anchor hR D20 A u (commonFrame hS hAb anchor hR hn i u v) =
      commonFrame hS hAb anchor hR hn j (A.base u) v := by
  rcases i with a | a | ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with b | b | ⟨q,b⟩ | ⟨q,b⟩
  · exact P026OutgoingCommonFrame.outgoing_transition_frame x d n S hS hAb anchor pos D20
      A.outgoing u hu hl v
  · exact ((normalized_opposite_caps_ne x d n S hn β a b u (A.base u)
      (A.source hu) (A.target (A.base.map_source hu))) (A.projection u hu).symm).elim
  · exact outgoingRetained_frame g D5 hS hAb pos anchor D20 A u hu hr v
  · change P026OutgoingOrdinary.FixedArrow.transition hS hAb anchor (P026OutgoingOrdinary.ofFull A) u
      (P026OutgoingCommonFrame.frame x d n S hS hAb anchor hn a u v) = v
    rw [P026OutgoingOrdinary.FixedArrow.transition_common_frame hS hAb anchor (P026OutgoingOrdinary.ofFull A) u hu]
    exact LinearIsometryEquiv.symm_apply_apply _ v
  · exact ((normalized_opposite_caps_ne x d n S hn β b a (A.base u) u
      (A.target (A.base.map_source hu)) (A.source hu)) (A.projection u hu)).elim
  · exact P026IncomingCommonFrame.incoming_transition_frame x d n S hS hAb anchor hR pos D20
      A.incoming u hu (P026FullRegularity.incoming_regular x d n S hn β a u (A.source hu) hr) v
  · exact incomingRetained_frame g D5 hS hAb pos anchor hR D20 A u hu hr v
  · change P026IncomingOrdinary.FixedArrow.transition hS hAb anchor hR (P026IncomingOrdinary.ofFull A) u
      (P026IncomingCommonFrame.frame x d n S hS hAb anchor hR hn a u v) = v
    rw [P026IncomingOrdinary.FixedArrow.transition_common_frame hS hAb anchor hR (P026IncomingOrdinary.ofFull A) u hu]
    exact LinearIsometryEquiv.symm_apply_apply _ v
  · exact retainedOutgoing_frame g D5 hS hAb pos anchor D20 A u hu hr v
  · exact retainedIncoming_frame g D5 hS hAb pos anchor hR D20 A u hu hr v
  · exact A.noncap.transition_frame u hu
      (P026FullRegularity.noncap_regular x d n S hn β _ u (A.source hu) hr) v
  · exact A.noncap.transition_frame u hu
      (P026FullRegularity.noncap_regular x d n S hn β _ u (A.source hu) hr) v
  · exact congrArg (fun F : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => F v)
      (P026OutgoingOrdinary.FixedArrow.reversed_common_frame hS hAb anchor (P026OutgoingOrdinary.ofFull A.inverse) u hu)
  · exact congrArg (fun F : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => F v)
      (P026IncomingOrdinary.FixedArrow.reversed_common_frame hS hAb anchor hR (P026IncomingOrdinary.ofFull A.inverse) u hu)
  · exact A.noncap.transition_frame u hu
      (P026FullRegularity.noncap_regular x d n S hn β _ u (A.source hu) hr) v
  · exact A.noncap.transition_frame u hu
      (P026FullRegularity.noncap_regular x d n S hn β _ u (A.source hu) hr) v

/-- All full-family groupoid hypotheses are now discharged by actual
original physical transitions; this is the complete concrete family. -/
def family : P026FullFamilyGroupoid.Family x d n S hn β where
  E := transition g D5 hS hAb pos anchor hR D20
  frame := commonFrame hS hAb anchor hR hn
  smooth := transition_smooth g D5 hS hAb pos anchor hR D20
  factor := transition_factor g D5 hS hAb pos anchor hR D20
  incoming_comp := by
    intro a b c A B C hc u huC huA huB
    exact incoming_compose anchor A B C hc u huC huA huB
  outgoing_comp := by
    intro a b c A B C hc u huC huA huB
    exact outgoing_compose anchor A B C hc u huC huA huB
  incoming_id := by
    intro a A hid u hu
    exact incoming_identity anchor A hid u hu
  outgoing_id := by
    intro a A hid u hu
    exact outgoing_identity anchor A hid u hu

end P026FullTransition
end KnotHolonomy.ContractRevision20261117.SourceForward0306

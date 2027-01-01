import P030GG36Schema
import P030OutgoingExactOldMetricHodge

/-! Material producer for all original GG36 laws. The two predecessor
outputs are consumed directly, and all piece maps are original operations.
No replacement Hodge or desired readback premise is supplied by a caller. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open P026OriginalContext P026Hodge GG28Construction GG29Construction P026GG29Ordinary P026Ordinary
open P030ExactHodge P030Original
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Outgoing809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG26CanonicalFibre
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 GG08Reentry1032
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualEndHodgeTransport SourceMetricHodgeNaturality SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingMetricDescent001 SourceActualIncomingNativeCapGauge001 SourceActualIncomingBallNative001
open SourceActualTwoCapComplement SourceActualTwoCapDivisor001
open SourceActualCapOrdinaryMetric001 SourceActualCapProjectionMetric001
open KnotHolonomy.ContractRevision20261111 SourceActualTwoCapMetricMeasure013
open SourceActualCapSelectedOverlapHodge001 SourceActualOrdinaryCapHodge001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open NativeNormalCoverHodge
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open P026GG28CyclicAssociated P026GG28CapAssociated
attribute [local instance]
  KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas.actualBallChartedSpace
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)
local instance gg36CanonicalTopologicalSpace : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance gg36CanonicalMeasurableSpace : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance gg36CanonicalBorelSpace : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance gg36CanonicalCapMeasurableSpace : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance gg36CanonicalCapBorelSpace : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)

namespace Geometry.GG36

def actualData (D34 : GG34Data x d n S hS hAb anchor hn Q)
    (D35 : GG35Data x d n S hS hAb pos anchor hn Q hReduction D34) :
    GG36Data x d n S hS hAb pos anchor hn Q hReduction D34 D35 := by
  exact {
    precedingLaws := D35.laws
    incomingOrdinarySlots := incomingSelectedOrdinaryTwoForm_true_slots x d n S hS hAb hn anchor Q
    incomingOrdinaryHodge := incoming_selected_exact_old_ordinary_metricHodge x d n S hS hAb hn anchor Q
    incomingTangentSlots := incomingOriginalTwoForm_true_slots x d n S hS hAb hn anchor Q
    incomingHodge := incoming_full_exact_original_metricHodge x d n S hS hAb hn anchor Q
    incomingSelfDual := incoming_full_exact_original_selfDual_iff x d n S hS hAb hn anchor Q
    incomingSignedCoefficients := incoming_full_original_signed_coefficients x d n S hS hAb hn anchor Q
    retainedTangentSlots := retainedOriginalTwoForm_true_slots x d n S hS hAb hn anchor Q
    retainedHodge := retained_exact_original_hodgeAt x d n S hS hAb hn anchor Q
    retainedFullCoefficients := retained_full_original_hodge_coefficients x d n S hS hn anchor Q hAb
    retainedSelfDual := retained_exact_original_selfDual_iff x d n S hS hAb hn anchor Q
    ordinaryTangentSlots := ordinaryOriginalTwoForm_true_slots x d n S hS hAb hn anchor Q
    ordinaryHodge := ordinary_shared_exact_original_hodgeAt x d n S hS hAb hn anchor Q
    ordinarySelfDual := ordinary_shared_exact_original_selfDual_iff x d n S hS hAb hn anchor Q
    outgoingNegativeJacobian := outgoingPatchNativeDetNeg x d n S hn anchor Q
    outgoingTangentDifferential := outgoingPostedCoordinates_is_mfderiv x d n S hn anchor Q
    outgoingTangentSlots := outgoingPostedTwoForm_true_slots x d n S hn anchor Q hS hAb pos hReduction
    outgoingOriginalQuotient := outgoingPostedTwoForm_original_quotient x d n S hn anchor Q hS hAb pos hReduction
    outgoingSignedCoefficients := outgoingPostedHodgeCoefficients_exact x d n S hn anchor Q hS hAb pos hReduction
    outgoingOldHodge := outgoingPosted_exact_old_metricHodge x d n S hn anchor Q hS hAb pos hReduction
    outgoingRegularNormalization := outgoingRegularGP01Pullback_agrees_nativeContinuation x d n S hn anchor Q hS hAb pos hReduction
    outgoingPieceLiteral := outgoingIndependentPieceFactory_literal x d n S hn anchor Q hS hAb
    outgoingPieceHodge := outgoingIndependentPieceFactory_eq_composition x d n S hn anchor Q hS hAb
    outgoingPieceSmooth := outgoingIndependentPieceFactory_smooth x d n S hn anchor Q hS hAb
    outgoingPieceJets := outgoingIndependentPieceFactory_finite_jets x d n S hn anchor Q hS hAb
    outgoingFullCoefficients := outgoing_full_original_native_coefficients x d n S hn anchor Q hS hAb
    outgoingFiniteJets := outgoing_full_native_finite_jets x d n S hn anchor Q hS hAb
    outgoingRegularDense := outgoingNativeRegularDense x d n S hn anchor Q
    outgoingPositivePreserved := by
      intro P z hzP σ W V phys p A
      exact outgoingPhysicalHodge_preserves_positive_formula_with_minus x d
        (sameWitnessOutgoingMetric x d n S hn anchor Q.g σ Q.nu W V phys) p A
  }

end Geometry.GG36

namespace P030Original

/-- One actual original output chain, including literal late hReduction. -/
def originalGG34GG35GG36 :
    Σ' D34 : GG34Data x d n S hS hAb anchor hn Q,
      Σ' D35 : GG35Data x d n S hS hAb pos anchor hn Q hReduction D34,
        GG36Data x d n S hS hAb pos anchor hn Q hReduction D34 D35 :=
  let D34 := Geometry.GG34.actualData x d n S hS hAb anchor hn Q
  let D35 := Geometry.GG35.actualData x d n S hS hAb pos anchor hn Q hReduction D34
  ⟨D34, D35, Geometry.GG36.actualData x d n S hS hAb pos anchor hn Q hReduction D34 D35⟩

end P030Original
#print axioms Geometry.GG36.actualData
#print axioms P030Original.originalGG34GG35GG36
end KnotHolonomy.ContractRevision20261117.SourceForward0306

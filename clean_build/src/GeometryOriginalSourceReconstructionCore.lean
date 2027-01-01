import GeometryCutoffDeckBound
import GeometryOriginalSourceRawBounds
import NativePacketOriginalStage
import GeometryStageInstances
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 80000
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Set Function MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance p038SourceReconstructionTopology : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance p038SourceReconstructionMeasurable : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance p038SourceReconstructionBorel : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance p038SourceReconstructionT2 : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native



namespace P038SourceLocalized
open NativeFiniteJets NativeEuclideanL2 NativeCompactMultipliers NativeSobolevCompletion
open P038Geometry P038.Cutoffs
local notation "C" => Analytic.W04.originalConnection x d n S hS hAb anchor hn Q
local notation "hC" => Analytic.W04.originalConnection_smooth x d n S hS hAb anchor hn Q
local notation "hL" => Analytic.W04.originalLC_smooth x d n S hS hAb anchor hn Q
local notation "R1" => (P).D29.tensor.ordered 1
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn Q
local notation "hρ" => Analytic.W04.originalDensity_continuous x d n S anchor hn Q
local notation "hρpos" => P038Geometry.originalDensity_pos x d n S anchor hn Q

variable {i : Q.D7.native.Chart} {K : Set E4} (η : NativeCutoff Q.D7.native i K)
local notation "RF" => (fun j => NativeOrdered 4 1 (F j))
local notation "R" => (R1).toNativeLinearTransport
local notation "RL" => (P).D29.tensor.ordered_laws 1
local notation "hR" => P038NativePacketOriginal.original_ordered_overlap_smooth x d n S hS hAb pos anchor hn Q hReduction 1
local notation "G" => originalPhysicalSourceInverse x d n S hS hAb pos anchor hn Q hReduction i
local notation "hG" => originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn Q hReduction i
local notation "L" => fixedCoordinates x d n S hS hAb pos anchor hn Q hReduction i
local instance : AddCommGroup (Stage x d n S hS hAb pos anchor hn Q hReduction i η.carrier) :=
  P038.StageInstances.orderedAddGroup R1 i η.carrier
local instance : Module ℝ (Stage x d n S hS hAb pos anchor hn Q hReduction i η.carrier) :=
  P038.StageInstances.orderedModule R1 i η.carrier

/-- Actual physical inverse frame, the actual finite native deck average,
and original same-Q compact-core synthesis. -/
def reconstructCoreStage : SchwartzMap E4 (NativeE 12) →ₗ[ℝ]
    Stage x d n S hS hAb pos anchor hn Q hReduction i η.carrier :=
  (P038NativePacketOriginalStage.originalOrderedPacketSynthesis x d n S hS hAb pos anchor hn Q hReduction
    1 i η.carrier η.compact_carrier η.carrier_subset).comp
    (P038CutoffDeckPacket.packet A Q.D7.laws RF R RL hR η G hG)

/-- Literal own-chart readback of the actual reconstructed original core. -/
theorem reconstructCoreStage_readback (φ : SchwartzMap E4 (NativeE 12)) :
    (reconstructCoreStage x d n S hS hAb pos anchor hn Q hReduction η φ).val.val i =
      P038CutoffDeckPacket.field A RF R η G φ :=
  P038NativePacketOriginalStage.originalOrderedPacketSynthesis_readback x d n S hS hAb pos anchor hn Q hReduction
    1 i η.carrier η.compact_carrier η.carrier_subset _

/-- The norm comparison uses the unchanged Euclidean graph insertion of
this same deck-averaged physical packet. -/
theorem reconstructCoreStage_schwartz (φ : SchwartzMap E4 (NativeE 12)) :
    P038.RawChartCore.schwartz R1 i η.carrier η.compact_carrier η.carrier_subset L
      (reconstructCoreStage x d n S hS hAb pos anchor hn Q hReduction η φ) =
      P038CutoffDeckPacket.schwartz A Q.D7.laws RF R RL hR η G hG L φ := by
  apply SchwartzMap.ext
  intro z
  change L ((reconstructCoreStage x d n S hS hAb pos anchor hn Q hReduction η φ).val.val i z) =
    L (P038CutoffDeckPacket.field A RF R η G φ z)
  exact congrArg L (congrFun
    (reconstructCoreStage_readback x d n S hS hAb pos anchor hn Q hReduction η φ) z)

theorem reconstructCoreStage_graph (m : ℕ) (φ : SchwartzGraphCore 4 12 m) :
    rawChart x d n S hS hAb pos anchor hn Q hReduction i η.carrier η.compact_carrier η.carrier_subset m
      (reconstructCoreStage x d n S hS hAb pos anchor hn Q hReduction η φ) =
      P038CutoffDeckPacket.graph A Q.D7.laws RF R RL hR η G hG L m φ :=
  congrArg (fun f : SchwartzMap E4 (NativeE 12) =>
    ((show SchwartzGraphCore 4 12 m from f) : SchwartzGraphCompletion 4 12 m))
    (reconstructCoreStage_schwartz x d n S hS hAb pos anchor hn Q hReduction η φ)

end P038SourceLocalized
end KnotHolonomy.ContractRevision20261117.SourceForward0306

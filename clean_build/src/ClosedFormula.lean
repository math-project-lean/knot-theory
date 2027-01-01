import K036ExplicitApplication
import IntegralIndex
import K036IncomingRetainedTensor
import K036HomComponents
import OutgoingEndpointSymbol
import IncomingEndpointSymbol
import K036CylinderIncoming
import OutgoingReadPair
import K036GapIncoming
import K036GapOutgoing
import AddedFlat
import TargetBackBound
import CapClosedOutside
import SourceDeckObservation
import OutgoingCapGap
import IncomingCapGap
import PhysicalMixed
import DualColumn
import TargetDeckObservation
import RetainedClosedGap
import ActualModelRow

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  {reducible : Bool → Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool → ℝ)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => w.Q.D7.native
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "BL" => P053N12OriginalActualDifferentials.closedLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => k036_call (Knot036.NativeGraph.plain (CC)) [(BL)]

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "piece" => k036_call (Knot036.NativeGraph.graphPiece (CC)) [(P)]
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "I" => (Label (A) × Fin 12)
local notation "grid" => actual_row x d n S hS hAb pos anchor hn w hR hphi mu

abbrev HeatExpansion := ∀ i : (I), RowTests (piece) ((grid) i)

local notation "Qtest" => HeatExpansion x d n S hS hAb pos anchor hn w hR hphi mu
def compactTrace (q : (Qtest)) (t : ℝ) : ℝ :=
  k036_call (integralTrace (piece) (I)) [(grid), q, t]

theorem closed_formula (q : (Qtest)) :
    (piece).D.IsFredholm ∧ IsCompactOperator (piece).J ∧ Function.Injective (piece).J ∧
    Tendsto (compactTrace x d n S hS hAb pos anchor hn w hR hphi mu q) (𝓝[>] (0:ℝ))
      (𝓝 ((piece).D.index : ℝ)) := by
  let sourceFrame := actual_row_source x d n S hS hAb pos anchor hn w hR hphi mu
  let targetFrame := actual_row_target x d n S hS hAb pos anchor hn w hR hphi mu
  have hd := row_dense x d n S hS hAb pos anchor hn w hR hphi mu
  k036_bind (integral_index (piece) (I)) from_slots
    [(grid), q, hd, sourceFrame.choose, targetFrame.choose,
     sourceFrame.choose_spec, targetFrame.choose_spec]

#print axioms HeatExpansion
#print axioms compactTrace
#print axioms closed_formula
end Knot036.Chart
end

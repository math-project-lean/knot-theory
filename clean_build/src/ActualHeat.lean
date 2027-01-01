import K036ExplicitApplication
import K036IncomingRetainedTensor
import K036HomComponents
import IncomingEndpointSymbol
import K036CylinderIncoming
import K036GapIncoming
import K036GapOutgoing
import AddedFlat
import TargetBackBound
import CapClosedOutside
import SourceDeckObservation
import OutgoingCapGap
import IncomingCapGap
import GaussianAtlas
import PhysicalMixed
import DualColumn
import TargetDeckObservation
import RetainedClosedGap
import ActualFreeze
import ClosedFormula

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
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR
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


local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)

abbrev PatchSeries (l : Label (A)) :=
  GaussianAtlas ((A).domain (patch (A) l)) ((FrameAt) l) (factor (A) l)
    ((grid) (l,0)).A ((grid) (l,0)).B

local notation "Code" => PatchSeries x d n S hS hAb pos anchor hn w hR hphi mu

theorem series_exists (l : Label (A)) : Nonempty ((Code) l) := by
  let r := (grid) (l,0)
  let rowPair := r.localPair
  have h := actual_freeze x d n S hS hAb pos anchor hn w hR hphi mu (l,0)
  k036_bind (GaussianAtlas.exists_for ((A).domain (patch (A) l)) ((FrameAt) l)
      (factor (A) l) r.A r.B) from_slots
    [(A).domain_open (patch (A) l), factor_smooth (A) (CC).atlasLaws l,
      factor_compact (A) l, factor_support (A) l, rowPair.smoothA, rowPair.smoothB, h]

def canonical_series (l : Label (A)) : (Code) l :=
  Classical.choice (series_exists x d n S hS hAb pos anchor hn w hR hphi mu l)

local notation "Sel" => canonical_series x d n S hS hAb pos anchor hn w hR hphi mu
local notation "Qtest" => HeatExpansion x d n S hS hAb pos anchor hn w hR hphi mu

def series_expansion (r : ∀ l, (Code) l) : (Qtest) :=
  fun j : (I) =>
    let selAtlas := r j.1
    let rowPair := ((grid) (j.1, 0)).localPair
    let rowProof := k036_call (selAtlas.tests) [rowPair.smoothA, rowPair.smoothB, j.2]
    k036_call (@RowTests.mk _ _ _ _ _ _ (piece))
      [(grid) j, selAtlas.win.L, selAtlas.F j.2, selAtlas.G j.2, rowProof]

def actual_heat : (Qtest) :=
  k036_call (series_expansion x d n S hS hAb pos anchor hn w hR hphi mu) [(Sel)]

def actual_trace : ℝ → ℝ :=
  k036_call (compactTrace x d n S hS hAb pos anchor hn w hR hphi mu)
    [actual_heat x d n S hS hAb pos anchor hn w hR hphi mu]

theorem trace_index :
    (piece).D.IsFredholm ∧ IsCompactOperator (piece).J ∧ Function.Injective (piece).J ∧
    Tendsto (actual_trace x d n S hS hAb pos anchor hn w hR hphi mu) (𝓝[>] (0:ℝ))
      (𝓝 ((piece).D.index : ℝ)) := by
  k036_bind (closed_formula x d n S hS hAb pos anchor hn w hR hphi mu) from_slots
    [actual_heat x d n S hS hAb pos anchor hn w hR hphi mu]

#print axioms PatchSeries
#print axioms series_exists
#print axioms canonical_series
#print axioms series_expansion
#print axioms actual_heat
#print axioms actual_trace
#print axioms trace_index

end Knot036.Chart
end

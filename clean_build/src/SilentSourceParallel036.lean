import K036ExplicitApplication
import SilentPhysicalDeck036
import FlatDeckIdentity036
import SilentVariableSlot036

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

namespace Knot036.Clear
open Knot036.Chart Knot036.Trivial

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness

open NativeFiniteJets in
private def flatSourceSlotRead (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (post : Plane → NativeOrdered 4 1 E →L[ℝ] Fibre)
    (back : Plane → Fibre →L[ℝ] NativeOrdered 4 1 E)
    (cov : (Plane → NativeOrdered 4 1 E) → Plane → NativeOrdered 4 2 E)
    (f : Plane → Fibre) (z u : Plane) : Fibre :=
  post z ((cov (fun y => back y (f y)) z).curryLeft u)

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
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "Conn" => Trivial.silent (A) (F) w.Q.D8.metric
local notation "g" => w.Q.D8.metric

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion



local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian
local notation "RR" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric
local notation "GG" => P026LC.nativeLC (A) (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "KK" => (fun _ : (A).Chart => (0 : Connection RGB))
local notation "ZC" => fun i => srcConn ((RR) i) ((GG) i) ((HH) i) ((KK) i)

open P053.DeckReconstruction
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "SW" => flat_srcWeight x d n S hS hAb pos anchor hn w hR
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

include hphi mu in
theorem flat_source_parallel (i : (A).Chart) (k : ZMod ((A).order i)) :
    deckParallel ((A).domain i) ((A).deck i k) ((ZC) i) ((SW) i k) := by
  let r := k036_call (flatSourceSlotRead ((F) i))
    [(PS) i, (SI) i, orderedCovariantTensor (Conn) (q := 1) i]
  have hm : MapsTo ((A).deck i k) ((A).domain i) ((A).domain i) :=
    fun z hz => (A).deck_mem i k z hz
  have hh := flat_srcWeight_smooth x d n S hS hAb pos anchor hn w hR i k
  have hr := flat_variable_slot_all x d n S hS hAb pos anchor hn w hR i
  have hp := flat_physical_slot_pull x d n S hS hAb pos anchor hn w hR hphi mu i k
  k036_bind recover_parallel from_slots
    [(A).domain i, (A).domain_open i, (ZC) i, (SW) i k, (A).deck i k, r, hm, hh, hr, hp]

#print axioms flat_source_parallel
end Knot036.Clear
end

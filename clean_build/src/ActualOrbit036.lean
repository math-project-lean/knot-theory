import SymbolTransport036
import RecoverParallel036
import DeckLocal036
import Meridian036
import FixedTrace036
import ClosedFormula
import OriginalTerm036
import PhysicalNatural036
import AxisLimit036
import ActualHeat
import ActualTravel036
import VariableSlot036
import SourceParallel036
import NaturalFrame036
import TargetParallel036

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
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2


open NativeFiniteJets NativeInvariantSmoothing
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

local notation "grid" => actual_row x d n S hS hAb pos anchor hn w hR hphi mu


local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian
local notation "RR" => P038Geometry.actualTangentFrameCLE w.Q.D8.metric
local notation "GG" => P026LC.nativeLC (A) (g)
local notation "HH" => P038Geometry.originalHalfDensity x d n S anchor hn w.Q
local notation "KK" => chartConnection x d n S hS hAb pos anchor hn w hR
local notation "ZC" => fun i => srcConn ((RR) i) ((GG) i) ((HH) i) ((KK) i)
local notation "ZD" => fun i => tgtConn ((RR) i) ((GG) i) ((HH) i) ((KK) i)
local notation "Sel" => canonical_series x d n S hS hAb pos anchor hn w hR hphi mu
local notation "mass₀" => (((4 * Real.pi)^2)⁻¹ : ℝ)

open P053.DeckReconstruction
local notation "SW" => srcWeight x d n S hS hAb pos anchor hn w hR
local notation "TW" => tgtWeight x d n S hS hAb pos anchor hn w hR
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

theorem orbit_data (l : Label (A)) (k : ZMod ((A).order (patch (A) l))) (hk : k ≠ 0)
    (he : EqOn ((A).deck (patch (A) l) k) (turnBy ((A).order (patch (A) l)) k)
      ((A).domain (patch (A) l))) :
    let i := patch (A) l
    AxisInput ((Sel) l) mass₀ ((A).deck i k) (turnBy ((A).order i) k)
      ((ZC) i) ((ZD) i) ((SW) i k) ((TW) i k) := by
  let i := patch (A) l
  let U := (A).domain i
  let N₀ := (A).order i
  let δ := turnBy N₀ k
  have htf := turn_matrix N₀ k
  have hrot := rot_base δ _ _ htf
  have hgap := rot_gap δ _ _ htf (turn_unit N₀ k) (turn_lt k hk)
  have hF := actual_frames x d n S anchor hn w i
  have hK := (connection_good x d n S hS hAb pos anchor hn w hR i).1
  have hM := hF.moving hK
  have hx := ((grid) (l,0)).localPair
  have hh := srcWeight_smooth x d n S hS hAb pos anchor hn w hR i k
  have hz := tgtWeight_smooth x d n S hS hAb pos anchor hn w hR i k
  have hS₁ := linear_read_parallel ((A).domain_open i) he
    (source_parallel x d n S hS hAb pos anchor hn w hR hphi mu i k)
  have hS₂ := k036_call (target_parallel x d n S hS hAb pos anchor hn w hR hphi mu l) [k, δ, he]
  have hcov := k036_call (symbol_deck x d n S hS hAb pos anchor hn w hR hphi mu l) [k, δ, he]
  have hdiag (u : Axis2) (hu : axisBase u ∈ U) :
      deckTrace ((SW) i k) (axisBase u) = deckTrace ((TW) i k) (axisBase u) := by
    k036_bind (fixed_trace ((RR) i) ((SW) i k) ((TW) i k) δ) from_slots
      [(fun v : Plane => (rot_action δ _ _ htf v).1), axisBase u, hrot u, hcov (axisBase u) hu]
  k036_bind (AxisInput.mk (r := (Sel) l) (α := mass₀) (e := (A).deck i k) (δ := δ)
    (C := (ZC) i) (D := (ZD) i) (H := (SW) i k) (Z := (TW) i k))
    from_slots [hx.smoothA,hx.smoothB,he,hrot,hgap,hM.smoothC,hM.smoothD,hh,hz,hS₁,hS₂,hdiag,
      actual_travel x d n S hS hAb pos anchor hn w hR hphi mu l]

#print axioms orbit_data
end Knot036.Chart
end

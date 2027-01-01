import K036ExplicitApplication
import K036IncomingRetainedTensor
import K036HomComponents
import K036CylinderIncoming
import K036GapIncoming
import K036GapOutgoing
import TargetBackBound
import CapClosedOutside
import IncomingCapGap
import PhysicalMixed
import DualColumn
import TargetDeckObservation
import RetainedClosedGap
import OriginalTerm036
import ActualFreeze
import ActualHeat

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

theorem actual_travel (l : Label (A)) (y : Plane) (hy : y ∈ (A).domain (patch (A) l)) :
    let i := patch (A) l
    let r := (Sel) l
    ∃ p q, localTravel mass₀ (pullForm ((ZC) i) ((RR) i y) y) primary secondary p q
        (packedRows r.p y) ∧
      localTravel mass₀ (pullForm ((ZD) i) ((RR) i y) y) secondary primary p q
        (packedRows r.q y) := by
  let i := patch (A) l
  let t := (grid) (l,0)
  let r := (Sel) l
  have hhFrame := actual_frames x d n S anchor hn w i
  have hg := connection_good x d n S hS hAb pos anchor hn w hR i
  have hN := (actual_freeze x d n S hS hAb pos anchor hn w hR hphi mu (l,0)).2.2
  have ha := k036_call (frozen_agrees (W := (A).domain i) (R := (RR) i) (a := t.A)) [hN]
  have hb := k036_call (original_term x d n S hS hAb pos anchor hn w hR)
    [i, t.A, t.B, actual_row_op x d n S hS hAb pos anchor hn w hR hphi mu (l,0), ha]
  k036_bind (FrameFacts.early (W := (A).domain i) (R := (RR) i)
      (Γ := (GG) i) (K := (KK) i) (h := (HH) i) (φ := factor (A) l)
      (a := t.A) (b := t.B)) from_slots
    [hhFrame, hg.1, hg.2, ha, hb, r, y, hy]
#print axioms actual_travel
end Knot036.Chart
end

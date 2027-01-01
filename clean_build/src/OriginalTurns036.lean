import DeckLocal036
import SymbolTransport036
import FamilyTurns036
import FixedTrace036
import ClosedFormula
import PhysicalNatural036
import SourceParallel036
import AxisLimit036
import ActualFrameSplit036
import ActualHeat
import ActualOrbit036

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

theorem all_orbits (l : Label (A)) (k : ZMod ((A).order (patch (A) l))) (hk : k ≠ 0) :
    let i := patch (A) l
    AxisInput ((Sel) l) mass₀ ((A).deck i k) (turnBy ((A).order i) k)
      ((ZC) i) ((ZD) i) ((SW) i k) ((TW) i k) := by
  have ht := original_turn x d n S anchor hn w (patch (A) l) k hk
  k036_bind (orbit_data x d n S hS hAb pos anchor hn w hR hphi mu l) from_slots [k, hk, ht]

def actual_off (l : Label (A)) (k : ZMod ((A).order (patch (A) l))) : ℝ :=
  let i := patch (A) l
  ∫ p, offLimit ((RR) i) (factor (A) l) mass₀ (turnBy ((A).order i) k)
    ((ZC) i) ((ZD) i) ((SW) i k) ((TW) i k) p

theorem actual_off_limit (l : Label (A)) (k : ZMod ((A).order (patch (A) l))) (hk : k ≠ 0) :
    let i := patch (A) l
    Tendsto (((Sel) l).sector ((A).deck i k) ((SW) i k) ((TW) i k))
      (𝓝[>] (0:ℝ)) (𝓝 (actual_off x d n S hS hAb pos anchor hn w hR l k)) := by
  k036_done (all_orbits x d n S hS hAb pos anchor hn w hR hphi mu l k hk).limit

#print axioms all_orbits
#print axioms actual_off
#print axioms actual_off_limit
end Knot036.Chart
end

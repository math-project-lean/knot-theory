import SectorFinitePart
import NativeSites036
import SymbolTransport036
import SheetPartition036
import GlueSurface036
import ActualSourcePieces036
import FamilyTurns036
import SplitAction036
import SourceHue036
import CartanAngles036
import OrientationScalar036
import SelectedSign036
import K036CylinderIncoming
import K036CylinderOutgoing
import IncomingEndGap
import OutgoingEndGap
import DeckIdentity
import KadBalance
import ClosedFormula
import PhysicalNatural036
import PatchDensity
import SourceParallel036
import SheetOrbit036
import RowsIntegrable036
import FoldSheet036
import ActualFrameSplit036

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
local notation "GG" => P026LC.nativeLC (A) (g)

open P053.DeckReconstruction
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix
local notation "turn" => fun i => turnBy ((A).order i)

private theorem axis_turn_connection (m : ℕ) (W : Set Plane) (T : Plane → Plane)
    (Γ : TangentConn) (hW : IsOpen W) (hd : EqOn T (turnBy m 1) W)
    (hg : ∀ z ∈ W, ∀ v u, fderiv ℝ T z (Γ z v u) = fderiv ℝ (fderiv ℝ T) z v u +
        Γ (T z) (fderiv ℝ T z v) (fderiv ℝ T z u))
    (p : Axis2) (hp : axisBase p ∈ W) (r : Axis2) :
    turnBy m 1 * Γ (axisBase p) (axisBase r) =
      Γ (axisBase p) (axisBase r) * turnBy m 1 := by
  have ht (u : Axis2) : turnBy m 1 (axisBase u) = axisBase u :=
    rot_base (turnBy m 1) _ _ (turn_matrix m 1) u
  apply ContinuousLinearMap.ext
  intro q
  have hh := linear_read_connection hW hd Γ hg (axisBase p) hp (axisBase r) q
  rw [ht p, ht r] at hh
  exact hh

theorem axis_lc_invariant (i : (A).Chart) (hN : 2 < (A).order i)
    (x₀ : Axis2) (hx : axisBase x₀ ∈ (A).domain i) (v : Axis2) :
    let δ := (turn) i 1
    let Y : TangentMat := (GG) i (axisBase x₀) (axisBase v)
    δ * Y = Y * δ := by
  have hd := original_turn x d n S anchor hn w i 1 (first_not_zero _ hN)
  k036_bind (axis_turn_connection ((A).order i)) from_slots
    [(A).domain i, (A).deck i 1, (GG) i, (A).domain_open i, hd,
      P026LC.nativeLC_deck (A) w.Q.D7.laws (g) i 1, x₀, hx, v]

#print axioms axis_lc_invariant
end Knot036.Chart
end

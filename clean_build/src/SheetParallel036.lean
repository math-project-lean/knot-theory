import SectorFinitePart
import NativeSites036
import SymbolTransport036
import SheetPartition036
import GlueSurface036
import ActualSourcePieces036
import FamilyTurns036
import SheetFrame036
import SplitAction036
import SourceHue036
import SheetAbelian036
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
import AxisLC036

set_option linter.unusedSectionVars false
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1240000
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

open P053.DeckReconstruction
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix

local notation "channel" => fun i => frameConn ((GG) i) ((RR) i)

private theorem sheet_turn_commute (m : ℕ) [NeZero m] (hm : 2 < m)
    (U : Set Plane) (R : Plane → Frame4) (Γ : TangentConn) (ρ : Plane → ℝ)
    (facts : FrameFacts U R Γ ρ)
    (ha : ∀ p : Axis2, axisBase p ∈ U → ∃ a, axisFrame (R (axisBase p)) a)
    (u : Axis2) (hu : axisBase u ∈ U)
    (hlc : ∀ r : Axis2, turnBy m 1 * Γ (axisBase u) (axisBase r) =
      Γ (axisBase u) (axisBase r) * turnBy m 1)
    (v w₀ : Axis2) :
    let J := frameConn Γ R (axisBase u)
    J (axisBase v) * J (axisBase w₀) = J (axisBase w₀) * J (axisBase v) := by
  let δ := turnBy m 1
  let J := frameConn Γ R (axisBase u)
  have ht := turn_matrix m 1
  have hc (r : Axis2) : δ * J (axisBase r) = J (axisBase r) * δ :=
    sheet_frame_parallel facts.domain facts.fr ha δ _ _ ht Γ u hu r (hlc r)
  have hcos := turn_lt (1 : ZMod m) (first_not_zero m hm)
  exact stationary_skew_commutes δ (J (axisBase v)) (J (axisBase w₀)) _ _ ht
    (turn_unit m 1) hcos (facts.skew _ hu (axisBase v))
    (facts.skew _ hu (axisBase w₀)) (hc v) (hc w₀)

theorem sheet_spin_commute (i : (A).Chart) (hN : 2 < (A).order i)
    (u : Axis2) (hu : axisBase u ∈ (A).domain i) (v w₀ : Axis2) :
    let J := (channel) i (axisBase u)
    J (axisBase v) * J (axisBase w₀) = J (axisBase w₀) * J (axisBase v) := by
  k036_bind (sheet_turn_commute ((A).order i) hN) from_slots
    [(A).domain i, (RR) i, (GG) i, P038Geometry.originalHalfDensity x d n S anchor hn w.Q i,
      actual_frames x d n S anchor hn w i, actual_axis_frame x d n S anchor hn w i hN,
      u, hu, axis_lc_invariant x d n S anchor hn w i hN u hu, v, w₀]

#print axioms sheet_spin_commute
end Knot036.Chart
end

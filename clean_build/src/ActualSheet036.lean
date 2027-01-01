import SectorFinitePart
import RecoverParallel036
import SymbolTransport036
import FamilyTurns036
import SplitAction036
import DeckTensor036
import K036CylinderIncoming
import K036CylinderOutgoing
import OutgoingEndGap
import IncomingEndGap
import KadBalance
import DeckIdentity
import ClosedFormula
import OriginalTerm036
import PatchDensity
import PhysicalNatural036
import SheetOrbit036
import ActualHeat
import ActualOrbit036
import OriginalTurns036
import ActualTwist036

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
local notation "Sel" => canonical_series x d n S hS hAb pos anchor hn w hR hphi mu

open P053.DeckReconstruction
local notation "SW" => srcWeight x d n S hS hAb pos anchor hn w hR
local notation "TW" => tgtWeight x d n S hS hAb pos anchor hn w hR
local notation "B" => (N).D28.native
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (B)
local notation "hue" => fun i => fun k => colourMatrix (colourPull ((clr) i) ((B).deck i k))
local notation "angle" => fun i => turnAngle ((A).order i)

def actual_sheet (l : Label (A)) (k : ZMod ((A).order (patch (A) l))) : Axis2 → ℝ :=
  let i := patch (A) l
  sheetRow (factor (A) l) ((RR) i) ((GG) i) ((KK) i) (-((angle) i k)) ((hue) i k)

local notation "sheet" => actual_sheet x d n S hS hAb pos anchor hn w hR
local notation "off" => actual_off x d n S hS hAb pos anchor hn w hR

include hphi mu in
theorem actual_sheet_value (h3 : 2 < n) (l : Label (A)) (k : ZMod ((A).order (patch (A) l)))
    (hk : k ≠ 0) :
    Integrable ((sheet) l k) volume ∧ (off) l k = ∫ z, (sheet) l k z := by
  let i := patch (A) l
  have hn₀ : 2 < (A).order i := (order_of_nonzero x d n S anchor hn w i k hk).symm ▸ h3
  have hf := actual_frames x d n S anchor hn w i
  have hc := (connection_good x d n S hS hAb pos anchor hn w hR i).1
  have hd := all_orbits x d n S hS hAb pos anchor hn w hR hphi mu l k hk
  have ha := actual_axis_frame x d n S anchor hn w i hn₀
  have hp (y : Plane) (hy : y ∈ (A).domain i) :
      0 < LinearMap.det ((RR) i y).toLinearEquiv.toLinearMap :=
    (actual_jacobian x d n S anchor hn w.Q i y hy).1
  have hs := source_at_axis x d n S hS hAb pos anchor hn w hR i k hk
  have ht := equal_at_axis x d n S hS hAb pos anchor hn w hR hphi mu l k hk
  k036_bind (integrate_sheet (Γ := (GG) i) (h := (HH) i) (K := (KK) i) ((Sel) l) ((A).deck i k) ((A).order i) k hk
    ((SW) i k) ((TW) i k) ((hue) i k)) from_slots [hf,hc,hd,ha,hp,hs,ht]

#print axioms actual_sheet
#print axioms actual_sheet_value
end Knot036.Chart
end

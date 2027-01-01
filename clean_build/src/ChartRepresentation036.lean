import K036ExplicitApplication
import SectorFinitePart
import SymbolTransport036
import FamilyTurns036
import SplitAction036
import ColourModelAction036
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
local notation "KK" => chartConnection x d n S hS hAb pos anchor hn w hR

open P053.DeckReconstruction
local notation "B" => (N).D28.native
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

open scoped Kronecker Matrix
local notation "clr" => Geometry.GG37.nativeColour (A) (F) (B)
local notation "hue" => fun i => fun k => colourMatrix (colourPull ((clr) i) ((B).deck i k))
local notation "angle" => fun i => turnAngle ((A).order i)

open Real P030Original Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261109 SourceActualDeckCharacter SourceAdjointTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P026Curvature
local notation "E₀" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
local notation "tag" => fun i => rotationAnchor x d n S anchor (w.Q.D7.charts.finite.index i)
local notation "rho₀" => fun i => fun k : ℤ => nativeIsotropyRealMatrix S.bundle (S.atlas.charts ((tag) i)) k

def localCartan (i : (A).Chart) (y : Plane) (p q : Plane) : AdjointModel :=
  (E₀) i ((N).D32.curvature i y ![p,q])

private theorem cartan_trace_subtract (l b θ α : ℝ) (ell : ℕ)
    (ht : l = b) (ha : θ = α)
    (hb : b - 3 = 2 * cos ((2*ell:ℕ) * α) - 2) :
    l - 3 = 2 * cos ((2*ell:ℕ) * θ) - 2 := by
  rw [ht, ha]
  exact hb

private theorem cartan_trace_recolour (M : Hue) {L L' : ColOp} (h : L = L') (b : ℝ)
    (hb : Matrix.trace (M * colourMatrix L') = b) :
    Matrix.trace (M * colourMatrix L) = b :=
  (congrArg (fun J => Matrix.trace (M * colourMatrix J)) h).trans hb

theorem cartan_trace (i : (A).Chart) (k : ZMod ((A).order i)) (hk : k ≠ 0) :
    ((hue) i k).trace = ((rho₀) i (-(k.val:ℤ))).trace := by
  k036_bind (selected_hue x d n hn S anchor hS hAb w.Q.D7) from_slots [i, k, hk, (clr) i]

theorem cartan_trace_value (i : (A).Chart) (k : ZMod ((A).order i)) (hk : k ≠ 0)
    (ell : ℕ) (he : (n:ℝ)*(x.omega:ℝ) = ell) :
    ((hue) i k).trace - 3 = 2 * cos ((2*ell:ℕ) * ((angle) i k)) - 2 := by
  have hN := order_of_nonzero x d n S anchor hn w i k hk
  have hθ : (angle) i k = deckAngle n k.val :=
    (val_angle _ k).trans (congrArg (fun j => deckAngle j k.val) hN)
  k036_bind (cartan_trace_subtract ((hue) i k).trace ((rho₀) i (-(k.val:ℤ))).trace
    ((angle) i k) (deckAngle n k.val) ell) from_slots
    [cartan_trace x d n S hS hAb pos anchor hn w hR i k hk, hθ,
     inverse_character x d n S ((tag) i) ell he k.val]

theorem cartan_product (i : (A).Chart) (k : ZMod ((A).order i)) (hk : k ≠ 0)
    (y : Plane) (hy : y ∈ (A).domain i) (v u : Plane) :
    Matrix.trace ((hue) i k * colourMatrix (connectionField ((KK) i) y v u)) =
    Matrix.trace ((rho₀) i (-(k.val:ℤ)) * adjointMatrix (nativeHilbertEquiv
      (localCartan x d n S hS hAb pos anchor hn w hR i y v u))) := by
  let p := (N).D32.curvature i y ![v,u]
  have hq := k036_call (selected_field_hue x d n hn S anchor hS hAb w.Q.D7)
    [i, k, hk, (clr) i, p]
  have hc := chart_curvature x d n S hS hAb pos anchor hn w hR i y hy v u
  k036_bind (cartan_trace_recolour ((hue) i k) hc
    (Matrix.trace ((rho₀) i (-(k.val:ℤ)) * adjointMatrix (nativeHilbertEquiv ((E₀) i p)))))
    from_slots [hq]

#print axioms localCartan
#print axioms cartan_trace
#print axioms cartan_trace_value
#print axioms cartan_product
end Knot036.Chart
end

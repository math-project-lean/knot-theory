import K036ExplicitApplication
import TrivialKernel036
import FlatTwoForm036
import SignAt036
import RecoverSource036
import FullGreen036
import ScalarCohomology036
import RecoverTarget036
import OppositeExact036
import SilentPhysicalNatural036
import ClosedIntersection036
import ClearSheet036
import ReadTangent036
import SurfacePoint036
import SilentSourceParallel036
import FlatActualModelRow036
import OriginalCycles036
import SourceClosed036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 18000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff

namespace Knot036.Coh
open Knot036.Chart Knot036.Trivial Knot036.Clear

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
local notation "CC" => clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q


open NativeFiniteJets NativeInvariantSmoothing
local notation "Conn" => Trivial.silent (A) (F) w.Q.D8.metric

local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)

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


open Knot036.Coh Knot036.Clear Knot036.Gaussian Knot036.Cutoff
open NativeTargetJets NativeExteriorJets I13OriginalNormalizedConjugation
open KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P053E28 P043ChannelMeasureTransport
open scoped RealInnerProductSpace
local notation "Bₐ" => (N).D28.native
local notation "R₁" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 1
local notation "InS" => (CC).sourceInsertion 0
local notation "InT" => (CC).targetInsertion 0
local notation "μ₀" i:arg => volume.restrict ((A).domain i)
local notation "Src" => (CC).SourceCore

local notation "One" => (ActualNativeCores.Source (A) (F) (neutral (Bₐ)) (R₁))

open OX07 SC24 SC22R1 SC25 Knot036.Box Knot036.Forms Knot036.Pairing
local notation "Iₚ" => original_lift w.Q.D7.laws
local notation "DRₚ" => original_closed_comparison x d n S anchor hn w
local notation "alt" => (fun (i : (A).Chart) (s : One) (z : E4) =>
  realAlternationLinear 4 2 ((F) i) (orderedCovariantTensor (Conn) i (s.val i) z))

private theorem interior_zero {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {a d : X} {b c : Y}
    (h : inner ℝ d a = inner ℝ b c) (he : d = a) (hc : c = 0) : a = 0 := by
  rw [he,hc,inner_zero_right] at h
  exact inner_self_eq_zero.mp h

theorem smooth_null (h3 : 2 < n) (s : Src) (h : (InT) ((P) s) = 0) :
    (InS) s = 0 := by
  have hp : (P) s = 0 := by
    have he := h.trans (map_zero (targetInsertionLinear (CC) 0)).symm
    exact target_same x d n S hS hAb pos anchor hn w hR hphi mu ((P) s) 0 he
  have ha (i : (A).Chart) (z : E4) (hz : z ∈ (A).domain i) :
      (H).star i z ((alt) i s z) = -((alt) i s z) := by
    have he := congrArg (fun t : (CC).TargetCore => t.2.val.val i z) hp
    k036_bind (plain_anti (CC)) from_slots [(BL), s, i, z, hz, he]
  have hc := k036_call (one_closed x d n S hS hAb pos anchor hn w hR h3) [s, ha]
  have h1 := Knot036.Pairing.first_zero x d n S
  have hex := k036_call (exact_one (Bₐ))
    [(R₀), (R₁), w.Q.D7.laws, s, (Iₚ), (DRₚ), h1, hc]
  let f := hex.choose
  have he := hex.choose_spec
  have hg := k036_call (green x d n S hS hAb pos anchor hn w hR hphi mu) [f, s]
  k036_done interior_zero hg (congrArg (InS) he) h

#print axioms smooth_null
end Knot036.Coh
end

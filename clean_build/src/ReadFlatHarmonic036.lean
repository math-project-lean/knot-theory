import SmoothHarmonic036
import SilentPhysicalNatural036
import NaturalFrame036
import ClearSheet036
import ReadTangent036
import AreaDomain036
import SilentSourceParallel036
import FlatActualModelRow036
import ActualFreeze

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
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "src" => flat_srcPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "tgt" => flat_tgtPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "piece" => Knot036.NativeGraph.graphPiece (CC) (P)
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

local notation "grid" => flat_actual_row x d n S hS hAb pos anchor hn w hR hphi mu

open Knot036.Harmonic

theorem flat_kernel_read (x₀ : (piece).X) (hx : (piece).D x₀ = 0) (l : Label (A)) :
    ∃ t₁ : Plane → Fibre, representedHere ((A).domain (patch (A) l))
      (((src) (patch (A) l)).adjoint ((piece).J x₀)) t₁ := by
  let r := (grid) (l,0)
  let R := P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)
  have hF := actual_freeze x d n S hS hAb pos anchor hn w hR hphi mu (l,0)
  have hS₀ : ContDiffOn ℝ ∞ (frameMap R) r.U := by k036_done hF.1
  have ha : ∀ j, EqOn (r.A j) (frameSymbol primary (frameMap R) j) r.U := by
    k036_done frozen_agrees (W := r.U) (R := R) (a := r.A) hF.2.2
  k036_done smooth_source r.localPair hS₀ ha x₀ hx

theorem flat_coker_read (v : (piece).Y) (hv : ∀ x₀, inner ℝ v ((piece).D x₀) = 0) (l : Label (A)) :
    ∃ t₁ : Plane → Fibre, representedHere ((A).domain (patch (A) l))
      (((tgt) (patch (A) l)).adjoint v) t₁ := by
  let r := (grid) (l,0)
  let R := P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)
  have hF := actual_freeze x d n S hS hAb pos anchor hn w hR hphi mu (l,0)
  have hS₀ : ContDiffOn ℝ ∞ (frameMap R) r.U := by k036_done hF.1
  have ha : ∀ j, EqOn (r.A j) (frameSymbol primary (frameMap R) j) r.U := by
    k036_done frozen_agrees (W := r.U) (R := R) (a := r.A) hF.2.2
  k036_done smooth_target r.localPair hS₀ ha v hv

#print axioms flat_kernel_read
#print axioms flat_coker_read
end Knot036.Clear
end

import K036ExplicitApplication
import ChartObservation
import NativeBlend
import SaturatedSets
import PlainOff
import PostedDerivative
import OriginalProjection
import CapClosedIntegral
import AtlasRead
import PhysicalEscapes
import CapSelectedZero
import TargetRealize
import PhysicalSeven
import PhysicalBoth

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
local notation "CC" => P043N01CompactReceiver.compactChannel x d n S hS hAb pos anchor hn w hphi mu hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (N).D29.tensor.ordered 0
local notation "R₂" => (N).D29.tensor.alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "T" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "rt" => tgtRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => chartOp x d n S hS hAb pos anchor hn w hR
local notation "tgt" => tgtPut x d n S hS hAb pos anchor hn w hR hphi mu
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "FT" => (fun j => (F0) j × (F2) j)
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P038TargetLocalized
local notation "Sys" => (FT)
local notation "Transport" => reconstructionTransport x d n S hS hAb pos anchor hn w.Q hR
local notation "lft" => reconstructionInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "raw" => (fun (j : (A).Chart) (z : E4) => ((T) j z).comp
  (P053.DeckReconstruction.pairRead (A) (F) j))
local notation "out" => (rt)
local notation "push" => (tgt)
local notation "embed" => (CC).targetInsertion 0

local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

def tgtWeight (i : (A).Chart) : ZMod ((A).order i) → Plane → Fibre →L[ℝ] Fibre :=
  deckMatrix (A) (Sys) (Transport) i ((lft) i) ((raw) i)

local notation "wt" => tgtWeight x d n S hS hAb pos anchor hn w hR

def tgtAverage (i : (A).Chart) : Reading :=
  blend (((A).order i : ℝ)⁻¹) ((A).deck i) ((wt) i)

local notation "D" => tgtAverage x d n S hS hAb pos anchor hn w hR

theorem tgtWeight_smooth (i : (A).Chart) (k : ZMod ((A).order i)) :
    ContDiffOn ℝ ∞ ((wt) i k) ((A).domain i) := by

  have hl := reconstructionTransportLaws x d n S hS hAb pos anchor hn w.Q hR
  have ho := reconstructionTransport_smooth x d n S hS hAb pos anchor hn w.Q hR
  have hs := reconstructionInverse_smooth x d n S hS hAb pos anchor hn w.Q hR i
  have ht : ContDiffOn ℝ ∞ ((raw) i) ((A).domain i) :=
    (P038Geometry.originalPhysicalTarget_smooth x d n S hS hAb pos anchor hn w.Q hR i).clm_comp
      (contDiffOn_const (c := P053.DeckReconstruction.pairRead (A) (F) i))
  k036_bind (deckMatrix_smooth (A) w.Q.D7.laws (Sys) (Transport) i ((lft) i) ((raw) i))
    from_slots [hl,ho,hs,ht,k]


private theorem narrowTargetObservation {X : Type*} {P₁ P₂ : X → Prop}
    (witness : ∃ s, P₁ s ∧ P₂ s) (goal : X → Prop)
    (step : ∀ s, P₂ s → goal s) : ∃ s, P₁ s ∧ goal s :=
  witness.elim fun s hs => ⟨s, hs.1, step s hs.2⟩

private theorem readTargetPairAverage {X Y : Type*} (pair : X → Y) (frame : Y → Fibre)
    {a b : X} (splitPair : a = b) (v : Y) (result : Fibre)
    (posted : v = pair b) (averaged : frame (pair a) = result) :
    frame v = result :=
  (congrArg frame (posted.trans (congrArg pair splitPair.symm))).trans averaged

theorem tgt_observation (i : (A).Chart) :
    Observation ((A).domain i) (embed) ((push) i) ((out) i) ((D) i) := by
  refine ⟨(A).domain_open i,?_,?_,?_,?_,?_⟩
  · k036_done (tgt_bound x d n S hS hAb pos anchor hn w hR hphi mu i).2
  · k036_done tgt_smooth x d n S hS hAb pos anchor hn w hR hphi mu i
  · intro s f hf
    have tested := k036_call (tgt_test x d n S hS hAb pos anchor hn w hR hphi mu)
      [i, s, bin f, f, hf.read]
    k036_done tested.2
  · intro f hf
    obtain ⟨K,hk,hc,hu,hG,_⟩ := saturated_enlarge (A) w.Q.D7.laws i (tsupport f) hf.2.1 hf.2.2
    have h0 (z : E4) (hz : z ∉ K) : f z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (hk h))
    have posted := k036_call (tgt_realize x d n S hS hAb pos anchor hn w hR hphi mu)
      [i, K, hc, hu, hG, f, hf.1, h0, bin f, hf.read]
    have narrow := narrowTargetObservation posted (fun s : (CC).TargetCore =>
      EqOn (k036_call (out) [i, s]) ((D) i f) ((A).domain i))
    refine narrow ?_
    intro s hs z hz
    let read := P053.DeckReconstruction.pairRead (A) (F) i
    let q := fun y : E4 => (lft) i y (f y)
    have hh := k036_call (collapse_average_pair (A) (F0) (F2)
      (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport) [i, q, z]
    have ha := k036_call (read_average (A) (Sys) (Transport) i ((lft) i) ((raw) i))
      [f, z, hz]
    k036_bind (readTargetPairAverage read ((T) i z) hh)
      from_slots [(s.1.val i z Fin.elim0, s.2.val.val i z), (D) i f z,
        k036_call (hs.1) [z], ha]
  · intro K hc hu
    have hm := tgtWeight_smooth x d n S hS hAb pos anchor hn w hR i
    k036_done blend_bound (((A).order i : ℝ)⁻¹) ((A).deck i) ((wt) i)
      (fun k => (hm k).continuousOn) K hc hu

#print axioms tgtWeight
#print axioms tgtAverage
#print axioms tgtWeight_smooth
#print axioms tgt_observation
end Knot036.Chart
end

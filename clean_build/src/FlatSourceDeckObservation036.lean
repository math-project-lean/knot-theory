import K036ExplicitApplication
import FlatSourceRealize036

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
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "rs" => flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => flat_chartOp x d n S hS hAb pos anchor hn w hR
local notation "src" => flat_srcPut x d n S hS hAb pos anchor hn w hR hphi mu

local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F1" => (fun j => NativeOrdered 4 1 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

local notation "Sys" => (F1)
local notation "Transport" => ((clearTensor x d n S hS hAb pos anchor hn w hR).ordered 1).toNativeLinearTransport
local notation "lft" => (SI)
local notation "raw" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "out" => (rs)
local notation "push" => (src)
local notation "embed" => (CC).sourceInsertion 0

local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

def flat_srcWeight (i : (A).Chart) : ZMod ((A).order i) → Plane → Fibre →L[ℝ] Fibre :=
  deckMatrix (A) (Sys) (Transport) i ((lft) i) ((raw) i)

local notation "wt" => flat_srcWeight x d n S hS hAb pos anchor hn w hR

def flat_srcAverage (i : (A).Chart) : Reading :=
  blend (((A).order i : ℝ)⁻¹) ((A).deck i) ((wt) i)

local notation "D" => flat_srcAverage x d n S hS hAb pos anchor hn w hR

theorem flat_srcWeight_smooth (i : (A).Chart) (k : ZMod ((A).order i)) :
    ContDiffOn ℝ ∞ ((wt) i k) ((A).domain i) := by

  have hl : GG29Construction.TransportLaws (A) w.Q.D7.laws (Sys) (Transport) := by
    k036_done (clearTensor x d n S hS hAb pos anchor hn w hR).ordered_laws 1
  have ho := P038NativePacket.ordered_overlap_smooth (A) (F) (Trivial.neutral (N).D28.native) 1
  have hs := P038Geometry.originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn w.Q hR i
  have ht := P038Geometry.originalPhysicalSource_smooth x d n S hS hAb pos anchor hn w.Q hR i
  k036_bind (deckMatrix_smooth (A) w.Q.D7.laws (Sys) (Transport) i ((lft) i) ((raw) i))
    from_slots [hl,ho,hs,ht,k]


private theorem narrowSourceWitness {σ : Type*} {p q r : σ → Prop}
    (post : ∃ s, p s ∧ q s ∧ r s) (goal : σ → Prop) (step : ∀ s, q s → goal s) :
    ∃ s, p s ∧ goal s :=
  post.elim fun s hs => ⟨s, hs.1, step s hs.2.1⟩

private theorem sourceReadAfterAverage {Y : Type*} {p q : Plane → Y} (h : p = q)
    (t : Plane → Y → Fibre) (U : Set Plane) (result : Plane → Fibre)
    (readback : ∀ z ∈ U, t z (q z) = result z) :
    EqOn (fun z => t z (p z)) result U :=
  fun z hz => (congrArg (t z) (congrFun h z)).trans (readback z hz)

theorem flat_src_observation (i : (A).Chart) :
    Observation ((A).domain i) (embed) ((push) i) ((out) i) ((D) i) := by
  refine ⟨(A).domain_open i,?_,?_,?_,?_,?_⟩
  · have bounds := k036_call (flat_src_bound x d n S hS hAb pos anchor hn w hR hphi mu) [i]
    k036_done bounds.2
  · k036_bind (flat_src_smooth x d n S hS hAb pos anchor hn w hR hphi mu) from_slots [i]
  · intro s f hf
    have tested := k036_call (flat_src_test x d n S hS hAb pos anchor hn w hR hphi mu)
      [i, s, bin f, f, hf.read]
    k036_done tested.2
  · intro f hf
    have enlarged := k036_call (saturated_enlarge (A) w.Q.D7.laws)
      [i, tsupport f, hf.2.1, hf.2.2]
    let K := Classical.choose enlarged
    have hK := Classical.choose_spec enlarged
    have h0 (z : E4) (hz : z ∉ K) : f z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (hK.1 h))
    have post := k036_call (flat_src_realize x d n S hS hAb pos anchor hn w hR hphi mu)
      [i, K, hK.2.1, hK.2.2.1, hK.2.2.2.1, f, hf.1, h0, bin f, hf.read]
    refine narrowSourceWitness post
      (fun s : (CC).SourceCore => EqOn (k036_call (out) [i, s]) ((D) i f) ((A).domain i)) ?_
    intro s hr
    let t := fun (z : Plane) (v : (Sys) i) => (raw) i z v
    have readback := k036_call (read_average (A) (Sys) (Transport) i ((lft) i) ((raw) i)) [f]
    k036_bind (sourceReadAfterAverage hr) from_slots [t, (A).domain i, (D) i f, readback]
  · intro K hc hu
    have hm := flat_srcWeight_smooth x d n S hS hAb pos anchor hn w hR i
    k036_done blend_bound (((A).order i : ℝ)⁻¹) ((A).deck i) ((wt) i)
      (fun k => (hm k).continuousOn) K hc hu

#print axioms flat_srcWeight
#print axioms flat_srcAverage
#print axioms flat_srcWeight_smooth
#print axioms flat_src_observation
end Knot036.Clear
end

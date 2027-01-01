import K036ExplicitApplication
import FlatTargetMatch036
import FlatSourceDeckObservation036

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
local notation "F" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "N" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "Conn" => Trivial.silent (A) (F) w.Q.D8.metric
local notation "g" => w.Q.D8.metric
local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F1" => (fun j => NativeOrdered 4 1 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion



local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian

open P053.DeckReconstruction
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "SW" => flat_srcWeight x d n S hS hAb pos anchor hn w hR
local notation "B" => (Trivial.neutral (N).D28.native)
local notation "c" => (Conn).coefficient
local notation "R1" => (GG29Construction.orderedData (A) (F) (B) 1).toNativeLinearTransport
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

private theorem deckForwardAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (transport : E →L[ℝ] E) (value back readBack : E)
    (cancel : transport back = value) (read_eq : readBack = back) :
    value = transport readBack :=
  cancel.symm.trans (congrArg transport read_eq.symm)

private theorem deckSectionsAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (domain : Set Plane) (inv : Plane → Fibre →L[ℝ] E)
    (weight : Plane → Fibre →L[ℝ] Fibre) (v : Fibre)
    (hs : ContDiffOn ℝ ∞ inv domain) (hm : ContDiffOn ℝ ∞ weight domain) :
    ContDiffOn ℝ ∞ (fun z => inv z (weight z v)) domain ∧
    ContDiffOn ℝ ∞ (fun z => inv z v) domain :=
  ⟨hs.clm_apply (hm.clm_apply contDiffOn_const), hs.clm_apply contDiffOn_const⟩

private theorem deckSlotAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (out post : E →L[ℝ] Fibre) (inv : Fibre →L[ℝ] E) (back : E →L[ℝ] E)
    (value : E) (slot : Plane → E) (D D' : Plane →L[ℝ] Plane) (u : Plane)
    (hd : value = back (slot (D u))) (he : D = D')
    (hr : inv (post (slot (D u))) = slot (D u)) :
    out value = out (back (inv (post (slot (D' u))))) := by
  rw [← he, hr, hd]

theorem flat_physical_forward (i : (A).Chart) (k : ZMod ((A).order i)) (y : Plane)
    (hy : y ∈ (A).domain i) (v : Fibre) :
    (SI) i ((A).deck i k y) v =
      (R1).deck i k y ((SI) i y ((SW) i k y v)) := by
  let u := (SI) i ((A).deck i k y) v
  let z := (R1).deck i (-k) ((A).deck i k y) u
  have hl : GG29Construction.TransportLaws (A) w.Q.D7.laws (F1) (R1) := by
    k036_done (clearTensor x d n S hS hAb pos anchor hn w hR).ordered_laws 1
  have he := forward_backward (A) w.Q.D7.laws (F1) (R1) hl i k y hy u
  have hv : (SI) i y ((SW) i k y v) = z := by
    k036_done P038Geometry.originalPhysicalSource_inverse_source x d n S hS hAb pos anchor hn w.Q hR i y hy z
  k036_bind (deckForwardAt ((F1) i))
    from_slots [(R1).deck i k y, u, z, (SI) i y ((SW) i k y v), he, hv]

include hphi mu in
theorem flat_physical_slot_pull (i : (A).Chart) (k : ZMod ((A).order i))
    (y : Plane) (hy : y ∈ (A).domain i) (v : Fibre) (u : Plane) :
    let a := (A).deck i k y
    let s := fun x => (SI) i x ((SW) i k x v)
    let t := fun x => (SI) i x v
    (PS) i y ((orderedCovariantTensor (Conn) i s y).curryLeft u) =
      (SW) i k y ((PS) i a
        ((orderedCovariantTensor (Conn) i t a).curryLeft (fderiv ℝ ((A).deck i k) y u))) := by
  intro a s₀ t
  have ha := (A).deck_mem i k y hy
  have hs := P038Geometry.originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn w.Q hR i
  have hm := flat_srcWeight_smooth x d n S hS hAb pos anchor hn w hR i k
  have hSections := k036_call (deckSectionsAt ((F1) i))
    [(A).domain i, (SI) i, (SW) i k, v, hs, hm]
  have hCd (r : Plane) (b : (F) i) :
      (B).deck i k ((c) i y r b) =
        (c) i a ((A).deckDerivative i k y r) ((B).deck i k b) := by
    rfl
  have hMove (z : Plane) (hz : z ∈ (A).domain i) :
      t ((A).deck i k z) = (R1).deck i k z (s₀ z) :=
    flat_physical_forward x d n S hS hAb pos anchor hn w hR i k z hz v
  have hd := k036_call (covariant_deck_slot (A) w.Q.D7.laws (F) (B) (g) (c))
    [(BL), i, k, y, hy, s₀, t, hSections.1, hSections.2, hMove, hCd, u]
  let slot := fun r : Plane => (orderedCovariantTensor (Conn) i t a).curryLeft r
  have hr := P038Geometry.originalPhysicalSource_inverse_source x d n S hS hAb pos anchor hn w.Q hR
    i a ha (slot ((A).deckDerivative i k y u))
  k036_bind (deckSlotAt ((F1) i))
    from_slots [(PS) i y, (PS) i a, (SI) i a, (R1).deck i (-k) a,
      (orderedCovariantTensor (Conn) i s₀ y).curryLeft u, slot,
      ((A).deckDerivative i k y).toContinuousLinearMap, fderiv ℝ ((A).deck i k) y, u,
      hd, GG29Construction.deckDerivative_eq_fderiv (A) i k y hy, hr]

#print axioms flat_physical_forward
#print axioms flat_physical_slot_pull
end Knot036.Clear
end

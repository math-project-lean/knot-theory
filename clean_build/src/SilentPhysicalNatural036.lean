import SilentPhysicalDeck036
import FlatTwelvePrimal036
import FlatDeckIdentity036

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
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q


open NativeFiniteJets NativeInvariantSmoothing
local notation "SI" => P038Geometry.originalPhysicalSourceInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "T" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "Conn" => Trivial.silent (A) (F) w.Q.D8.metric
local notation "g" => w.Q.D8.metric
local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "field" => primal_field (A) (F) (g) (Conn).coefficient (H)

open P043NativeChannelCores
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "L" => flat_chartOp x d n S hS hAb pos anchor hn w hR
local notation "F0" => (fun j => NativeOrdered 4 0 ((F) j))
local notation "F2" => (fun j => NativeAlternating 4 2 ((F) j))
local notation "FT" => (fun j => (F0) j × (F2) j)
local notation "RT" => _root_.P038.NativeProductTransport.transport (A) F0 F2
  (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport

open P039OriginalChannelDensity
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion



local notation "FrameAt" => fun l : Label (A) =>
  P038Geometry.actualTangentFrameCLE w.Q.D8.metric (patch (A) l)


open Gaussian

open P038TargetLocalized P053.DeckReconstruction
local notation "SW" => flat_srcWeight x d n S hS hAb pos anchor hn w hR
local notation "TW" => flat_tgtWeight x d n S hS hAb pos anchor hn w hR
local notation "B" => (Trivial.neutral (N).D28.native)
local notation "c" => (Conn).coefficient
local notation "R1" => (GG29Construction.orderedData (A) (F) (B) 1).toNativeLinearTransport
local instance (i : (A).Chart) : NeZero ((A).order i) := ⟨((A).order_pos i).ne'⟩

local notation "Rₜ" => (RT)
local notation "Iₜ" => reconstructionInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "Pₜ" => (fun (j : (A).Chart) (z : E4) => ((T) j z).comp
  (P053.DeckReconstruction.pairRead (A) (F) j))

include hphi mu in
theorem flat_chart_natural (i : (A).Chart) (k : ZMod ((A).order i))
    (f : Plane → Fibre) (hf : ContDiffOn ℝ ∞ f ((A).domain i)) (y : Plane)
    (hy : y ∈ (A).domain i) :
    (L) i (fun z => (SW) i k z (f ((A).deck i k z))) y =
      (TW) i k y ((L) i f ((A).deck i k y)) := by
  let a := (A).deck i k y
  let u := fun z => (SW) i k z (f ((A).deck i k z))
  let s₀ := fun z => (SI) i z (u z)
  let t := fun z => (SI) i z (f z)
  let D₀ := (field) i
  have hB := (BL)
  have ha := (A).deck_mem i k y hy
  have hs := P038Geometry.originalPhysicalSourceInverse_smooth x d n S hS hAb pos anchor hn w.Q hR i
  have hm := flat_srcWeight_smooth x d n S hS hAb pos anchor hn w hR i k
  have hu : ContDiffOn ℝ ∞ u ((A).domain i) :=
    hm.clm_apply (hf.comp ((A).deck_smooth i k) (fun z hz => (A).deck_mem i k z hz))
  have h₁ : ContDiffOn ℝ ∞ s₀ ((A).domain i) := hs.clm_apply hu
  have h₂ : ContDiffOn ℝ ∞ t ((A).domain i) := hs.clm_apply hf
  have hCd (r : Plane) (b : (F) i) :
      (B).deck i k ((c) i y r b) =
        (c) i a ((A).deckDerivative i k y r) ((B).deck i k b) := by
    rfl
  have hMove (z : Plane) (hz : z ∈ (A).domain i) :
      t ((A).deck i k z) = (R1).deck i k z (s₀ z) :=
    flat_physical_forward x d n S hS hAb pos anchor hn w hR i k z hz _
  have hH : NativeHodgeTwoLaws (A) (F) (B)
      (GG29Construction.alternatingData (A) (F) (B) 2) (H) := by
    k036_done clearStar x d n S hS hAb pos anchor hn w hR
  have hd : D₀ t a = (Rₜ).deck i k y (D₀ s₀ y) := by
    k036_bind (primal_transport (A) w.Q.D7.laws (F) (B) (g) (c) (H))
      from_slots [hH,i,k,y,hy,s₀,t,h₁,h₂,hMove,hCd]
  have hr : (Iₜ) i a ((L) i f a) = D₀ t a := by
    k036_done flat_chart_return x d n S hS hAb pos anchor hn w hR i f a ha
  let Te := clearTensor x d n S hS hAb pos anchor hn w hR
  have hl := _root_.P038.NativeProductTransport.laws (A) w.Q.D7.laws (F0) (F2)
    (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport (Te.ordered_laws 0)
      (Te.alternating_laws 2)
  have hbk := backward_forward (A) w.Q.D7.laws (FT) (Rₜ) hl i k y hy (D₀ s₀ y)
  have hq : (Rₜ).deck i (-k) a ((Iₜ) i a ((L) i f a)) = D₀ s₀ y :=
    (congrArg ((Rₜ).deck i (-k) a) (hr.trans hd)).trans hbk
  have hq' := congrArg ((Pₜ) i y) hq
  k036_done hq'.symm

#print axioms flat_chart_natural
end Knot036.Clear
end

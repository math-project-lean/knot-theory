import ChartSmoothCompactInverse
import NeutralPost036
import GeometryTargetInverseSelfDual
import NeutralSpace036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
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
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q
local notation "inv" => P038Geometry.originalPhysicalTargetInverse x d n S hS hAb pos anchor hn w.Q hR


theorem flat_target_post (i : (A).Chart) (K : Set E4) (hc : IsCompact K) (hu : K ⊆ (A).domain i)
    (hG : ∀ g, (A).deck i g '' K = K) (v : E4 → EuclideanSpace ℝ (Fin 12))
    (hv : ContDiff ℝ ∞ v) (hs : ∀ z ∉ K, v z = 0) :
    ∃ s : (CC).TargetCore,
      (∀ z : E4, (s.1.val i z Fin.elim0, s.2.val.val i z) =
        (P038NativePacket.average (A) (fun j => NativeOrdered 4 0 ((F) j))
          (R₀).toNativeLinearTransport i
          (fun y => (continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm (((inv) i y (v y)).1))
          z Fin.elim0,
        P038NativePacket.average (A) (fun j => NativeAlternating 4 2 ((F) j))
          (R₂).toNativeLinearTransport i (fun y => ((inv) i y (v y)).2) z)) ∧
      ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K →
        (s.1.val j z Fin.elim0, s.2.val.val j z) = 0 := by
  let f := fun z : E4 => (inv) i z (v z)
  have hInverse := P038Geometry.originalPhysicalTargetInverse_smooth
    x d n S hS hAb pos anchor hn w.Q hR i
  have hh := Knot036.Chart.compact_inverse_smooth ((A).domain_open i) hc hu hv hs hInverse
  have hZero := hh.2
  have hSmooth := hh.1
  let L := (continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm
  let f₀ := fun z : E4 => L (f z).1
  let f₂ := fun z : E4 => (f z).2
  have hSmooth₀ : ContDiff ℝ ∞ f₀ := L.contDiff.comp hSmooth.fst
  have hSmooth₂ : ContDiff ℝ ∞ f₂ := hSmooth.snd
  have hZero₀ (z : E4) (hz : z ∉ K) : f₀ z = 0 :=
    (congrArg (fun p : (F) i × NativeAlternating 4 2 ((F) i) => L p.1) (hZero z hz)).trans
      (L.map_zero)
  have hZero₂ (z : E4) (hz : z ∉ K) : f₂ z = 0 :=
    congrArg Prod.snd (hZero z hz)
  have hSD (z : E4) (hz : z ∈ (A).domain i) : (H).star i z (f₂ z) = f₂ z :=
    P038Geometry.originalPhysicalTargetInverse_selfDual x d n S hS hAb pos anchor hn w.Q hR i z hz (v z)
  let B := (N).D28.native
  have hl : P038NativePacket.DeckLocal (A) := P038NativePacketOriginal.original_deckLocal x d n S anchor hn w.Q
  have packetExists0 := post_ordered B w.Q.D7.laws hl 0 i K hc hu hG f₀ hSmooth₀ hZero₀
  let p₀ := packetExists0.choose
  have h₀ := packetExists0.choose_spec
  have packetExists1 := post_sd B w.Q.D7.laws hl (H)
    (clearStar x d n S hS hAb pos anchor hn w hR) i K hc hu hG f₂ hSmooth₂ hZero₂ hSD
  let p₂ := packetExists1.choose
  have sd := packetExists1.choose_spec.1
  have h₂ := packetExists1.choose_spec.2
  let s : (CC).TargetCore := (p₀.val,⟨p₂.val,sd⟩)
  refine ⟨s, ?_, ?_⟩
  · intro z
    have ht := congrArg (fun a : NativeOrdered 4 0 ((F) i) => a Fin.elim0) (congrFun h₀ z)
    k036_done congrArg₂ Prod.mk ht (congrFun h₂ z)
  · intro j z hz hOff
    have ht := congrArg (fun a : NativeOrdered 4 0 ((F) j) => a Fin.elim0)
      (p₀.property.2 j z hz hOff)
    k036_done congrArg₂ Prod.mk ht (p₂.property.2 j z hz hOff)
#print axioms flat_target_post

end Knot036.Clear
end

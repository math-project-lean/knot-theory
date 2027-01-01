import K036ExplicitApplication
import K036FlatTargetChartTests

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
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2
local notation "inv" => P038Geometry.originalPhysicalTargetInverse x d n S hS hAb pos anchor hn w.Q hR


open P043NativeChannelCores P039OriginalChannelDensity

local notation "V12" => (EuclideanSpace ℝ (Fin 12))
local notation "ν" a:arg => volume.restrict ((A).domain a)
local notation "input" => (CC).targetInsertion 0
local notation "Space" => (CC).TargetSpace 0
local notation "Core" => (CC).TargetCore
local notation "rows" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "slice" => flat_target_slice x d n S hS hAb pos anchor hn w hR hphi mu
local instance : CompleteSpace Space := P043OriginalCompletionInstances.nativeTargetComplete (CC) 0
local notation "read" => flat_tgtRead x d n S hS hAb pos anchor hn w hR hphi mu
local notation "put" => flat_tgtPut x d n S hS hAb pos anchor hn w hR hphi mu

private theorem extendTargetPost {X : Type*} {P : X → Prop}
    (post : ∃ t, P t) (Q : X → Prop) (step : ∀ t, P t → Q t) :
    ∃ t, Q t ∧ P t :=
  post.elim fun t ht => ⟨t, step t ht, ht⟩

private theorem targetRowAtZero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] V12) (a : X) (ha : a = 0) : L a = 0 :=
  (congrArg (fun y => L y) ha).trans L.map_zero

theorem flat_tgt_realize (i : (A).Chart) (K : Set E4) (hc : IsCompact K) (hu : K ⊆ (A).domain i)
    (hG : ∀ g, (A).deck i g '' K = K) (v : E4 → EuclideanSpace ℝ (Fin 12))
    (hv : ContDiff ℝ ∞ v) (hs : ∀ z ∉ K, v z = 0)
    (b : Lp V12 2 (volume : Measure E4)) (hb : (b : E4 → V12) =ᵐ[ν i] v) :
    ∃ s : (CC).TargetCore, input s = put i b ∧
      (∀ z : E4, (s.1.val i z Fin.elim0, s.2.val.val i z) =
        (P038NativePacket.average (A) (fun j => NativeOrdered 4 0 ((F) j))
          (R₀).toNativeLinearTransport i
          (fun y => (continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm (((inv) i y (v y)).1))
          z Fin.elim0,
        P038NativePacket.average (A) (fun j => NativeAlternating 4 2 ((F) j))
          (R₂).toNativeLinearTransport i (fun y => ((inv) i y (v y)).2) z)) ∧
      ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K →
        (s.1.val j z Fin.elim0, s.2.val.val j z) = 0 := by
  have post := k036_call (flat_target_post x d n S hS hAb pos anchor hn w hR hphi mu) [i, K, hc, hu, hG, v, hv, hs]
  have liftPost := extendTargetPost post (fun t : Core => (k036_call (input) [t]) = (k036_call (((put i) : Lp V12 2 (volume : Measure E4) → Space)) [b]))
  refine liftPost ?_
  intro t hpost
  have hd := P043NativeChannelCores.targetInsertion_denseRange (CC) 0
  have hslice := Classical.choose_spec (slice i)
  have hoff (j : (A).Chart) (z : E4) (hz : z ∈ (A).domain j)
      (hp : (A).projection j z ∉ (A).projection i '' (A).domain i) :
      (k036_call (rows) [j, t, z]) = 0 := by
    have outside : (A).projection j z ∉ (A).projection i '' K :=
      fun h => hp (Set.image_mono hu h)
    have h := k036_call (hpost.2) [j, z, hz, outside]
    k036_bind (targetRowAtZero
      (P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR j z))
      from_slots [(t.1.val j z Fin.elim0, t.2.val.val j z), h]
  let he := fun s : Core => k036_call (hslice.2.2.2) [s, t, hoff]
  let hm := fun s : Core => k036_call (flat_target_match x d n S hS hAb pos anchor hn w hR hphi mu) [i, s, t, v, hpost.1]
  k036_bind (synthesis_id (E := Core) volume ((A).domain i) (read i)) from_slots
    [input, k036_call (rows) [i], hd, hslice.2.1, b, v, hb, t, he, hm]

#print axioms flat_tgt_realize
end Knot036.Clear
end

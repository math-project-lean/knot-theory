import ScalarDescent036
import ScalarGradient036
import SupportTransfer036
import FlatBothSlices036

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
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2


open NativeFiniteJets NativeInvariantSmoothing
local notation "T" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "BL" => clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
local notation "P" => Knot036.NativeGraph.plain (CC) (BL)
local notation "rs" => flat_srcRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "rt" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu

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
local notation "PS" => P038Geometry.originalPhysicalSource x d n S hS hAb pos anchor hn w.Q hR
local notation "InS" => (CC).sourceInsertion 0
local notation "InT" => (CC).targetInsertion 0
local notation "μ₀" i:arg => volume.restrict ((A).domain i)
local notation "Src" => (CC).SourceCore
local notation "Tgt" => (CC).TargetCore

local notation "GreenV" => (EuclideanSpace ℝ (Fin 12))

private theorem green_rows_integrable (J : Type*) (Y : Type*) (C : Type*) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U : J → Set E4) (π₀ : J → E4 → Y) (i : J) (ins : C → H)
    (row : J → C → E4 → GreenV)
    (h : ∃ R : H →L[ℝ] Lp GreenV 2 (volume.restrict (U i)), ‖R‖ ≤ 1 ∧
      (∀ s : C, (R (ins s) : E4 → GreenV) =ᵐ[volume.restrict (U i)] row i s) ∧
      (∀ (s : C) (g : Lp GreenV 2 (volume.restrict (U i))), inner ℝ (ins s) (R.adjoint g) =
        ∫ z in U i, inner ℝ (row i s z) (g z)) ∧
      ∀ s t : C, (∀ j z, z ∈ U j → π₀ j z ∉ π₀ i '' U i → row j t z = 0) →
        inner ℝ (ins s) (ins t) = ∫ z in U i, inner ℝ (row i s z) (row i t z))
    (a b : C) : IntegrableOn (fun z => inner ℝ (row i a z) (row i b z)) (U i) := by
  let R := h.choose
  have hr := h.choose_spec.2.1
  refine (L2.integrable_inner (𝕜 := ℝ) (R (ins a)) (R (ins b))).congr ?_
  filter_upwards [hr a, hr b] with z ha hb
  exact congrArg₂ (inner ℝ) ha hb

private theorem green_rows_supported (J : Type*) (Y : Type*) (C : Type*) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U : J → Set E4) (π₀ : J → E4 → Y) (i : J) (ins : C → H)
    (row : J → C → E4 → GreenV)
    (h : ∃ R : H →L[ℝ] Lp GreenV 2 (volume.restrict (U i)), ‖R‖ ≤ 1 ∧
      (∀ s : C, (R (ins s) : E4 → GreenV) =ᵐ[volume.restrict (U i)] row i s) ∧
      (∀ (s : C) (g : Lp GreenV 2 (volume.restrict (U i))), inner ℝ (ins s) (R.adjoint g) =
        ∫ z in U i, inner ℝ (row i s z) (g z)) ∧
      ∀ s t : C, (∀ j z, z ∈ U j → π₀ j z ∉ π₀ i '' U i → row j t z = 0) →
        inner ℝ (ins s) (ins t) = ∫ z in U i, inner ℝ (row i s z) (row i t z))
    (a b : C) (K : Set E4) (hu : K ⊆ U i)
    (hb : ∀ j z, z ∈ U j → π₀ j z ∉ π₀ i '' K → row j b z = 0) :
    inner ℝ (ins a) (ins b) = ∫ z in U i, inner ℝ (row i a z) (row i b z) := by
  refine h.choose_spec.2.2.2 a b ?_
  intro j z hz hp
  exact hb j z hz (fun he => hp (image_mono hu he))

theorem sr_integrable (i : (A).Chart) (a b : Src) :
    IntegrableOn (fun z => inner ℝ ((rs) i a z) ((rs) i b z)) ((A).domain i) := by
  k036_bind (green_rows_integrable ((A).Chart) (ActualTwoCapAttachment x d S.completion)
      Src ((CC).SourceSpace 0) (A).domain) from_slots
    [(A).projection, i, (InS), (rs),
      flat_source_slice x d n S hS hAb pos anchor hn w hR hphi mu i, a, b]

theorem tg_integrable (i : (A).Chart) (a b : Tgt) :
    IntegrableOn (fun z => inner ℝ ((rt) i a z) ((rt) i b z)) ((A).domain i) := by
  k036_bind (green_rows_integrable ((A).Chart) (ActualTwoCapAttachment x d S.completion)
      Tgt ((CC).TargetSpace 0) (A).domain) from_slots
    [(A).projection, i, (InT), (rt),
      flat_target_slice x d n S hS hAb pos anchor hn w hR hphi mu i, a, b]

theorem supported_integrals (i : (A).Chart) (K : Set E4) (hk : IsCompact K)
    (hu : K ⊆ (A).domain i) (s : Src) (a : Src) (b : Tgt)
    (hs : ∀ j z, z ∈ (A).domain j → (A).projection j z ∉ (A).projection i '' K →
      s.val j z = 0) :
    inner ℝ ((InS) a) ((InS) s) = (∫ z in (A).domain i, inner ℝ ((rs) i a z) ((rs) i s z)) ∧
    inner ℝ ((InT) b) ((InT) ((P) s)) =
      (∫ z in (A).domain i, inner ℝ ((rt) i b z) ((rt) i ((P) s) z)) := by
  have ho := plain_off (CC) (BL) i K hk hu s hs
  constructor
  · p053_kernel_application (green_rows_supported ((A).Chart) (ActualTwoCapAttachment x d S.completion)
      Src ((CC).SourceSpace 0) (A).domain)
      [(A).projection, i, (InS), (rs),
      flat_source_slice x d n S hS hAb pos anchor hn w hR hphi mu i, a, s, K, hu,
        fun (j : (A).Chart) (z : E4) (hz : z ∈ (A).domain j)
            (hp : (A).projection j z ∉ (A).projection i '' K) =>
          (congrArg ((PS) j z) (hs j z hz hp)).trans (map_zero ((PS) j z))]
  · p053_kernel_application (green_rows_supported ((A).Chart) (ActualTwoCapAttachment x d S.completion)
      Tgt ((CC).TargetSpace 0) (A).domain)
      [(A).projection, i, (InT), (rt),
      flat_target_slice x d n S hS hAb pos anchor hn w hR hphi mu i, b, (P) s, K, hu,
        fun (j : (A).Chart) (z : E4) (hz : z ∈ (A).domain j)
            (hp : (A).projection j z ∉ (A).projection i '' K) =>
          (congrArg ((T) j z) (ho j z hz hp)).trans (map_zero ((T) j z))]

#print axioms sr_integrable
#print axioms tg_integrable
#print axioms supported_integrals
end Knot036.Coh
end

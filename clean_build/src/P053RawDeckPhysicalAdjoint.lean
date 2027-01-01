import P053DeckPhysicalAdjoint
import P053RawPacketTensorLaws
import P053RawProductTransport
/-! Original physical deck-average adjointness with orientation-free law
proofs. The measure, Jacobian, pairing, finite sum and original packet
values are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
open Set Function MeasureTheory
open scoped BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.RawDeckPairingNative
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : P053RawPacket.AtlasLaws A)
  (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport A F)
  (RL : P053RawPacket.TransportLaws A AL F R)
  (i : A.Chart)
local instance nativeOrderNeZero : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩

/- This inverse law is derived from the original stored native transport
laws at the actual deck-transformed point. -/
include AL RL in
theorem deck_forward_backward (g : ZMod (A.order i)) (x : A.Model)
    (hx : x ∈ A.domain i) (v : F i) :
    R.deck i g x (R.deck i (-g) (A.deck i g x) v) = v := by
  have h := RL.deck_add i g (-g) (A.deck i g x) (A.deck_mem i g x hx) v
  rw [add_neg_cancel, RL.deck_zero i (A.deck i g x) (A.deck_mem i g x hx)] at h
  rw [← A.deck_add i (-g) g x hx, neg_add_cancel, A.deck_zero i x hx] at h
  exact h.symm

/- No alternate averaging map is used: the finite sum is the original
averageRaw, with the same ZMod order normalization and backward transport. -/
theorem average_eq_pullbackAverage (f : A.Model → F i) (x : A.Model)
    (hx : x ∈ A.domain i) :
    P038NativePacket.average A F R i f x =
      P053.DeckPairing.pullbackAverage (A.deck i)
        (fun g y => R.deck i (-g) (A.deck i g y)) f x := by
  simp only [P038NativePacket.average,if_pos hx,P038NativePacket.averageRaw,
    P053.DeckPairing.pullbackAverage,ZMod.card]

variable (μ : Measure A.Model)
  (P : A.Model → F i →L[ℝ] F i →L[ℝ] ℝ)
  (hμ : ∀ᵐ x ∂μ, x ∈ A.domain i)
  (hmeasure : ∀ g : ZMod (A.order i), MeasurePreserving (A.deck i g) μ μ)
  (hphysical : ∀ (g : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
    ∀ v w : F i,
      P (A.deck i g x) (R.deck i g x v) (R.deck i g x w) = P x v w)

/- The actual native average is adjoint to the inclusion of invariant
sections in the same physical L² pairing and the same original chart measure. -/
include AL RL hμ hmeasure hphysical in
theorem integral_average (u f : A.Model → F i)
    (hu : ∀ (g : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      u (A.deck i g x) = R.deck i g x (u x))
    (hintegrable : Integrable (fun x => P x (u x) (f x)) μ) :
    (∫ x, P x (u x) (P038NativePacket.average A F R i f x) ∂μ) =
      ∫ x, P x (u x) (f x) ∂μ := by
  have hraw := P053.DeckPairing.integral_pullbackAverage μ P (A.deck i)
    (fun g x => R.deck i g x)
    (fun g x => R.deck i (-g) (A.deck i g x)) u f hmeasure
    (fun g => hμ.mono (fun x hx => hu g x hx))
    (fun g => hμ.mono (fun x hx v => deck_forward_backward A AL F R RL i g x hx v))
    (fun g => hμ.mono (fun x hx => hphysical g x hx)) hintegrable
  refine (integral_congr_ae ?_).trans hraw
  filter_upwards [hμ] with x hx
  rw [average_eq_pullbackAverage A F R i f x hx]

variable {K : Set A.Model} (η : P038.Cutoffs.NativeCutoff A i K)
  {r : ℕ} (G : A.Model → NativeE r →L[ℝ] F i)

/- The exact cutoff/deck/inverse-frame packet used by original
reconstructCoreStage is adjoint to the same cutoff localization. -/
include AL RL hμ hmeasure hphysical in
theorem integral_actual_field (u : A.Model → F i) (f : A.Model → NativeE r)
    (hu : ∀ (g : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      u (A.deck i g x) = R.deck i g x (u x))
    (hintegrable : Integrable (fun x => P x (η.value x • u x) (G x (f x))) μ) :
    (∫ x, P x (u x) (P038CutoffDeckPacket.field A F R η G f x) ∂μ) =
      ∫ x, P x (η.value x • u x) (G x (f x)) ∂μ := by
  have hηu (g : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
      η.value (A.deck i g x) • u (A.deck i g x) =
        R.deck i g x (η.value x • u x) := by
    rw [η.invariant g x hx,hu g x hx,map_smul]
  have h := integral_average A AL F R RL i μ P hμ hmeasure hphysical
    (fun x => η.value x • u x) (fun x => G x (f x)) hηu hintegrable
  refine (integral_congr_ae ?_).trans h
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [P038CutoffDeckPacket.field_factor A F R η G f x]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul])


include AL RL in
/- The same literal native average under its exact restricted chart measure. -/
theorem integral_average_of_map
    (hdom : ∀ᵐ x ∂μ, x ∈ A.domain i)
    (hmeasurable : ∀ k : ZMod (A.order i), AEMeasurable (A.deck i k) μ)
    (hmap : ∀ k : ZMod (A.order i), Measure.map (A.deck i k) μ = μ)
    (hpair : ∀ (k : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      ∀ v w : F i, P (A.deck i k x) (R.deck i k x v) (R.deck i k x w) = P x v w)
    (u f : A.Model → F i)
    (hu : ∀ (k : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      u (A.deck i k x) = R.deck i k x (u x))
    (hintegrable : Integrable (fun x => P x (u x) (f x)) μ) :
    (∫ x, P x (u x) (P038NativePacket.average A F R i f x) ∂μ) =
      ∫ x, P x (u x) (f x) ∂μ := by
  have hraw := P053.DeckPairing.integral_pullbackAverage_of_map μ P (A.deck i)
    (fun k x => R.deck i k x)
    (fun k x => R.deck i (-k) (A.deck i k x)) u f hmeasurable hmap
    (fun k => hdom.mono (fun x hx => hu k x hx))
    (fun k => hdom.mono (fun x hx v => deck_forward_backward A AL F R RL i k x hx v))
    (fun k => hdom.mono (fun x hx => hpair k x hx)) hintegrable
  refine (integral_congr_ae ?_).trans hraw
  filter_upwards [hdom] with x hx
  rw [average_eq_pullbackAverage A F R i f x hx]

include AL RL in
/- Exact cutoff and physical inverse-frame packet, on the same actual
chart measure. The cutoff is the original invariant cutoff itself. -/
theorem integral_actual_field_of_map
    (hdom : ∀ᵐ x ∂μ, x ∈ A.domain i)
    (hmeasurable : ∀ k : ZMod (A.order i), AEMeasurable (A.deck i k) μ)
    (hmap : ∀ k : ZMod (A.order i), Measure.map (A.deck i k) μ = μ)
    (hpair : ∀ (k : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      ∀ v w : F i, P (A.deck i k x) (R.deck i k x v) (R.deck i k x w) = P x v w)
    (u : A.Model → F i) (f : A.Model → NativeE r)
    (hu : ∀ (k : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      u (A.deck i k x) = R.deck i k x (u x))
    (hintegrable : Integrable (fun x => P x (η.value x • u x) (G x (f x))) μ) :
    (∫ x, P x (u x) (P038CutoffDeckPacket.field A F R η G f x) ∂μ) =
      ∫ x, P x (η.value x • u x) (G x (f x)) ∂μ := by
  have hηu (k : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
      η.value (A.deck i k x) • u (A.deck i k x) =
        R.deck i k x (η.value x • u x) := by
    rw [η.invariant k x hx, hu k x hx, map_smul]
  have h := integral_average_of_map A AL F R RL i μ P hdom hmeasurable hmap hpair
    (fun x => η.value x • u x) (fun x => G x (f x)) hηu hintegrable
  refine (integral_congr_ae ?_).trans h
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [P038CutoffDeckPacket.field_factor A F R η G f x]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul])

end P053.RawDeckPairingNative

/-! Actual geometric suppliers for the preceding packet identity. -/
namespace P053.RawDeckActual
universe u v
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets MeasureTheory
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : P053RawPacket.AtlasLaws A)
  (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F) (BL : P053RawPacket.AdjointLaws A AL F B)
  (g : NativeMetricData A) (i : A.Chart)

section Ordered
variable (q : ℕ)
local notation "O" => (fun j => NativeOrdered A.dimension q (F j))
local notation "R" => (GG29Construction.orderedData A F B q).toNativeLinearTransport
local notation "μ" => DeckPhysicalMeasure.chartMeasure A g i
local notation "Pq" => (fun z => DeckPhysicalPairing.orderedPairingCLM A F g i z q)
variable {K : Set A.Model} (η : P038.Cutoffs.NativeCutoff A i K)
  {r : ℕ}

include AL BL in
/- The original native ordered packet is adjoint in the actual physical
measure. All geometric covariance and change-of-variables inputs are proved
from the supplied native geometry; only the integrability of the literal
pairing and the original section's equivariance remain inputs. -/
theorem ordered_actual_field (G : A.Model → NativeE r →L[ℝ] O i) (u : A.Model → O i) (f : A.Model → NativeE r)
    (hu : ∀ (k : ZMod (A.order i)) (z : A.Model), z ∈ A.domain i →
      u (A.deck i k z) = (R).deck i k z (u z))
    (hint : Integrable (fun z => Pq z (η.value z • u z) (G z (f z))) μ) :
    (∫ z, Pq z (u z) (P038CutoffDeckPacket.field A O R η G f z) ∂μ) =
      ∫ z, Pq z (η.value z • u z) (G z (f z)) ∂μ := by
  exact RawDeckPairingNative.integral_actual_field_of_map A AL O R
    (P053RawPacket.orderedLaws A AL F B BL q) i μ Pq η G
    (DeckPhysicalMeasure.chartMeasure_domain A g i)
    (DeckPhysicalMeasure.deck_aemeasurable A g i)
    (DeckPhysicalMeasure.deck_map_chartMeasure A g i)
    (fun k z hz T U => DeckPhysicalPairing.orderedPairingCLM_deck A F B g i z q k hz T U)
    u f hu hint
end Ordered

section GenuineTarget
local notation "F0" => (fun j => NativeOrdered A.dimension 0 (F j))
local notation "F2" => (fun j => NativeAlternating A.dimension 2 (F j))
local notation "FT" => (fun j => F0 j × F2 j)
local notation "R0" => (GG29Construction.orderedData A F B 0).toNativeLinearTransport
local notation "R2" => (GG29Construction.alternatingData A F B 2).toNativeLinearTransport
local notation "RT" => _root_.P038.NativeProductTransport.transport A F0 F2 R0 R2
local notation "μ" => DeckPhysicalMeasure.chartMeasure A g i
local notation "PT" => (fun z => DeckPhysicalPairing.genuineTargetPairingCLM A F g i z)
variable {K : Set A.Model} (η : P038.Cutoffs.NativeCutoff A i K)
  {r : ℕ}

include AL BL in
/- Genuine scalar/exterior target packet with the exact half-weight on
ordered alternating slots, and the same physical chart measure. -/
theorem genuine_target_actual_field (G : A.Model → NativeE r →L[ℝ] FT i) (u : A.Model → FT i) (f : A.Model → NativeE r)
    (hu : ∀ (k : ZMod (A.order i)) (z : A.Model), z ∈ A.domain i →
      u (A.deck i k z) = (RT).deck i k z (u z))
    (hint : Integrable (fun z => PT z (η.value z • u z) (G z (f z))) μ) :
    (∫ z, PT z (u z) (P038CutoffDeckPacket.field A FT RT η G f z) ∂μ) =
      ∫ z, PT z (η.value z • u z) (G z (f z)) ∂μ := by
  exact RawDeckPairingNative.integral_actual_field_of_map A AL FT RT
    (P053.RawProductTransport.laws A AL F0 F2 R0 R2
      (P053RawPacket.orderedLaws A AL F B BL 0)
      (P053RawPacket.alternatingLaws A AL F B BL 2)) i μ PT η G
    (DeckPhysicalMeasure.chartMeasure_domain A g i)
    (DeckPhysicalMeasure.deck_aemeasurable A g i)
    (DeckPhysicalMeasure.deck_map_chartMeasure A g i)
    (fun k z hz T U => DeckPhysicalPairing.genuineTargetPairingCLM_deck A F B g i z k hz T U)
    u f hu hint
end GenuineTarget
end P053.RawDeckActual

#print axioms P053.RawDeckActual.ordered_actual_field
#print axioms P053.RawDeckActual.genuine_target_actual_field

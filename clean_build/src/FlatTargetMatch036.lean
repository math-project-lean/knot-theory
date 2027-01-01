import FlatTargetPosting036
import FlatClosedTargetFrame036

set_option linter.unusedSectionVars false
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 11500

open Set Filter Topology MeasureTheory
open scoped Topology ENNReal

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
local notation "B" => (Trivial.neutral (N).D28.native)
local notation "R₀" => (clearTensor x d n S hS hAb pos anchor hn w hR).ordered 0
local notation "R₂" => (clearTensor x d n S hS hAb pos anchor hn w hR).alternating 2
local notation "inv" => P038Geometry.originalPhysicalTargetInverse x d n S hS hAb pos anchor hn w.Q hR
local notation "rows" => flat_tgtRows x d n S hS hAb pos anchor hn w hR hphi mu
local notation "phys" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn w.Q hR
local notation "g" => w.Q.D8.metric
local notation "F₀" => (fun (j : (A).Chart) => NativeOrdered 4 0 ((F) j))
local notation "F₂" => (fun (j : (A).Chart) => NativeAlternating 4 2 ((F) j))


private theorem match_posted_eq (V Y : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b c : NativeOrdered 4 0 V × Y)
    (ha : (a.1 Fin.elim0, a.2) = (c.1 Fin.elim0, c.2)) (hb : b = c) : a = b := by
  suffices h : a = c from h.trans hb.symm
  apply Prod.ext
  · apply ContinuousMultilinearMap.ext
    intro k
    have hk : k = (Fin.elim0 : Fin 0 → NativeE 4) := Subsingleton.elim _ _
    subst k
    exact congrArg Prod.fst ha
  · have hs := congrArg Prod.snd ha
    exact hs

private theorem match_bridge (V Y : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : Set E4) (K : Type) (r : E4 → ℝ)
    (P : E4 → (NativeOrdered 4 0 V × Y) → (NativeOrdered 4 0 V × Y) → ℝ)
    (T : E4 → (NativeOrdered 4 0 V × Y) → EuclideanSpace ℝ (Fin 12))
    (sd : E4 → Y → Prop)
    (U W f c : E4 → NativeOrdered 4 0 V × Y)
    (v : E4 → EuclideanSpace ℝ (Fin 12))
    (avg : (E4 → NativeOrdered 4 0 V × Y) → E4 → NativeOrdered 4 0 V × Y)
    (deck : K → E4 → E4)
    (tr : K → E4 → (NativeOrdered 4 0 V × Y) → NativeOrdered 4 0 V × Y)
    (hD : MeasurableSet D) (hm : AEMeasurable r (volume.restrict D)) (hp : ∀ z, 0 ≤ r z)
    (ht : ∀ z, ((W z).1 Fin.elim0, (W z).2) = ((c z).1 Fin.elim0, (c z).2))
    (ha : ∀ z, avg f z = c z)
    (hU : ∀ z ∈ D, sd z (U z).2) (hW : ∀ z ∈ D, sd z (W z).2)
    (hf : ∀ z ∈ D, sd z (f z).2)
    (hPair : ∀ z ∈ D, ∀ a b : NativeOrdered 4 0 V × Y, sd z a.2 → sd z b.2 →
      r z * P z a b = inner ℝ (T z a) (T z b))
    (hInv : ∀ z : D, T z.val (f z.val) = v z.val)
    (h₀ : ∀ k z, z ∈ D → (U (deck k z)).1 = (tr k z (U z)).1)
    (h₂ : ∀ k z, z ∈ D → (U (deck k z)).2 = (tr k z (U z)).2)
    (hCollapse : ∀ a b : E4 → NativeOrdered 4 0 V × Y,
      (∀ k z, z ∈ D → a (deck k z) = tr k z (a z)) →
      Integrable (fun z => P z (a z) (b z))
        ((volume.restrict D).withDensity (fun z => ENNReal.ofReal (r z))) →
      (∫ z, P z (a z) (avg b z) ∂(volume.restrict D).withDensity (fun z => ENNReal.ofReal (r z))) =
        ∫ z, P z (a z) (b z) ∂(volume.restrict D).withDensity (fun z => ENNReal.ofReal (r z)))
    (hi : Integrable (fun z => inner ℝ (T z (U z)) (v z)) (volume.restrict D)) :
    (∫ z in D, inner ℝ (T z (U z)) (T z (W z))) =
      ∫ z in D, inner ℝ (T z (U z)) (v z) := by
  let ν := volume.restrict D
  have hDom : ∀ᵐ z ∂ν, z ∈ D := ae_restrict_mem hD
  have hNonneg : ∀ᵐ z ∂ν, 0 ≤ r z := Filter.Eventually.of_forall hp
  have hLeft : ∀ᵐ z ∂ν, r z * P z (U z) (avg f z) = inner ℝ (T z (U z)) (T z (W z)) := by
    filter_upwards [hDom] with z hz
    have he := match_posted_eq V Y (W z) (avg f z) (c z) (ht z) (ha z)
    rw [← he]
    exact hPair z hz (U z) (W z) (hU z hz) (hW z hz)
  have hRight : ∀ᵐ z ∂ν, r z * P z (U z) (f z) = inner ℝ (T z (U z)) (v z) := by
    filter_upwards [hDom] with z hz
    have he : T z (f z) = v z := hInv ⟨z, hz⟩
    exact (hPair z hz (U z) (f z) (hU z hz) (hf z hz)).trans
      (congrArg (fun b => inner ℝ (T z (U z)) b) he)
  have hL := density_transport ν r (fun z => P z (U z) (avg f z))
    (fun z => inner ℝ (T z (U z)) (T z (W z))) hm hNonneg hLeft
  have hR' := density_transport ν r (fun z => P z (U z) (f z))
    (fun z => inner ℝ (T z (U z)) (v z)) hm hNonneg hRight
  have hCov : ∀ k z, z ∈ D → U (deck k z) = tr k z (U z) :=
    fun k z hz => Prod.ext (h₀ k z hz) (h₂ k z hz)
  exact hL.2.symm.trans ((hCollapse U f hCov (hR'.1.mpr hi)).trans hR'.2)

theorem flat_target_match (i : (A).Chart) (s t : (CC).TargetCore)
    (v : E4 → EuclideanSpace ℝ (Fin 12))
    (ht : ∀ z : E4, (t.1.val i z Fin.elim0, t.2.val.val i z) =
      (P038NativePacket.average (A) (F₀) (R₀).toNativeLinearTransport i
        (fun y => (continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm (((inv) i y (v y)).1))
        z Fin.elim0,
      P038NativePacket.average (A) (F₂) (R₂).toNativeLinearTransport i
        (fun y => ((inv) i y (v y)).2) z))
    (hi : Integrable (fun z => inner ℝ ((rows) i s z) (v z)) (volume.restrict ((A).domain i))) :
    (∫ z in (A).domain i, inner ℝ ((rows) i s z) ((rows) i t z)) =
      ∫ z in (A).domain i, inner ℝ ((rows) i s z) (v z) := by
  let ν := volume.restrict ((A).domain i)
  let r := P053.DeckPhysicalMeasure.density (A) (g) i
  let P := fun (z : E4) (a b : (F₀) i × (F₂) i) =>
    P053.DeckPhysicalPairing.genuineTargetPairingCLM (A) (F) (g) i z a b
  let U := fun (z : E4) => (s.1.val i z, s.2.val.val i z)
  let W := fun (z : E4) => (t.1.val i z, t.2.val.val i z)
  let f := fun (z : E4) =>
    ((continuousMultilinearCurryFin0 ℝ E4 ((F) i)).symm (((inv) i z (v z)).1), ((inv) i z (v z)).2)
  let RT := _root_.P038.NativeProductTransport.transport (A) (F₀) (F₂)
    (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport
  let avg := P038NativePacket.average (A) (fun j => (F₀) j × (F₂) j) RT i
  let c := fun z : E4 =>
    (P038NativePacket.average (A) (F₀) (R₀).toNativeLinearTransport i (fun y => (f y).1) z,
     P038NativePacket.average (A) (F₂) (R₂).toNativeLinearTransport i (fun y => (f y).2) z)
  let T := fun (z : E4) (a : (F₀) i × (F₂) i) => (phys) i z (a.1 Fin.elim0, a.2)
  let sd := fun (z : E4) (b : (F₂) i) =>
    (P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn w.Q).star i z b = b
  let tr := fun (k : ZMod ((A).order i)) (z : E4) (a : (F₀) i × (F₂) i) => RT.deck i k z a
  have hMeas : AEMeasurable r ν :=
    ((P053.DeckPhysicalMeasure.density_continuous (A) (g) i).aestronglyMeasurable
      ((A).domain_open i).measurableSet).aemeasurable
  have hB : NativeAdjointLaws (A) w.Q.D7.laws (F) (B) := by
    k036_done clearLaws x d n S hS hAb pos anchor hn w hR hphi mu
  k036_bind (match_bridge ((F) i) ((F₂) i) ((A).domain i)) from_slots [
    ZMod ((A).order i), r, P, T, sd, U, W, f, c, v, avg,
    (fun (k : ZMod ((A).order i)) (z : E4) => (A).deck i k z), tr,
    ((A).domain_open i).measurableSet, hMeas, P053.DeckPhysicalMeasure.density_nonneg (A) (g) i,
    ht, collapse_average_pair (A) (F₀) (F₂) (R₀).toNativeLinearTransport (R₂).toNativeLinearTransport i f,
    s.2.property i, t.2.property i,
    (fun (z : E4) (hz : z ∈ (A).domain i) => P038Geometry.originalPhysicalTargetInverse_selfDual
      x d n S hS hAb pos anchor hn w.Q hR i z hz (v z)),
    target_physical_pair x d n S hS hAb pos anchor hn w.Q hR i,
    (fun z : ↑((A).domain i) => P038Geometry.originalPhysicalTarget_target_inverse
      x d n S hS hAb pos anchor hn w.Q hR i z (v z.val)),
    s.1.property.2.1.1 i, s.2.val.property.2.1.1 i,
    collapse_target (A) w.Q.D7.laws (F) (B) hB (g) i, hi]

#print axioms flat_target_match

end Knot036.Clear
end

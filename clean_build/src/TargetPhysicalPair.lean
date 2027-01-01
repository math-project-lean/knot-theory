import FastBound
import P053DeckPhysicalAdjoint
import GeometryOriginalOutputPairing

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10600

open Set Topology MeasureTheory
open scoped BigOperators

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261114.NormalizedTarget058
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GG28Construction

private theorem finite_frame_inner {J E Y : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (ev : J → E →ₗ[ℝ] Y) (h : ∀ a : E, ‖a‖ ^ 2 = ∑ j, ‖ev j a‖ ^ 2)
    (a b : E) :
    inner ℝ a b = ∑ j, inner ℝ (ev j a) (ev j b) := by
  have hAdd := norm_add_sq_real a b
  rw [h (a + b), h a, h b] at hAdd
  have hSum : (∑ j, ‖ev j (a + b)‖ ^ 2) =
      (∑ j, ‖ev j a‖ ^ 2) + 2 * (∑ j, inner ℝ (ev j a) (ev j b)) + (∑ j, ‖ev j b‖ ^ 2) := by
    simp only [map_add, norm_add_sq_real, Finset.sum_add_distrib, Finset.mul_sum]
  linarith only [hAdd, hSum]

private theorem add_div_two (a b : ℝ) : a + b / 2 = a + (1 / 2 : ℝ) * b := by ring

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n) (Q : P026OriginalContext.C0 x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "g" => Q.D8.metric
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn Q
local notation "R" => P038Geometry.originalPhysicalTarget x d n S hS hAb pos anchor hn Q hR
local notation "H" => P030ExactHodge.originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hR).D28.native


theorem target_physical_pair (i : Q.D7.native.Chart) (z : E4) (hz : z ∈ (A).domain i)
    (u v : NativeOrdered 4 0 ((F) i) × NativeAlternating 4 2 ((F) i))
    (hu : (H).star i z u.2 = u.2) (hv : (H).star i z v.2 = v.2) :
    (ρ) i z * P053.DeckPhysicalPairing.genuineTargetPairingCLM (A) (F) (g) i z u v =
      inner ℝ ((R) i z (u.1 Fin.elim0, u.2)) ((R) i z (v.1 Fin.elim0, v.2)) := by
  let SD := P030PointwiseTarget.SD (A) (F) (H) (g) (B) i z hz
  let a : SD := ⟨u.2, by k036_done hu⟩
  let b : SD := ⟨v.2, by k036_done hv⟩
  let p : P030PointwiseTarget.Exterior (A) (F) (H) (g) (B) i z hz :=
    ⟨u.1 Fin.elim0, a⟩
  let q : P030PointwiseTarget.Exterior (A) (F) (H) (g) (B) i z hz :=
    ⟨v.1 Fin.elim0, b⟩
  let e := Geometry.GG37.nativeMetricFrame (A) (g) i z
  let ev (k : Fin 2 → Fin (A).dimension) : SD →ₗ[ℝ] ((F) i) := {
    toFun := fun (c : SD) => c.val (fun j => e (k j))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hSD (c : SD) : ‖c‖ ^ 2 = ∑ k, ‖ev k c‖ ^ 2 := by
    k036_done Geometry.GG37.actualGenuineMetric_norm_sq (A) (F) (H) (g) (B) i z hz c
  have hTwo : inner ℝ a b = NativeFiniteJets.nativeOrderedPairing (g) i z
      u.2.toContinuousMultilinearMap v.2.toContinuousMultilinearMap := by
    have h := NativeFiniteJets.nativeOrderedPairing_eq_frame (V := (F)) (q := 2)
      (g) i z hz u.2.toContinuousMultilinearMap v.2.toContinuousMultilinearMap
    k036_done (finite_frame_inner ev hSD a b).trans h
  have hZero : inner ℝ (u.1 Fin.elim0) (v.1 Fin.elim0) =
      NativeFiniteJets.nativeOrderedPairing (g) i z u.1 v.1 := by
    have h := NativeFiniteJets.nativeOrderedPairing_eq_frame (V := (F)) (q := 0)
      (g) i z hz u.1 v.1
    refine Eq.trans ?_ h
    symm
    refine (Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Fin (A).dimension)).trans ?_
    exact congrArg (fun w : Fin 0 → E4 => inner ℝ (u.1 w) (v.1 w)) (Subsingleton.elim _ _)
  have hExterior : inner ℝ p q = inner ℝ (u.1 Fin.elim0) (v.1 Fin.elim0) + inner ℝ a b / 2 := by
    k036_done exterior_inner ((F) i) SD p q
  have hComponents := congrArg₂ (fun α β : ℝ => α + (1 / 2 : ℝ) * β) hZero hTwo
  have hNative := P053.DeckPhysicalPairing.genuineTargetPairingCLM_eq (A) (F) (g) i z hz u v
  have hComparison : inner ℝ p q = P053.DeckPhysicalPairing.genuineTargetPairingCLM (A) (F) (g) i z u v :=
    hExterior.trans ((add_div_two _ _).trans (hComponents.trans hNative.symm))
  have hPhysical := P038Geometry.originalPhysicalTarget_pairing
    x d n S hS hAb pos anchor hn Q hR i z hz p q
  k036_done (congrArg (fun t : ℝ => (ρ) i z * t) hComparison.symm).trans hPhysical.symm

#print axioms target_physical_pair

end Knot036.Chart
end

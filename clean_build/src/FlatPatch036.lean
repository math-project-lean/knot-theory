import SlotLaw036
import CovariantFlat036
import FrameFacts036
import CapFrames036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry


open Knot036.Coh
open Knot036.Gaussian
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "O" => NativeOrdered 4 1 W
local notation "AA" => NativeAlternating 4 2 W
local notation "TT" => W × NativeAlternating 4 2 W
variable {U : Set Plane} {ρ : Plane → ℝ} {R : Plane → Frame4} {Γ : TangentConn}
    {H : Plane → NativeAlternating 4 2 W →L[ℝ] NativeAlternating 4 2 W}
    {P : (Plane → NativeOrdered 4 1 W) → Plane → W × NativeAlternating 4 2 W}
    {T : Plane → (W × NativeAlternating 4 2 W) →L[ℝ] Fibre}

def flat_patch (U : Set Plane) (ρ : Plane → ℝ) (R : Plane → Frame4) (Γ : TangentConn)
    (H : Plane → AA →L[ℝ] AA)
    (P : (Plane → O) → Plane → TT) (T : Plane → TT →L[ℝ] Fibre) : Prop :=
  FrameFacts U R Γ (fun z => Real.sqrt (ρ z)) ∧
  ∀ z ∈ U, 0 < ρ z ∧ ρ z * (R z).toContinuousLinearMap.det = 1 ∧
    slot_law (frameVector (R z)) (Γ z) (H z) (fun s => P s z) (T z) z ∧
    ∀ (t : AA) (k : Fin 6), let e := frameVector (R z)
      H z t ![e (pairFirst k), e (pairSecond k)] =
        t ![e (pairFirst (complementaryPair k)),e (pairSecond (complementaryPair k))]

def local_dual_eq (U : Set Plane) (ρ : Plane → ℝ) (P : (Plane → O) → Plane → TT)
    (T : Plane → TT →L[ℝ] Fibre) (b : Plane → TT) : Prop :=
  ∀ f : Plane → O, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
    (∫ z in U, ρ z * inner ℝ (T z (b z)) (T z (P f z))) = 0

theorem output_fixed (d : flat_patch U ρ R Γ H P T) (s : Plane → O)
    {z : Plane} (hz : z ∈ U) : H z (P s z).2 = (P s z).2 := by
  have h := (d.2 z hz).2.2.1
  obtain ⟨q,_,hq⟩ := h.2.1 s
  change (P s z).2 = _ at hq
  rw [hq,map_smul,map_smul,map_add,h.2.2.1 q,add_comm]

theorem test_slots (d : flat_patch U ρ R Γ H P T) (s : Plane → O)
    {z : Plane} (hz : z ∈ U) (b : TT) (hb : H z b.2 = b.2) :
    let e := frameVector (R z)
    inner ℝ (T z b) (T z (P s z)) = inner ℝ b.1 (P s z).1 + (1/2:ℝ) *
      ∑ k : Fin 2 → Fin 4, inner ℝ (b.2 (fun j => e (k j))) ((P s z).2 (fun j => e (k j))) :=
  (d.2 z hz).2.2.1.2.2.2 b (P s z) hb (output_fixed d s hz)

#print axioms flat_patch
#print axioms local_dual_eq
#print axioms output_fixed
#print axioms test_slots
end Knot036.Tail
end

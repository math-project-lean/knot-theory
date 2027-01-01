import LocalPair
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02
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
open KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets


variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "OO" => NativeOrdered d 1 W
local notation "AA" => NativeAlternating d 2 W
local notation "TT" => W × NativeAlternating d 2 W
local notation "XX" => NativeE d

def slot_law (e : Fin d → XX) (Γ : XX →L[ℝ] XX →L[ℝ] XX) (H : AA →L[ℝ] AA)
    (P : (XX → OO) → TT) (T : TT →L[ℝ] Fibre) (z : XX) : Prop :=
  (∀ s : XX → OO, (P s).1 =
    -∑ j, (fderiv ℝ s z (e j) ![e j] - s z ![Γ (e j) (e j)])) ∧
  (∀ s : XX → OO, ∃ t : AA,
    (∀ u v, t ![u,v] = fderiv ℝ s z u ![v] - fderiv ℝ s z v ![u]) ∧
    (P s).2 = Real.sqrt 2 • ((1/2:ℝ) • (t + H t))) ∧
  (∀ t, H (H t) = t) ∧
  (∀ a b : TT, H a.2 = a.2 → H b.2 = b.2 →
    inner ℝ (T a) (T b) = inner ℝ a.1 b.1 + (1/2:ℝ) *
      ∑ k : Fin 2 → Fin d, inner ℝ (a.2 (fun j => e (k j))) (b.2 (fun j => e (k j))))

theorem slot_inner (e : Fin d → XX) (H : AA →L[ℝ] AA) (T : TT →L[ℝ] Fibre)
    (hn : ∀ a : TT, H a.2 = a.2 → ‖T a‖ ^ 2 = ‖a.1‖ ^ 2 + (1/2:ℝ) *
      orderedCoefficientEnergy e a.2.toContinuousMultilinearMap)
    (a b : TT) (ha : H a.2 = a.2) (hb : H b.2 = b.2) :
    inner ℝ (T a) (T b) = inner ℝ a.1 b.1 + (1/2:ℝ) *
      ∑ k : Fin 2 → Fin d, inner ℝ (a.2 (fun j => e (k j))) (b.2 (fun j => e (k j))) := by
  have hN (u : TT) (hu : H u.2 = u.2) :
      ‖T u‖ ^ 2 = ‖u.1‖^2 + (1/2:ℝ) *
        ∑ k : Fin 2 → Fin d, ‖u.2 (fun j => e (k j))‖ ^ 2 := hn u hu
  have hs : H (a+b).2 = (a+b).2 := by
    change H (a.2+b.2) = a.2+b.2
    rw [map_add,ha,hb]
  have hv (k : Fin 2 → Fin d) : (a+b).2 (fun j => e (k j)) =
      a.2 (fun j => e (k j)) + b.2 (fun j => e (k j)) := rfl
  have h := hN (a+b) hs
  rw [map_add,norm_add_sq_real,hN a ha,hN b hb,show (a+b).1 = a.1+b.1 from rfl,
    norm_add_sq_real] at h
  simp only [hv,norm_add_sq_real,Finset.sum_add_distrib,← Finset.mul_sum] at h
  linarith only [h]

#print axioms slot_law
#print axioms slot_inner
end Knot036.Tail
end

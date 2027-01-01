import SpinSymbol
import ChartConnection
import GermFrame036
import FrameTwin036
import PointCoefficient

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {W : Set Plane} {R : Plane → Frame4} {Γ : TangentConn}
  {K : Connection RGB} {h φ : Plane → ℝ} {a : FirstMatrix} {b : ZeroMatrix}

local notation "C₀" => srcConn R Γ h K
local notation "C₁" => tgtConn R Γ h K
local notation "a₀" => frameSymbol primary (frameMap R)
local notation "a₁" => frameSymbol secondary (frameMap R)

theorem frozen_agrees (hn : ∀ z ∈ W, ∀ j v, changeA a (R z) z j 0 v =
    P046.SymbolMatrix.asdEuclidean (Pi.single j (1:ℝ)) v) :
    ∀ j, EqOn (a j) ((a₀) j) W := by
  intro k z hz
  rw [freeze_formula a (R z) z (hn z hz) k]
  unfold frameSymbol
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [primary,spinLift_asdSpin]
  rfl

theorem FrameFacts.jets (d : FrameFacts W R Γ h)
    (hk : ContDiffOn ℝ ∞ K W) (hks : skewOn K W)
    (ha : ∀ j, EqOn (a j) ((a₀) j) W) (hb : EqOn b (diracTerm (a₀) (C₀)) W)
    (y : Plane) (hy : y ∈ W) :
    (affineJet (oppA a) (oppB a b) a b R y).rename pack =
      pulledJet R (C₀) (C₁) primary secondary y ∧
    (affineJet a b (oppA a) (oppB a b) R y).rename pack =
      pulledJet R (C₁) (C₀) secondary primary y := by
  have hA (j : Fin 4) : EqOn (oppA a j) ((a₁) j) W := by
    rw [← opp_frame_symbol]
    intro z hz
    rw [oppA,oppA,ha j hz]
  have hB : EqOn (oppB a b) (diracTerm (a₁) (C₁)) W :=
    (oppB_on d.domain ha hb).trans (d.opposite hk hks)
  have hnear := d.domain.mem_nhds hy
  exact ⟨affineDiracGerm _ _ _ _ _ _ _ _ (fun j => (hA j).eventuallyEq_of_mem hnear)
    (fun j => (ha j).eventuallyEq_of_mem hnear)
    (hB.eventuallyEq_of_mem hnear) (hb.eventuallyEq_of_mem hnear),
    affineDiracGerm _ _ _ _ _ _ _ _ (fun j => (ha j).eventuallyEq_of_mem hnear)
    (fun j => (hA j).eventuallyEq_of_mem hnear)
    (hb.eventuallyEq_of_mem hnear) (hB.eventuallyEq_of_mem hnear)⟩

def packedRows (p : Fin 12 → Plane → WavePoly) (y : Plane) : ℕ → KernelMatrix Row :=
  renameMatrix pack (columnsOf p y)

local notation "mass₀" => (((4 * Real.pi)^2)⁻¹ : ℝ)

theorem FrameFacts.solve (d : FrameFacts W R Γ h)
    (hk : ContDiffOn ℝ ∞ K W) (hks : skewOn K W)
    (ha : ∀ j, EqOn (a j) ((a₀) j) W) (hb : EqOn b (diracTerm (a₀) (C₀)) W)
    (r : GaussianAtlas W R φ a b) (y : Plane) (hy : y ∈ W) :
    matrixSolved (pulledJet R (C₀) (C₁) primary secondary y).correct mass₀ (packedRows r.p y) ∧
    matrixSolved (pulledJet R (C₁) (C₀) secondary primary y).correct mass₀ (packedRows r.q y) := by
  obtain ⟨h1,h2⟩ := d.jets hk hks ha hb y hy
  rw [←h1,←h2]
  exact ⟨(r.point_solved y).1.rename pack,(r.point_solved y).2.rename pack⟩

theorem FrameFacts.early (d : FrameFacts W R Γ h)
    (hk : ContDiffOn ℝ ∞ K W) (hks : skewOn K W)
    (ha : ∀ j, EqOn (a j) ((a₀) j) W) (hb : EqOn b (diracTerm (a₀) (C₀)) W)
    (r : GaussianAtlas W R φ a b) (y : Plane) (hy : y ∈ W) :
    ∃ p q, localTravel mass₀ (pullForm (C₀) (R y) y) primary secondary p q (packedRows r.p y) ∧
      localTravel mass₀ (pullForm (C₁) (R y) y) secondary primary p q (packedRows r.q y) := by
  obtain ⟨hP,hQ⟩ := d.solve hk hks ha hb r y hy
  have hM := d.moving hk
  obtain ⟨p,q,he⟩ := travel_at hM y hy mass₀
  exact ⟨p,q,he hM hP,he hM.swapped hQ⟩
#print axioms frozen_agrees
#print axioms FrameFacts.jets
#print axioms packedRows
#print axioms FrameFacts.solve
#print axioms FrameFacts.early
end Knot036.Chart
end

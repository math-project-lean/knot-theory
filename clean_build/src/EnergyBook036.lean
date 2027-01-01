import FrameVolume036
import OneInvariant036
import CapPrincipal036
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
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)

variable (R : ι → Plane → Frame4)

def energy_book : Prop :=
  positive_coords C ρ ∧
  (∀ i, ContDiffOn ℝ ∞ (frameMap (R i)) (C i).target) ∧
  (∀ i z, z ∈ (C i).target → ρ i z * (R i z).toContinuousLinearMap.det = 1) ∧
  ∀ i j, let e := (C i).symm.trans (C j)
    ∀ z ∈ e.source, ∃ g : Metric4,
      (∀ l k, g (frameVector (R j (e z)) l) (frameVector (R j (e z)) k) =
        if l = k then 1 else 0) ∧
      ∀ l k, g (fderiv ℝ e z (frameVector (R i z) l)) (fderiv ℝ e z (frameVector (R i z) k)) =
        if l = k then 1 else 0

def field_pair (a b : NForm M 1) (p : M) : ℝ := by
  classical
  exact if h : ∃ i, p ∈ (C i).source then
    let i := h.choose
    ∑ k, inner ℝ (coord (C i) a.val (C i p) ![frameVector (R i (C i p)) k])
      (coord (C i) b.val (C i p) ![frameVector (R i (C i p)) k])
    else 0

theorem field_pair_chart (h : energy_book C ρ R) (a b : NForm M 1)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) :
    field_pair C R a b ((C i).symm z) =
      ∑ k, inner ℝ (coord (C i) a.val z ![frameVector (R i z) k])
        (coord (C i) b.val z ![frameVector (R i z) k]) := by
  have ho := h.1.1 ((C i).symm z)
  let j := ho.choose
  let e := (C i).symm.trans (C j)
  have hx : z ∈ e.source := ⟨hz,ho.choose_spec⟩
  obtain ⟨g,hg,hg'⟩ := h.2.2.2 i j z hx
  have read (v : NForm M 1) (w : Plane) :
      coord (C i) v.val z ![w] = coord (C j) v.val (e z) ![fderiv ℝ e z w] := by
    rw [chart_coord_change (C i) (C j) _ z hx]
    exact congrArg (coord (C j) v.val (e z)) (show fderiv ℝ e z ∘ ![w] = ![fderiv ℝ e z w]
      from by ext k; fin_cases k; rfl)
  unfold field_pair
  rw [dite_eq_left ho]
  exact (one_invariant _ _ _ _ _ _ _ g hg hg' (read a) (read b)).symm

theorem field_sq_chart (h : energy_book C ρ R) (a : NForm M 1)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) :
    field_pair C R a a ((C i).symm z) =
      ∑ k, ‖coord (C i) a.val z ![frameVector (R i z) k]‖ ^ 2 := by
  rw [field_pair_chart C ρ R h _ _ i z hz]
  simp only [real_inner_self_eq_norm_sq]

theorem chart_cases (h : positive_coords C ρ) (p : M) :
    ∃ i z, z ∈ (C i).target ∧ p = (C i).symm z := by
  obtain ⟨i,hi⟩ := h.1 p
  exact ⟨i,C i p,(C i).toPartialEquiv.map_source hi,((C i).toPartialEquiv.left_inv hi).symm⟩

theorem field_nonneg (h : energy_book C ρ R) (a : NForm M 1) (p : M) :
    0 ≤ field_pair C R a a p := by
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ h.1 p
  rw [field_sq_chart C ρ R h a i z hz]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

#print axioms energy_book
#print axioms field_pair
#print axioms field_pair_chart
#print axioms field_sq_chart
#print axioms chart_cases
#print axioms field_nonneg
end Knot036.Tail
end

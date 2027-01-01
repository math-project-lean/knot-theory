import RollSamples036
import CoreFlow036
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

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

def steady_end (r H : M → ℝ) : Prop :=
  core_cuts C ρ R μ r ∧ Continuous H ∧ (∀ p, 0 < r p → H p = r p) ∧
  tilt_control C R μ H ∧ ∀ a : NForm M 1, dForm a = 0 → ∃ u : NForm M 0, dForm u = a

theorem probe_trivial (h : energy_book C ρ R) :
    (∫ p, cross C ρ 0 0 p ∂μ) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with p
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ h.1 p
  have hz0 : blocks C R 0 i z = 0 := blocks_zero C R _ i z rfl
  rw [cross_chart C ρ R h 0 0 i z hz,hz0]
  simp [qSix]

theorem stream_end (r H : M → ℝ) (hr : steady_end C ρ R μ r H)
    (n : ℕ) (hn : 0 < n) {J : Type*} [Zero J] (G : J → NForm M 2) (h0 : G 0 = 0)
    (hc : ∃ K : Set M, IsCompact K ∧ ∀ j, supportF (G j) ⊆ K)
    (hd : ∀ j, dForm (G j) = 0) (hp : ∀ j, j ≠ 0 → 0 < ∫ p, cross C ρ (G j) (G j) p ∂μ) :
    ∃ q : ℝ, ∀ (a b : NForm M 1) (j : J),
      (weak_div C R μ a ∧ polar C R (0 - dForm a) (-1)) →
      (weak_div C R μ b ∧ polar C R (G j - dForm b) (-1)) →
      ∀ F : ℕ → ℝ, sample_mass μ n H q (stream C R a b) F →
        slowBound F ∧ ((∀ i, F i ^ 2 ≤ F 0 ^ 2) → a = 0 ∧ b = 0 ∧ j = 0) := by
  obtain ⟨K,hK,hGK⟩ := hc
  obtain ⟨h,hH,he,hr,hex⟩ := hr
  obtain ⟨q,hq⟩ := hr K hK
  have hs0 : supportF (0 : NForm M 2) ⊆ K := by rw [zero_support]; exact empty_subset _
  refine ⟨q,fun a b j ha hb F hF => ⟨roll_samples C ρ R μ h.1 n hn H hH a b q F hF
    (hq a ⟨ha.1,0,hs0,ha.2⟩) (hq b ⟨hb.1,G j,hGK j,hb.2⟩),?_⟩⟩
  intro hf
  have hl := growth_core C ρ R μ r h n H he q (stream C R a b) F hF hf
  have ac := core_flow C ρ R μ r h a 0 ha.1 ha.2 (by rw [zero_support]; exact isCompact_empty)
    (by rw [← h0]; exact hd 0) (fun h => (h rfl).elim) (hex a)
    (hl a (fun p => le_add_of_nonneg_right (field_nonneg C ρ R h.1 b p)))
  have bc := core_flow C ρ R μ r h b (G j) hb.1 hb.2 (hK.of_isClosed_subset isClosed_closure (hGK j))
    (hd j) (fun hn => hp j (fun hh => hn ((congrArg G hh).trans h0))) (hex b)
    (hl b (fun p => le_add_of_nonneg_left (field_nonneg C ρ R h.1 a p)))
  refine ⟨ac.1,bc.1,?_⟩
  by_contra hn'
  have hj := hp j hn'
  rw [bc.2,probe_trivial C ρ R μ h.1] at hj
  exact lt_irrefl _ hj

#print axioms steady_end
#print axioms probe_trivial
#print axioms stream_end
end Knot036.Tail
end

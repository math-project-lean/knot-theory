import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-! Local compact estimates used by the actual P043 weight construction.
No lower bound on a noncompact end is asserted. These scalar facts are
applied only after the actual native scalar and chart support are fixed. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01

section CompactBounds
variable {X : Type*} [TopologicalSpace X]

theorem compact_positive_bounds {K : Set X} (hK : IsCompact K)
    {w : X → ℝ} (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ x ∈ K, a ≤ w x) ∧ (∀ x ∈ K, w x ≤ b) := by
  obtain ⟨a, ha, hmin⟩ := hK.exists_forall_le' hw hp
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hw
  refine ⟨a, max 1 b, ha, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hmin, ?_⟩
  intro x hx
  exact (le_abs_self (w x)).trans ((hb x hx).trans (le_max_right _ _))

theorem compact_reciprocal_bounds {K : Set X} (hK : IsCompact K)
    {w : X → ℝ} (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, ‖(w x)⁻¹‖ ≤ b := by
  have hi : ContinuousOn (fun x => (w x)⁻¹) K := hw.inv₀ (fun x hx => (hp x hx).ne')
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hi
  exact ⟨max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x hx => (hb x hx).trans (le_max_right _ _)⟩
end CompactBounds

section NativeChartJets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_native_jet_bound {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ‖iteratedFDeriv ℝ m f z‖ ≤ C := by
  have hc := hf.continuousOn_iteratedFDerivWithin (m := m) (by simp) hU.uniqueDiffOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro z hz
  rw [← iteratedFDerivWithin_of_isOpen m hU (hKU hz)]
  exact (hC z hz).trans (le_max_right _ _)

theorem compact_native_finite_jet_bounds {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ m ≤ k, ∀ z ∈ K, ‖iteratedFDeriv ℝ m f z‖ ≤ C := by
  classical
  choose C hC0 hC using fun m => compact_native_jet_bound hU hK hKU hf m
  refine ⟨∑ j ∈ Finset.range (k + 1), C j,
    Finset.sum_nonneg (fun j _ => hC0 j), ?_⟩
  intro m hm z hz
  exact (hC m z hz).trans
    (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

theorem compact_native_weight_and_reciprocal_jets {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {w : E → ℝ}
    (hw : ContDiffOn ℝ ∞ w U) (hp : ∀ z ∈ U, 0 < w z) (k : ℕ) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (∀ z ∈ K, a ≤ w z) ∧ (∀ z ∈ K, w z ≤ b)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ k, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m w z‖ ≤ C) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ m ≤ k, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => (w y)⁻¹) z‖ ≤ D) := by
  exact ⟨compact_positive_bounds hK (hw.continuousOn.mono hKU) (fun z hz => hp z (hKU hz)),
    compact_native_finite_jet_bounds hU hK hKU hw k,
    compact_native_finite_jet_bounds hU hK hKU
      (hw.inv (fun z hz => (hp z hz).ne')) k⟩

theorem compact_native_ratio_jets {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {w₁ w₂ : E → ℝ}
    (h₁ : ContDiffOn ℝ ∞ w₁ U) (h₂ : ContDiffOn ℝ ∞ w₂ U)
    (hp₂ : ∀ z ∈ U, 0 < w₂ z) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ k, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => w₁ y / w₂ y) z‖ ≤ C :=
  compact_native_finite_jet_bounds hU hK hKU (h₁.div h₂ (fun z hz => (hp₂ z hz).ne')) k

end NativeChartJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043N01

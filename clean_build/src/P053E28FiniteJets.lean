import CutoffTranslatedBounds
import GeometryDensity

/-! Finite, order-dependent E28 budgets on the unchanged native chart.
The cutoff bounds below are constructed from the actual produced compact
cutoffs; no Sobolev estimate or uniform all-orders constant is an input. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open Set Function
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 P038.Cutoffs P038Geometry

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
universe u v

section Cutoffs
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model}

/-- Every derivative through the requested finite order is bounded on all
of the full chart model, because the actual cutoff is compactly supported. -/
theorem cutoff_finite_jet_bound (c : NativeCutoff A i K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : A.Model,
      ‖iteratedFDeriv ℝ j c.value z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := smooth_compact_finiteJetBound isOpen_univ c.compact_carrier
    (subset_univ _) c.smooth.contDiffOn m
  refine ⟨C,hC,?_⟩
  intro j hj z
  by_cases hz : z ∈ c.carrier
  · exact h j hj z hz
  · rw [deriv_zero_of_out c.support_subset j z hz, norm_zero]
    exact hC

def cutoffJetBudget (c : NativeCutoff A i K) (m : ℕ) : ℝ :=
  Classical.choose (cutoff_finite_jet_bound c m)

theorem cutoffJetBudget_nonneg (c : NativeCutoff A i K) (m : ℕ) :
    0 ≤ cutoffJetBudget c m :=
  (Classical.choose_spec (cutoff_finite_jet_bound c m)).1

theorem cutoffJetBudget_bound (c : NativeCutoff A i K) (m j : ℕ)
    (hj : j ≤ m) (z : A.Model) :
    ‖iteratedFDeriv ℝ j c.value z‖ ≤ cutoffJetBudget c m :=
  (Classical.choose_spec (cutoff_finite_jet_bound c m)).2 j hj z

/-- Translation changes the evaluation point and leaves the finite budget
of this same profile unchanged. -/
theorem cutoff_translate_jet_bound (c : NativeCutoff A i K) (m j : ℕ)
    (hj : j ≤ m) (shift z : A.Model) :
    ‖iteratedFDeriv ℝ j (fun x => c.value (x-shift)) z‖ ≤
      cutoffJetBudget c m := by
  rw [iteratedFDeriv_comp_sub]
  exact cutoffJetBudget_bound c m j hj (z-shift)

variable {ι : Type v} [Fintype ι]
  (chart : ι → A.Chart) (compact : ι → Set A.Model)
  (c : ∀ a, NestedCutoffs A (chart a) (compact a))

def finiteCutoffJetBudget (m : ℕ) : ℝ :=
  ∑ a, (cutoffJetBudget (c a).inner m + cutoffJetBudget (c a).middle m +
    cutoffJetBudget (c a).outer m)

theorem finiteCutoffJetBudget_nonneg (m : ℕ) :
    0 ≤ finiteCutoffJetBudget chart compact c m := by
  apply Finset.sum_nonneg
  intro a _
  exact add_nonneg (add_nonneg (cutoffJetBudget_nonneg _ _) (cutoffJetBudget_nonneg _ _))
    (cutoffJetBudget_nonneg _ _)

/-- The finite atlas controls the sum of all three nested cutoff jets.
The same formula also covers one independently translated copy of each
fixed profile, without identifying translated and original chart domains. -/
theorem finite_nested_cutoff_jet_sum (m j : ℕ) (hj : j ≤ m)
    (shift : ι → A.Model) (z : A.Model) :
    (∑ a, (‖iteratedFDeriv ℝ j (fun x => (c a).inner.value (x-shift a)) z‖ +
      ‖iteratedFDeriv ℝ j (fun x => (c a).middle.value (x-shift a)) z‖ +
      ‖iteratedFDeriv ℝ j (fun x => (c a).outer.value (x-shift a)) z‖)) ≤
      finiteCutoffJetBudget chart compact c m := by
  apply Finset.sum_le_sum
  intro a _
  exact add_le_add (add_le_add
    (cutoff_translate_jet_bound (c a).inner m j hj _ _)
    (cutoff_translate_jet_bound (c a).middle m j hj _ _))
    (cutoff_translate_jet_bound (c a).outer m j hj _ _)

/-- On a finite actual chart family its original enlarged carriers have
the explicit overlap bound given by the number of selected charts. -/
theorem finite_enlarged_overlap (z : A.Model) :
    (Finset.univ.filter (fun a => z ∈ (c a).outer.carrier)).card ≤
      Fintype.card ι := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

end Cutoffs

section FiniteCoefficientJets
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι]

/-- A finite sum budget constructed from the actual coefficient functions
and their smooth derivatives on the selected enlarged compact carriers. -/
theorem finite_coefficient_jet_sum
    (U K : ι → Set E) (f : ι → E → F)
    (hU : ∀ a, IsOpen (U a)) (hK : ∀ a, IsCompact (K a))
    (hKU : ∀ a, K a ⊆ U a) (hf : ∀ a, ContDiffOn ℝ ∞ (f a) (U a))
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : E,
      (∑ a, if z ∈ K a then ‖iteratedFDeriv ℝ j (f a) z‖ else 0) ≤ C := by
  classical
  choose B hBnonneg hB using fun a =>
    smooth_compact_finiteJetBound (hU a) (hK a) (hKU a) (hf a) m
  refine ⟨∑ a, B a, Finset.sum_nonneg (fun a _ => hBnonneg a), ?_⟩
  intro j hj z
  apply Finset.sum_le_sum
  intro a _
  by_cases hz : z ∈ K a
  · rw [if_pos hz]
    exact hB a j hj z hz
  · rw [if_neg hz]
    exact hBnonneg a

end FiniteCoefficientJets

/-- The algebraic summation step uses the actual finite overlap count,
not the total size of an infinite translated cover. -/
theorem finite_overlap_sum_bound {ι : Type*} (I : Finset ι)
    (b : ι → ℝ) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hI : I.card ≤ N) (hb : ∀ a ∈ I, b a ≤ C) :
    ∑ a ∈ I, b a ≤ (N : ℝ) * C := by
  calc
    ∑ a ∈ I, b a ≤ ∑ _a ∈ I, C := Finset.sum_le_sum hb
    _ = (I.card : ℝ) * C := by simp
    _ ≤ (N : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hI) hC

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28

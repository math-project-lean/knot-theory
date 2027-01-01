import P053E28FiniteJets
import GG39bTranslatedSquarePartition
import Mathlib.Topology.Compactness.LocallyFinite

/-! The original GG39b fixed grid, including enlarged supports and
distribution reconstruction on compactly supported original tests. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
open Set Function Filter
open scoped Topology BigOperators ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open GG39bFixedGrid

def gridSupportIndices (t : ℝ) : Finset ℤ :=
  (grid_locallyFinite.point_finite t).toFinset

theorem gridSupportIndices_card (t : ℝ) : (gridSupportIndices t).card ≤ 3 := by
  have h := grid_tsupport_overlap_bound t
  rw [Set.ncard_eq_toFinset_card _ (grid_locallyFinite.point_finite t)] at h
  exact h

/-- The sum is over the actual supports at this point, so the bound is
independent of the number of translated charts in the whole cylinder. -/
theorem grid_derivative_sum_bound (m j : ℕ) (hj : j ≤ m) (t : ℝ) :
    (∑ k ∈ gridSupportIndices t, ‖iteratedDeriv j (translated (k : ℝ)) t‖) ≤
      (3 : ℝ) * derivativeBound m :=
  finite_overlap_sum_bound (gridSupportIndices t) _ 3 (derivativeBound m)
    (derivativeBound_positive m).le (gridSupportIndices_card t)
    (fun k _ => translated_derivative_bound m j hj (k : ℝ) t)

/-- The original enlarged guards themselves form a locally finite
translated family. The interval constants come from the original support
inclusion [a-2,a+4], without changing the profile. -/
theorem guard_grid_locallyFinite :
    LocallyFinite (fun k : ℤ => tsupport (translatedGuard (k : ℝ))) := by
  intro t
  refine ⟨Ioo (t-1) (t+1), isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩, ?_⟩
  apply (Set.finite_Icc (⌈t-5⌉ : ℤ) (⌊t+3⌋ : ℤ)).subset
  rintro k ⟨s,hs,hst⟩
  have hsk := translatedGuard_tsupport (k : ℝ) hs
  exact ⟨Int.ceil_le.mpr (by linarith [hsk.2,hst.1]),
    Int.le_floor.mpr (by linarith [hsk.1,hst.2])⟩

def enlargedGridIndices (t : ℝ) : Finset ℤ :=
  (guard_grid_locallyFinite.point_finite t).toFinset

theorem enlargedGridIndices_card (t : ℝ) : (enlargedGridIndices t).card ≤ 7 := by
  have h := guard_grid_tsupport_overlap_bound t
  rw [Set.ncard_eq_toFinset_card _ (guard_grid_locallyFinite.point_finite t)] at h
  exact h

/-- The enlarged profile has its own finite jet budget, obtained from
the same smooth compact guard that GG39b actually constructed. -/
theorem guard_finite_jet_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ t : ℝ,
      ‖iteratedDeriv j guard t‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := guard_compact.exists_bound_iteratedFDeriv guard_smooth m
  refine ⟨C,hC,?_⟩
  intro j hj t
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact h j hj t

def guardJetBudget (m : ℕ) : ℝ := Classical.choose (guard_finite_jet_bound m)

theorem guardJetBudget_nonneg (m : ℕ) : 0 ≤ guardJetBudget m :=
  (Classical.choose_spec (guard_finite_jet_bound m)).1

theorem guardJetBudget_bound (m j : ℕ) (hj : j ≤ m) (t : ℝ) :
    ‖iteratedDeriv j guard t‖ ≤ guardJetBudget m :=
  (Classical.choose_spec (guard_finite_jet_bound m)).2 j hj t

theorem translatedGuard_derivative_bound (m j : ℕ) (hj : j ≤ m) (a t : ℝ) :
    ‖iteratedDeriv j (translatedGuard a) t‖ ≤ guardJetBudget m := by
  change ‖iteratedDeriv j (fun z => guard (z-a)) t‖ ≤ _
  rw [iteratedDeriv_comp_sub_const]
  exact guardJetBudget_bound m j hj (t-a)

theorem enlarged_grid_derivative_sum_bound (m j : ℕ) (hj : j ≤ m) (t : ℝ) :
    (∑ k ∈ enlargedGridIndices t, ‖iteratedDeriv j (translatedGuard (k : ℝ)) t‖) ≤
      (7 : ℝ) * guardJetBudget m :=
  finite_overlap_sum_bound (enlargedGridIndices t) _ 7 (guardJetBudget m)
    (guardJetBudget_nonneg m) (enlargedGridIndices_card t)
    (fun k _ => translatedGuard_derivative_bound m j hj (k : ℝ) t)

/-- Each selected original compact test meets only finitely many members
of the fixed grid. This is the actual finite sum used by a distribution. -/
def compactGridIndices (K : Set ℝ) (hK : IsCompact K) : Finset ℤ :=
  (grid_locallyFinite.finite_nonempty_inter_compact hK).toFinset

theorem compactGridIndices_zero_off (K : Set ℝ) (hK : IsCompact K)
    (k : ℤ) (hk : k ∉ compactGridIndices K hK) (t : ℝ) (ht : t ∈ K) :
    translated (k : ℝ) t = 0 := by
  by_contra hn
  apply hk
  exact ((grid_locallyFinite.finite_nonempty_inter_compact hK).mem_toFinset).mpr
    ⟨t,subset_tsupport _ hn,ht⟩

theorem grid_finsum_square (t : ℝ) : ∑ᶠ k : ℤ, translated (k : ℝ) t ^ 2 = 1 := by
  rw [finsum_eq_finsetSum_of_support_subset _ (s := activeGrid t)]
  · exact grid_square_sum t
  · intro k hk
    by_contra hn
    exact hk (by simp [grid_vanishes_off_active t k hn])

theorem compact_grid_square_sum (K : Set ℝ) (hK : IsCompact K)
    (t : ℝ) (ht : t ∈ K) :
    ∑ k ∈ compactGridIndices K hK, translated (k : ℝ) t ^ 2 = 1 := by
  rw [← grid_finsum_square t]
  symm
  apply finsum_eq_finsetSum_of_support_subset
  intro k hk
  by_contra hn
  exact hk (by simp [compactGridIndices_zero_off K hK k hn t ht])

section Reconstruction
variable {X F V G : Type*}
  [AddCommMonoid F] [Module ℝ F]
  [AddCommMonoid V] [Module ℝ V]
  [AddCommMonoid G] [Module ℝ G]

/-- This statement is natural under the original time coordinate map;
it applies equally to both signs of the original end coordinate. -/
theorem translated_test_function_reconstruction (height : X → ℝ)
    (f : X → F) (K : Set ℝ) (hK : IsCompact K)
    (hSupport : ∀ x, f x ≠ 0 → height x ∈ K) (x : X) :
    ∑ k ∈ compactGridIndices K hK, translated (k : ℝ) (height x)^2 • f x = f x := by
  by_cases hz : f x = 0
  · simp [hz]
  · rw [← Finset.sum_smul,
      compact_grid_square_sum K hK (height x) (hSupport x hz), one_smul]

/-- Reconstruction takes place in the exact test carrier, with the same
evaluation map and the original fixed grid multiplication operators. -/
theorem translated_test_reconstruction (height : X → ℝ)
    (evaluation : V →ₗ[ℝ] (X → F)) (hinj : Function.Injective evaluation)
    (cut : ℤ → V →ₗ[ℝ] V)
    (hcut : ∀ k v x, evaluation (cut k v) x =
      translated (k : ℝ) (height x) • evaluation v x)
    (v : V) (K : Set ℝ) (hK : IsCompact K)
    (hSupport : ∀ x, evaluation v x ≠ 0 → height x ∈ K) :
    ∑ k ∈ compactGridIndices K hK, cut k (cut k v) = v := by
  apply hinj
  ext x
  simp only [map_sum, Finset.sum_apply, hcut, smul_smul, ← pow_two]
  exact translated_test_function_reconstruction height (evaluation v) K hK hSupport x

/-- Every distribution on the same physical test carrier receives the
reconstructed test itself. No high-order Riesz representation is used. -/
theorem translated_distribution_reconstruction (height : X → ℝ)
    (evaluation : V →ₗ[ℝ] (X → F)) (hinj : Function.Injective evaluation)
    (cut : ℤ → V →ₗ[ℝ] V)
    (hcut : ∀ k v x, evaluation (cut k v) x =
      translated (k : ℝ) (height x) • evaluation v x)
    (T : V →ₗ[ℝ] G) (v : V) (K : Set ℝ) (hK : IsCompact K)
    (hSupport : ∀ x, evaluation v x ≠ 0 → height x ∈ K) :
    ∑ k ∈ compactGridIndices K hK, T (cut k (cut k v)) = T v := by
  rw [← map_sum, translated_test_reconstruction height evaluation hinj cut hcut v K hK hSupport]

end Reconstruction

/-- The finite boundary-chart factor and the original grid preserve a
uniform enlarged-support overlap. -/
theorem finite_times_enlarged_overlap {ι : Type*} [Fintype ι] (t : ℝ) :
    (Finset.univ.product (enlargedGridIndices t) : Finset (ι × ℤ)).card ≤
      Fintype.card ι * 7 := by
  change ((Finset.univ : Finset ι) ×ˢ enlargedGridIndices t).card ≤ _
  rw [Finset.card_product, Finset.card_univ]
  exact Nat.mul_le_mul_left _ (enlargedGridIndices_card t)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28

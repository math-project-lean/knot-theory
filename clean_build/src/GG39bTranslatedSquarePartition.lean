import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Tactic

/-! Fixed-width smooth scalar translates for the original P037 product tails.
This module contains construction lemmas only. Actual native chart/core use is
assembled in the canonical GG39b module, without importing that module here. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Topology
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bFixedGrid

/-- The fixed transition angle, with all widths fixed before any translate. -/
def angle (t : ℝ) : ℝ := (Real.pi / 2) * Real.smoothTransition t

/-- One concrete compactly supported square-partition generator. -/
def bump (t : ℝ) : ℝ := Real.sin (angle t) * Real.cos (angle (t - 1))

theorem angle_smooth : ContDiff ℝ ∞ angle :=
  contDiff_const.mul Real.smoothTransition.contDiff

theorem bump_smooth : ContDiff ℝ ∞ bump := by
  exact (Real.contDiff_sin.comp angle_smooth).mul
    (Real.contDiff_cos.comp (angle_smooth.comp (contDiff_id.sub contDiff_const)))

theorem bump_zero_left {t : ℝ} (ht : t ≤ 0) : bump t = 0 := by
  simp [bump, angle, Real.smoothTransition.zero_of_nonpos ht]

theorem bump_zero_right {t : ℝ} (ht : 2 ≤ t) : bump t = 0 := by
  have h : 1 ≤ t - 1 := by linarith
  simp [bump, angle, Real.smoothTransition.one_of_one_le h]

theorem bump_support : support bump ⊆ Ioo (0 : ℝ) 2 := by
  intro t ht
  constructor
  · by_contra h
    exact ht (bump_zero_left (le_of_not_gt h))
  · by_contra h
    exact ht (bump_zero_right (le_of_not_gt h))

theorem bump_tsupport : tsupport bump ⊆ Icc (0 : ℝ) 2 :=
  closure_minimal (bump_support.trans Ioo_subset_Icc_self) isClosed_Icc

theorem bump_compact : HasCompactSupport bump :=
  isCompact_Icc.of_isClosed_subset isClosed_closure bump_tsupport

/-- At an adjacent-grid overlap the two actual generators have squared sum one. -/
theorem adjacent_square_sum (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    bump t ^ 2 + bump (t + 1) ^ 2 = 1 := by
  have hm : t - 1 ≤ 0 := by linarith
  have hp : 1 ≤ t + 1 := by linarith
  simp only [bump, angle, Real.smoothTransition.zero_of_nonpos hm,
    Real.smoothTransition.one_of_one_le hp, mul_zero, Real.cos_zero, mul_one,
    mul_one, Real.sin_pi_div_two, one_mul, add_sub_cancel_right]
  exact Real.sin_sq_add_cos_sq _

/-- A real translate keeps the shape and width fixed. -/
def translated (a : ℝ) (t : ℝ) : ℝ := bump (t - a)

theorem translated_smooth (a : ℝ) : ContDiff ℝ ∞ (translated a) :=
  bump_smooth.comp (contDiff_id.sub contDiff_const)

theorem translated_tsupport (a : ℝ) :
    tsupport (translated a) ⊆ Icc a (a + 2) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have h : t - a ∈ Ioo (0 : ℝ) 2 := bump_support ht
  constructor <;> linarith [h.1, h.2]

theorem translated_compact (a : ℝ) : HasCompactSupport (translated a) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (translated_tsupport a)

theorem translated_derivative (m : ℕ) (a t : ℝ) :
    iteratedDeriv m (translated a) t = iteratedDeriv m bump (t - a) := by
  exact congrFun (iteratedDeriv_comp_sub_const m bump a) t

/-- Explicit bounded set used for the finite-order derivative constant. -/
def derivativeRange (m : ℕ) : Set ℝ :=
  {r | ∃ i ≤ m, ∃ t : ℝ, r = ‖iteratedDeriv i bump t‖}

theorem derivativeRange_bdd (m : ℕ) : BddAbove (derivativeRange m) := by
  obtain ⟨C, _, hC⟩ := bump_compact.exists_bound_iteratedFDeriv bump_smooth m
  refine ⟨C, ?_⟩
  rintro r ⟨i, hi, t, rfl⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hC i hi t

/-- A concrete finite constant for every derivative order at most m.
It depends only on the fixed generator and m, never on the translate. -/
def derivativeBound (m : ℕ) : ℝ := max 0 (sSup (derivativeRange m)) + 1

theorem derivativeBound_positive (m : ℕ) : 0 < derivativeBound m := by
  unfold derivativeBound
  linarith [le_max_left (0 : ℝ) (sSup (derivativeRange m))]

theorem translated_derivative_bound (m i : ℕ) (hi : i ≤ m) (a t : ℝ) :
    ‖iteratedDeriv i (translated a) t‖ ≤ derivativeBound m := by
  rw [translated_derivative]
  have h := le_csSup (derivativeRange_bdd m)
    (show ‖iteratedDeriv i bump (t-a)‖ ∈ derivativeRange m from ⟨i, hi, t-a, rfl⟩)
  unfold derivativeBound
  linarith [le_max_right (0 : ℝ) (sSup (derivativeRange m))]

/-- The active integer grid consists of at most the two adjacent translates. -/
def activeGrid (t : ℝ) : Finset ℤ := {⌊t⌋ - 1, ⌊t⌋}

theorem activeGrid_card (t : ℝ) : (activeGrid t).card = 2 := by
  simp [activeGrid]

theorem grid_vanishes_off_active (t : ℝ) (k : ℤ) (hk : k ∉ activeGrid t) :
    translated (k : ℝ) t = 0 := by
  have hneq1 : k ≠ ⌊t⌋ - 1 := by simpa [activeGrid] using (fun h => hk (by simp [activeGrid,h]))
  have hneq2 : k ≠ ⌊t⌋ := by simpa [activeGrid] using (fun h => hk (by simp [activeGrid,h]))
  have hf0 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hf1 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  rcases le_or_gt k (⌊t⌋ - 2) with hlo | hhi
  · have hreal : (k : ℝ) ≤ (⌊t⌋ : ℝ) - 2 := by exact_mod_cast hlo
    exact bump_zero_right (by linarith)
  · have hh : ⌊t⌋ + 1 ≤ k := by omega
    have hreal : (⌊t⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hh
    exact bump_zero_left (by linarith)

theorem grid_square_sum (t : ℝ) :
    ∑ k ∈ activeGrid t, translated (k : ℝ) t ^ 2 = 1 := by
  have hf0 : 0 ≤ t - (⌊t⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have hf1 : t - (⌊t⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one t]
  have h := adjacent_square_sum (t - (⌊t⌋ : ℝ)) hf0 hf1
  have hne : ⌊t⌋ - 1 ≠ ⌊t⌋ := by omega
  have heq : t - ((⌊t⌋ - 1 : ℤ) : ℝ) = t - (⌊t⌋ : ℝ) + 1 := by
    push_cast
    ring
  rw [activeGrid, Finset.sum_pair hne]
  change bump (t - ((⌊t⌋ - 1 : ℤ) : ℝ)) ^ 2 + bump (t - (⌊t⌋ : ℝ)) ^ 2 = 1
  rw [heq, add_comm]
  exact h

/-- A fixed larger cutoff, equal to one on the closed support of bump. -/
def guard (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 2) * Real.smoothTransition (4 - t)

theorem guard_smooth : ContDiff ℝ ∞ guard := by
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem guard_one (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : guard t = 1 := by
  have h1 : 1 ≤ t + 2 := by linarith [ht.1]
  have h2 : 1 ≤ 4 - t := by linarith [ht.2]
  simp [guard, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

theorem guard_one_extended (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 3) : guard t = 1 := by
  have h1 : 1 ≤ t + 2 := by linarith [ht.1]
  have h2 : 1 ≤ 4 - t := by linarith [ht.2]
  simp [guard, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

theorem guard_tsupport : tsupport guard ⊆ Icc (-2 : ℝ) 4 := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hne : guard t ≠ 0 := ht
  constructor
  · by_contra h
    have hz : t + 2 ≤ 0 := by linarith
    exact hne (by simp [guard, Real.smoothTransition.zero_of_nonpos hz])
  · by_contra h
    have hz : 4 - t ≤ 0 := by linarith
    exact hne (by simp [guard, Real.smoothTransition.zero_of_nonpos hz])

theorem guard_compact : HasCompactSupport guard :=
  isCompact_Icc.of_isClosed_subset isClosed_closure guard_tsupport

def translatedGuard (a t : ℝ) : ℝ := guard (t-a)

theorem translatedGuard_one_on_support (a t : ℝ) (ht : t ∈ tsupport (translated a)) :
    translatedGuard a t = 1 := by
  have h := translated_tsupport a ht
  exact guard_one _ ⟨by linarith [h.1], by linarith [h.2]⟩

theorem translatedGuard_one_nhdsSupport (a : ℝ) :
    ∀ᶠ t in 𝓝ˢ (tsupport (translated a)), translatedGuard a t = 1 := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro t ht
  have hb := translated_tsupport a ht
  have ht' : t ∈ Ioo (a-1) (a+3) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht'] with u hu
  exact guard_one_extended _ ⟨by linarith [hu.1], by linarith [hu.2]⟩

theorem translatedGuard_tsupport (a : ℝ) :
    tsupport (translatedGuard a) ⊆ Icc (a-2) (a+4) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have ht' : t-a ∈ tsupport guard := subset_closure ht
  have h := guard_tsupport ht'
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem grid_locallyFinite : LocallyFinite (fun k : ℤ => tsupport (translated (k : ℝ))) := by
  apply (locallyFinite_Icc_of_tendsto
    (tendsto_intCast_atTop_atTop : Filter.Tendsto (fun k : ℤ => (k : ℝ)) Filter.atTop Filter.atTop)
    (Filter.tendsto_atBot_add_const_right Filter.atBot 2
      (tendsto_intCast_atBot_iff.mpr Filter.tendsto_id))).subset
  intro k
  exact translated_tsupport (k : ℝ)

theorem grid_overlap_bound (t : ℝ) :
    {k : ℤ | translated (k : ℝ) t ≠ 0}.ncard ≤ 2 := by
  have hs : {k : ℤ | translated (k : ℝ) t ≠ 0} ⊆ ↑(activeGrid t) := by
    intro k hk
    by_contra h
    exact hk (grid_vanishes_off_active t k h)
  exact (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans (by simp [activeGrid_card])

/-- Closed topological supports have a uniform bound too, including grid endpoints. -/
theorem grid_tsupport_overlap_bound (t : ℝ) :
    {k : ℤ | t ∈ tsupport (translated (k : ℝ))}.ncard ≤ 3 := by
  have hs : {k : ℤ | t ∈ tsupport (translated (k : ℝ))} ⊆
      ↑(Finset.Icc (⌊t⌋-2) ⌊t⌋) := by
    intro k hk
    have hb := translated_tsupport (k : ℝ) hk
    have hlo : k ≤ ⌊t⌋ := Int.le_floor.mpr hb.1
    have hhi : ⌊t⌋ ≤ k+2 := by
      calc
        ⌊t⌋ ≤ ⌊(k : ℝ)+2⌋ := Int.floor_mono hb.2
        _ = k+2 := by simp
    simpa using (show ⌊t⌋-2 ≤ k ∧ k ≤ ⌊t⌋ by omega)
  exact (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans
    (by rw [Set.ncard_coe_finset, Int.card_Icc]; omega)

theorem guard_grid_tsupport_overlap_bound (t : ℝ) :
    {k : ℤ | t ∈ tsupport (translatedGuard (k : ℝ))}.ncard ≤ 7 := by
  have hs : {k : ℤ | t ∈ tsupport (translatedGuard (k : ℝ))} ⊆
      ↑(Finset.Icc (⌊t⌋-4) (⌊t⌋+2)) := by
    intro k hk
    have hb := translatedGuard_tsupport (k : ℝ) hk
    have hlo : k-2 ≤ ⌊t⌋ := Int.le_floor.mpr (by exact_mod_cast hb.1)
    have hhi : ⌊t⌋ ≤ k+4 := by
      calc
        ⌊t⌋ ≤ ⌊(k : ℝ)+4⌋ := Int.floor_mono hb.2
        _ = k+4 := by simp
    simpa using (show ⌊t⌋-4 ≤ k ∧ k ≤ ⌊t⌋+2 by omega)
  exact (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans
    (by rw [Set.ncard_coe_finset, Int.card_Icc]; omega)

#print axioms adjacent_square_sum
#print axioms translated_derivative_bound
#print axioms grid_square_sum
#print axioms grid_locallyFinite

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bFixedGrid

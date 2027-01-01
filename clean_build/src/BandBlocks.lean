import KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1400000

noncomputable section

namespace Knot036.Bands

open Set MeasureTheory
open scoped ENNReal BigOperators

set_option autoImplicit false

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

def tile (τ : α → ℝ) (a L : ℝ) (i : ℕ) : Set α :=
  τ ⁻¹' Icc (a + (i : ℝ) * L) (a + ((i : ℝ) + 1) * L)

theorem measurable_tile (τ : α → ℝ) (hτ : Measurable τ) (a L : ℝ) (i : ℕ) :
    MeasurableSet (tile τ a L i) :=
  hτ measurableSet_Icc

theorem sub_tile (τ : α → ℝ) (a L : ℝ) (hL : 0 < L) (m i j : ℕ) (hj : j < m) :
    tile τ a L (i * m + j) ⊆ tile τ a (m * L) i := by
  have hjNext : (j : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast (show j + 1 ≤ m from Nat.succ_le_of_lt hj)
  have hLower : a + (i : ℝ) * ((m : ℝ) * L) ≤ a + ((i * m + j : ℕ) : ℝ) * L := by
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ)) hL.le]
  have hUpper : a + (((i * m + j : ℕ) : ℝ) + 1) * L ≤ a + ((i : ℝ) + 1) * ((m : ℝ) * L) := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hjNext hL.le]
  intro x hx
  change a + ((i * m + j : ℕ) : ℝ) * L ≤ τ x ∧
    τ x ≤ a + (((i * m + j : ℕ) : ℝ) + 1) * L at hx
  exact ⟨hLower.trans hx.1, hx.2.trans hUpper⟩

private theorem lpNorm_indicator_restrict (f : α → E) (μ : Measure α)
    (A : Set α) (hA : MeasurableSet A) :
    lpNorm (A.indicator f) 2 μ = lpNorm f 2 (μ.restrict A) := by
  change (eLpNorm (A.indicator f) 2 μ).toReal = (eLpNorm f 2 (μ.restrict A)).toReal
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hA]

private theorem lpNorm_restrict_union_le (f : α → E) (μ : Measure α) (hf : MemLp f 2 μ)
    (A B : Set α) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    lpNorm f 2 (μ.restrict (A ∪ B)) ≤
      lpNorm f 2 (μ.restrict A) + lpNorm f 2 (μ.restrict B) := by
  let g := A.indicator (fun x => ‖f x‖)
  let h := B.indicator (fun x => ‖f x‖)
  have hg : MemLp g 2 μ := hf.norm.indicator hA
  have hh : MemLp h 2 μ := hf.norm.indicator hB
  have hbound (x : α) : ‖(A ∪ B).indicator f x‖ ≤ (g + h) x := by
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
      simp [g, h, Set.indicator_of_mem, Set.indicator_of_notMem, hxA, hxB, norm_nonneg]
  calc
    _ = lpNorm ((A ∪ B).indicator f) 2 μ :=
      (lpNorm_indicator_restrict f μ (A ∪ B) (hA.union hB)).symm
    _ ≤ lpNorm (g + h) 2 μ := lpNorm_mono_real (hg.add hh) hbound
    _ ≤ lpNorm g 2 μ + lpNorm h 2 μ := lpNorm_add_le hg (by norm_num)
    _ = _ := by
      dsimp only [g, h]
      rw [lpNorm_indicator_restrict _ _ A hA, lpNorm_indicator_restrict _ _ B hB,
        lpNorm_norm (hf.restrict A).aestronglyMeasurable,
        lpNorm_norm (hf.restrict B).aestronglyMeasurable]

private def tileSpan (τ : α → ℝ) (a L : ℝ) (i m : ℕ) : Set α :=
  τ ⁻¹' Icc (a + (i : ℝ) * L) (a + ((i : ℝ) + (m : ℝ)) * L)

private theorem tileSpan_succ (τ : α → ℝ) (a L : ℝ) (hL : 0 < L) (i m : ℕ) :
    tileSpan τ a L i (m + 1) = tileSpan τ a L i m ∪ tile τ a L (i + m) := by
  have hLower : a + (i : ℝ) * L ≤ a + ((i : ℝ) + (m : ℝ)) * L := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ)) hL.le]
  have hUpper : a + ((i : ℝ) + (m : ℝ)) * L ≤
      a + ((i : ℝ) + (m : ℝ) + 1) * L := by
    nlinarith only [hL]
  ext x
  simp only [tileSpan, tile, mem_preimage, mem_Icc, mem_union, Nat.cast_add,
    Nat.cast_one, ← add_assoc]
  constructor
  · rintro ⟨hstart, hend⟩
    by_cases hmid : τ x ≤ a + ((i : ℝ) + (m : ℝ)) * L
    · exact Or.inl ⟨hstart, hmid⟩
    · exact Or.inr ⟨le_of_lt (lt_of_not_ge hmid), hend⟩
  · rintro (⟨hstart, hmid⟩ | ⟨hmid, hend⟩)
    · exact ⟨hstart, hmid.trans hUpper⟩
    · exact ⟨hLower.trans hmid, hend⟩

private theorem tileSpan_succ_le (τ : α → ℝ) (hτ : Measurable τ)
    (a L : ℝ) (hL : 0 < L) (i m : ℕ) (μ : Measure α) (f : α → E) (hf : MemLp f 2 μ) :
    lpNorm f 2 (μ.restrict (tileSpan τ a L i (m + 1))) ≤
      ∑ j ∈ Finset.range (m + 1), lpNorm f 2 (μ.restrict (tile τ a L (i + j))) := by
  induction m with
  | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.add_zero, tileSpan, tile,
        Nat.cast_one, le_refl]
  | succ m ih =>
      rw [Finset.sum_range_succ, tileSpan_succ τ a L hL i (m + 1)]
      have hSpan : MeasurableSet (tileSpan τ a L i (m + 1)) := hτ measurableSet_Icc
      exact (lpNorm_restrict_union_le f μ hf _ _ hSpan
        (measurable_tile τ hτ a L (i + (m + 1)))).trans (add_le_add ih le_rfl)

theorem block_le (τ : α → ℝ) (hτ : Measurable τ) (a L : ℝ) (hL : 0 < L)
    (m i : ℕ) (hm : 0 < m) (μ : Measure α) (f : α → E) (hf : MemLp f 2 μ) :
    lpNorm f 2 (μ.restrict (tile τ a (m * L) i)) ≤
      ∑ j ∈ Finset.range m, lpNorm f 2 (μ.restrict (tile τ a L (i * m + j))) := by
  have hLower : a + (i : ℝ) * ((m : ℝ) * L) = a + ((i * m : ℕ) : ℝ) * L := by
    push_cast
    ring
  have hUpper : a + ((i : ℝ) + 1) * ((m : ℝ) * L) =
      a + (((i * m : ℕ) : ℝ) + (m : ℝ)) * L := by
    push_cast
    ring
  have hSpan : tile τ a (m * L) i = tileSpan τ a L (i * m) m := by
    rw [tile, tileSpan, hLower, hUpper]
  rw [hSpan]
  cases m with
  | zero => omega
  | succ m => exact tileSpan_succ_le τ hτ a L hL (i * (m + 1)) m μ f hf

theorem triple_le (τ : α → ℝ) (hτ : Measurable τ) (a L : ℝ) (hL : 0 < L) (i : ℕ)
    (μ : Measure α) (f : α → E) (hf : MemLp f 2 μ) :
    lpNorm f 2 (μ.restrict (τ ⁻¹' Icc (a + (i : ℝ) * L) (a + (i : ℝ) * L + 3 * L))) ≤
      lpNorm f 2 (μ.restrict (tile τ a L i)) +
        lpNorm f 2 (μ.restrict (tile τ a L (i + 1))) +
        lpNorm f 2 (μ.restrict (tile τ a L (i + 2))) := by
  have hUpper : a + (i : ℝ) * L + 3 * L = a + ((i : ℝ) + (3 : ℕ)) * L := by
    norm_num
    ring
  rw [hUpper]
  have hBound := tileSpan_succ_le τ hτ a L hL i 2 μ f hf
  simpa [tileSpan, Finset.sum_range_succ] using hBound

end Knot036.Bands

import SignalRule036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set MeasureTheory

theorem tail_volume {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (r : X → ℝ) (hr : Continuous r) (hk : ∀ t, IsCompact {x | r x ≤ t})
    (h : ∀ s : ℝ, 0 ≤ s → μ (slab r (1 + s)) = μ (slab r 1)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 1 ≤ t → μ.real {x | r x ≤ t} ≤ L * t := by
  let sublevel (t : ℝ) : Set X := {x | r x ≤ t}
  let B := μ.real (sublevel 1)
  let D := μ.real (slab r 1)
  have hSubFinite (t : ℝ) : μ (sublevel t) ≠ ⊤ := (hk t).measure_lt_top.ne
  have hSlabFinite (t : ℝ) : μ (slab r t) ≠ ⊤ := by
    have hSub : slab r t ⊆ sublevel (t + 1) := fun _ hx => hx.2
    exact ((measure_mono hSub).trans_lt ((hk (t + 1)).measure_lt_top (μ := μ))).ne
  have hSlab (t : ℝ) (ht : 1 ≤ t) : μ (slab r t) = μ (slab r 1) := by
    simpa only [show 1 + (t - 1) = t by ring] using h (t - 1) (sub_nonneg.mpr ht)
  have hStep (t : ℝ) (ht : 1 ≤ t) :
      μ.real (sublevel (t + 1)) ≤ μ.real (sublevel t) + D := by
    have hCover : sublevel (t + 1) ⊆ sublevel t ∪ slab r t := by
      intro x hx
      by_cases hx' : r x ≤ t
      · exact Or.inl hx'
      · exact Or.inr ⟨(lt_of_not_ge hx').le, hx⟩
    have hBound : μ (sublevel (t + 1)) ≤ μ (sublevel t) + μ (slab r t) :=
      (measure_mono hCover).trans (measure_union_le _ _)
    have hFinite : μ (sublevel t) + μ (slab r t) ≠ ⊤ := by
      simp [hSubFinite t, hSlabFinite t]
    have hReal := ENNReal.toReal_mono hFinite hBound
    rw [ENNReal.toReal_add (hSubFinite t) (hSlabFinite t), hSlab t ht] at hReal
    exact hReal
  have hNat (n : ℕ) : μ.real (sublevel (1 + (n : ℝ))) ≤ B + (n : ℝ) * D := by
    induction n with
    | zero => simp [B]
    | succ n ih =>
      rw [Nat.cast_succ]
      calc
        _ ≤ μ.real (sublevel (1 + (n : ℝ))) + D := by
          rw [← add_assoc]
          exact hStep (1 + (n : ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg n))
        _ ≤ B + (n : ℝ) * D + D := add_le_add ih le_rfl
        _ = _ := by ring
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  refine ⟨B + D, add_nonneg hB hD, ?_⟩
  intro t ht
  let n := ⌈t - 1⌉₊
  have hlo : t - 1 ≤ (n : ℝ) := Nat.le_ceil _
  have hhi : (n : ℝ) < t - 1 + 1 := Nat.ceil_lt_add_one (sub_nonneg.mpr ht)
  have hSub : sublevel t ⊆ sublevel (1 + (n : ℝ)) := by
    intro x hx
    exact (show r x ≤ t from hx).trans (by linarith only [hlo])
  have hn : (n : ℝ) ≤ t := by linarith only [hhi]
  have hBt : B ≤ B * t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hB
  change μ.real (sublevel t) ≤ (B + D) * t
  calc
    _ ≤ μ.real (sublevel (1 + (n : ℝ))) :=
      ENNReal.toReal_mono (hSubFinite _) (measure_mono hSub)
    _ ≤ B + (n : ℝ) * D := hNat n
    _ ≤ B * t + t * D := add_le_add hBt (mul_le_mul_of_nonneg_right hn hD)
    _ = _ := by ring

#print axioms tail_volume

end Knot036.Tail
end

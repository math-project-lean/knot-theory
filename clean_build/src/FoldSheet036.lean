import TargetRealize
import RawDensity036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

open MeasureTheory
open scoped BigOperators

namespace Knot036.Chart

theorem fold_sheet_rows (m : ℕ) [NeZero m] (om : ℝ) (s : ZMod m → Axis2 → ℝ)
    (o : ZMod m → ℝ) (t x y c : Axis2 → ℝ)
    (hs : ∀ k, k ≠ 0 → Integrable (s k) volume ∧ o k = ∫ u, s k u)
    (h : Integrable t volume ∧ Integrable x volume ∧ Integrable y volume ∧ Integrable c volume)
    (he : ∀ u, (m : ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0 : ZMod m), s k u) =
      sheetCombination om (t u) (x u) (y u) (c u)) :
    (m : ℝ)⁻¹ * (∑ k ∈ Finset.univ.erase (0 : ZMod m), o k) =
      sheetCombination om (∫ u, t u) (∫ u, x u) (∫ u, y u) (∫ u, c u) := by
  let K := Finset.univ.erase (0 : ZMod m)
  have hRow (k : ZMod m) (hk : k ∈ K) :
      Integrable (s k) volume ∧ o k = ∫ u, s k u :=
    hs k (Finset.mem_erase.mp hk).1
  obtain ⟨ht, hx, hy, hc⟩ := h
  calc
    (m : ℝ)⁻¹ * (∑ k ∈ K, o k) = (m : ℝ)⁻¹ * (∑ k ∈ K, ∫ u, s k u) :=
      congrArg (fun v : ℝ => (m : ℝ)⁻¹ * v)
        (Finset.sum_congr rfl (fun k hk => (hRow k hk).2))
    _ = ∫ u, (m : ℝ)⁻¹ * (∑ k ∈ K, s k u) := by
      rw [integral_const_mul, integral_finsetSum K (fun k hk => (hRow k hk).1)]
    _ = ∫ u, sheetCombination om (t u) (x u) (y u) (c u) :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = _ := combination_integral om t x y c ht hx hy hc

#print axioms fold_sheet_rows

end Knot036.Chart

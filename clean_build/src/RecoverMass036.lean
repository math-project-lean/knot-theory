import CutLimit036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Knot036.Tail

open MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A positive continuous weight bounded below outside a compact cut
can be removed from an integrable weighted mass. -/
theorem recover_mass (μ : Measure X) (r w m : X → ℝ)
    (hc : IsCompact {x | r x ≤ 0}) (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (he : ∀ x, 0 < r x → 1 ≤ w x) (hi : Integrable (fun x => w x ^ 2 * m x) μ) :
    Integrable m μ := by
  let g (x : X) : ℝ := (w x ^ 2)⁻¹
  have hg : Continuous g := (hw.pow 2).inv₀ fun x => pow_ne_zero 2 (hp x).ne'
  obtain ⟨B, hB⟩ := (hc.image hg).bddAbove
  have hbound (x : X) : ‖g x‖ ≤ max B 1 := by
    have hg0 : 0 ≤ g x := inv_nonneg.mpr (sq_nonneg _)
    rw [Real.norm_of_nonneg hg0]
    by_cases hx : r x ≤ 0
    · exact (hB ⟨x, hx, rfl⟩).trans (le_max_left B 1)
    · have h₁ : 1 ≤ w x := he x (lt_of_not_ge hx)
      have hsq : 1 ≤ w x ^ 2 := by
        simpa only [pow_two, one_mul] using mul_le_mul h₁ h₁ zero_le_one (hp x).le
      exact (inv_le_one_of_one_le₀ hsq).trans (le_max_right B 1)
  have hI : Integrable (fun x => g x * (w x ^ 2 * m x)) μ :=
    hi.bdd_mul hg.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  refine hI.congr (Filter.Eventually.of_forall fun x => ?_)
  change (w x ^ 2)⁻¹ * (w x ^ 2 * m x) = m x
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (hp x).ne'), one_mul]

/-- A continuous nonnegative part of an integrable mass is integrable. -/
theorem recover_piece (μ : Measure X) (m a : X → ℝ) (hi : Integrable m μ)
    (ha : Continuous a) (h0 : ∀ x, 0 ≤ a x) (h : ∀ x, a x ≤ m x) : Integrable a μ :=
  hi.mono_nonneg ha.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall h0) (Filter.Eventually.of_forall h)

#print axioms recover_mass
#print axioms recover_piece

end Knot036.Tail

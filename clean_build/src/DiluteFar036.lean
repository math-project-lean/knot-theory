import DiluteCut036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Knot036.Tail

open MeasureTheory Set

variable {X : Type*} [TopologicalSpace X]

/-- An inverse-cutoff bound holding beyond a fixed radius suffices for
the constant term and the density to vanish. -/
theorem dilute_far [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (r m : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (hm : Continuous m) (hp : ∀ x, 0 ≤ m x) (L : ℝ) (hL : 0 ≤ L)
    (C : ℝ) (hC : 0 ≤ C) (T : ℝ)
    (h : ∀ t : ℝ, 1 ≤ t → T ≤ t →
      L + (∫ x in {x | r x ≤ t}, m x ∂μ) ≤ C / t) :
    L = 0 ∧ ∀ x, m x = 0 := by
  refine dilute_cut μ r m hr hk hm hp L hL C ?_
  intro t ht
  let s := max T t
  have hts : t ≤ s := le_max_right T t
  have hTs : T ≤ s := le_max_left T t
  have hsub : {x | r x ≤ t} ⊆ {x | r x ≤ s} := fun _ hx => le_trans hx hts
  have hi : IntegrableOn m {x | r x ≤ s} μ :=
    hm.continuousOn.integrableOn_compact' (hk s) (measurableSet_le hr.measurable measurable_const)
  have hmono : (∫ x in {x | r x ≤ t}, m x ∂μ) ≤ ∫ x in {x | r x ≤ s}, m x ∂μ :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall hp) (Filter.Eventually.of_forall hsub)
  calc
    L + (∫ x in {x | r x ≤ t}, m x ∂μ) ≤
        L + (∫ x in {x | r x ≤ s}, m x ∂μ) := add_le_add le_rfl hmono
    _ ≤ C / s := h s (ht.trans hts) hTs
    _ ≤ C / t := div_le_div_of_nonneg_left hC (zero_lt_one.trans_le ht) hts

/-- A continuous real-valued radius is bounded above on a compact set. -/
theorem compact_radius (r : X → ℝ) (hr : Continuous r) (K : Set X) (hK : IsCompact K) :
    ∃ T : ℝ, ∀ x ∈ K, r x ≤ T := by
  obtain ⟨T, hT⟩ := (hK.image hr).bddAbove
  exact ⟨T, fun x hx => hT ⟨x, hx, rfl⟩⟩

#print axioms dilute_far
#print axioms compact_radius

end Knot036.Tail

import CutLimit036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Knot036.Tail

open MeasureTheory Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- If each large sublevel mass is bounded by a constant times the
remaining mass, an integrable continuous nonnegative density vanishes. -/
theorem vanishing_cut (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (r m : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (hm : Continuous m) (hp : ∀ x, 0 ≤ m x) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ t : ℝ, 1 ≤ t → (∫ x in {x | r x ≤ t}, m x ∂μ) ≤
      C * (∫ x in {x | t ≤ r x}, m x ∂μ))
    (hi : Integrable m μ) : ∀ x, m x = 0 := by
  let A (t : ℝ) : Set X := {x | t ≤ r x}
  have hA (t : ℝ) : MeasurableSet (A t) := measurableSet_le measurable_const hr.measurable
  have hanti : Antitone A := by
    intro s t hst x hx
    exact le_trans hst hx
  have hEmpty : (⋂ t, A t) = ∅ := by
    ext x
    change (x ∈ ⋂ t, A t) ↔ False
    refine ⟨?_, False.elim⟩
    intro hx
    have hle : r x + 1 ≤ r x := (mem_iInter.mp hx) (r x + 1)
    linarith
  have hlim : Tendsto (fun t : ℝ => ∫ x in A t, m x ∂μ) atTop (𝓝 0) := by
    simpa only [hEmpty, setIntegral_empty] using
      (tendsto_setIntegral_of_antitone (μ := μ) (f := m) hA hanti ⟨0, hi.integrableOn⟩)
  refine cut_limit μ r m hr hk hm hp ?_
  intro ε hε
  have hCpos : 0 < C + 1 := by linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_lt_const (div_pos hε hCpos))
  refine ⟨max 1 T, ?_⟩
  intro t ht
  have h₁ : 1 ≤ t := (le_max_left 1 T).trans ht
  have htT : T ≤ t := (le_max_right 1 T).trans ht
  have htail : 0 ≤ ∫ x in A t, m x ∂μ := integral_nonneg hp
  have hbound : (∫ x in A t, m x ∂μ) * (C + 1) ≤ ε :=
    (le_div_iff₀ hCpos).mp (hT t htT).le
  calc
    (∫ x in {x | r x ≤ t}, m x ∂μ) ≤ C * (∫ x in A t, m x ∂μ) := hc t h₁
    _ ≤ (C + 1) * (∫ x in A t, m x ∂μ) :=
      mul_le_mul_of_nonneg_right (by linarith) htail
    _ = (∫ x in A t, m x ∂μ) * (C + 1) := mul_comm _ _
    _ ≤ ε := hbound

/-- A uniform bound on the unit slabs gives integrability when those slabs
also control the sublevels. Each slab lies in the corresponding tail. -/
theorem slab_cut (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (r m : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (hm : Continuous m) (hp : ∀ x, 0 ≤ m x) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t →
      (∫ x in {x | t ≤ r x ∧ r x ≤ t + 1}, m x ∂μ) ≤ B)
    (hc : ∀ t : ℝ, 1 ≤ t → (∫ x in {x | r x ≤ t}, m x ∂μ) ≤
      C * (∫ x in {x | t ≤ r x ∧ r x ≤ t + 1}, m x ∂μ)) :
    ∀ x, m x = 0 := by
  obtain ⟨B, hB⟩ := hb
  have hi : Integrable m μ := cut_finite μ r m hr hk hm hp (C * B) fun t ht =>
    (hc t ht).trans (mul_le_mul_of_nonneg_left (hB t ht) hC)
  refine vanishing_cut μ r m hr hk hm hp C hC ?_ hi
  intro t ht
  have hsub : {x | t ≤ r x ∧ r x ≤ t + 1} ⊆ {x | t ≤ r x} := fun _ hx => hx.1
  have hle : (∫ x in {x | t ≤ r x ∧ r x ≤ t + 1}, m x ∂μ) ≤
      ∫ x in {x | t ≤ r x}, m x ∂μ :=
    setIntegral_mono_set hi.integrableOn (Filter.Eventually.of_forall hp)
      (Filter.Eventually.of_forall hsub)
  exact (hc t ht).trans (mul_le_mul_of_nonneg_left hle hC)

#print axioms vanishing_cut
#print axioms slab_cut

end Knot036.Tail

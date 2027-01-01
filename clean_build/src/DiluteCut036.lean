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

/-- An inverse-cutoff bound forces both the constant term and the
continuous nonnegative density to vanish. -/
theorem dilute_cut (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (r m : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (hm : Continuous m) (hp : ∀ x, 0 ≤ m x) (L : ℝ) (hL : 0 ≤ L) (C : ℝ)
    (h : ∀ t : ℝ, 1 ≤ t →
      L + (∫ x in {x | r x ≤ t}, m x ∂μ) ≤ C / t) :
    L = 0 ∧ ∀ x, m x = 0 := by
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      L + (∫ x in {x | r x ≤ t}, m x ∂μ) ≤ δ := by
    refine ⟨max 1 (C / δ), ?_⟩
    intro t ht
    have ht₁ : 1 ≤ t := (le_max_left 1 (C / δ)).trans ht
    have htpos : 0 < t := zero_lt_one.trans_le ht₁
    have hct : C / δ ≤ t := (le_max_right 1 (C / δ)).trans ht
    have hscaled : C ≤ t * δ := (div_le_iff₀ hδ).mp hct
    have hdiv : C / t ≤ δ :=
      (div_le_iff₀ htpos).mpr (by simpa only [mul_comm t δ] using hscaled)
    exact (h t ht₁).trans hdiv
  have hLzero : L = 0 := by
    by_contra hne
    have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hne)
    obtain ⟨T, hT⟩ := hsmall (L / 2) (half_pos hLpos)
    have hmass : 0 ≤ ∫ x in {x | r x ≤ T}, m x ∂μ := integral_nonneg hp
    have hbound := hT T le_rfl
    linarith
  refine ⟨hLzero, cut_limit μ r m hr hk hm hp ?_⟩
  intro δ hδ
  obtain ⟨T, hT⟩ := hsmall δ hδ
  refine ⟨T, ?_⟩
  intro t ht
  simpa only [hLzero, zero_add] using hT t ht

/-- Fix the factor of the constant term first, then use integrability to
make the resulting weighted tail arbitrarily small. -/
theorem dilute_pair (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (r m : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (hm : Continuous m) (hp : ∀ x, 0 ≤ m x) (hi : Integrable m μ) (C : ℝ)
    (h : ∀ t : ℝ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
      (∫ x in {x | r x ≤ t}, m x ∂μ) ≤
        ε * C + ε⁻¹ * (∫ x in {x | t ≤ r x}, m x ∂μ)) :
    ∀ x, m x = 0 := by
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
  intro δ hδ
  let B := max C 0 + 1
  have hBpos : 0 < B := by
    change 0 < max C 0 + 1
    linarith [le_max_right C 0]
  have hCB : C ≤ B := by
    change C ≤ max C 0 + 1
    linarith [le_max_left C 0]
  let ε := (δ / 2) / B
  have hε : 0 < ε := div_pos (half_pos hδ) hBpos
  have hconst : ε * C ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left hCB hε.le).trans_eq (div_mul_cancel₀ _ hBpos.ne')
  obtain ⟨T, hT⟩ :=
    eventually_atTop.1 (hlim.eventually_lt_const (mul_pos hε (half_pos hδ)))
  refine ⟨max 1 T, ?_⟩
  intro t ht
  have ht₁ : 1 ≤ t := (le_max_left 1 T).trans ht
  have htT : T ≤ t := (le_max_right 1 T).trans ht
  have htail : ε⁻¹ * (∫ x in A t, m x ∂μ) ≤ δ / 2 := by
    calc
      _ ≤ ε⁻¹ * (ε * (δ / 2)) :=
        mul_le_mul_of_nonneg_left (hT t htT).le (inv_nonneg.mpr hε.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  calc
    (∫ x in {x | r x ≤ t}, m x ∂μ) ≤ ε * C + ε⁻¹ * (∫ x in A t, m x ∂μ) :=
      h t ht₁ ε hε
    _ ≤ δ / 2 + δ / 2 := add_le_add hconst htail
    _ = δ := by ring

#print axioms dilute_cut
#print axioms dilute_pair

end Knot036.Tail

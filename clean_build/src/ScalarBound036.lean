import TwoCutBounds036
import DiluteFar036
import VanishingCut036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Knot036.Tail

open MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Integrating the pointwise inequality removes the term with zero
integral and leaves only the mass of the slab. -/
theorem scalar_bound (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (r : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (a m q : X → ℝ) (hac : Continuous a) (hmc : Continuous m)
    (_ha0 : ∀ x, 0 ≤ a x) (_hm0 : ∀ x, 0 ≤ m x) (hq : Integrable q μ)
    (hiq : (∫ p, q p ∂μ) = 0) (B t l : ℝ) (_hB : 0 ≤ B) (_ht : 1 ≤ t) (_hl : 0 < l)
    (he : ∀ p, {x | r x ≤ t}.indicator m p ≤
      q p + (B / l ^ 2) * {x | t ≤ r x ∧ r x ≤ t + l}.indicator a p) :
    (∫ p in {p | r p ≤ t}, m p ∂μ) ≤
      (B / l ^ 2) * (∫ p in {p | t ≤ r p ∧ r p ≤ t + l}, a p ∂μ) := by
  classical
  let U : Set X := {x | r x ≤ t}
  let V : Set X := {x | t ≤ r x ∧ r x ≤ t + l}
  have hU : MeasurableSet U := measurableSet_le hr.measurable measurable_const
  have hV : MeasurableSet V :=
    (measurableSet_le measurable_const hr.measurable).inter
      (measurableSet_le hr.measurable measurable_const)
  have hmI : Integrable (U.indicator m) μ :=
    (hmc.continuousOn.integrableOn_compact' (hk t) hU).integrable_indicator hU
  have haCut : IntegrableOn a {x | r x ≤ t + l} μ :=
    hac.continuousOn.integrableOn_compact' (hk (t + l))
      (measurableSet_le hr.measurable measurable_const)
  have hsub : V ⊆ {x | r x ≤ t + l} := fun _ hx => hx.2
  have haI : Integrable (V.indicator a) μ := (haCut.mono_set hsub).integrable_indicator hV
  have hI := integral_mono hmI (hq.add (haI.const_mul (B / l ^ 2))) he
  simp only [Pi.add_apply] at hI
  rw [integral_add hq (haI.const_mul (B / l ^ 2)), integral_const_mul,
    integral_indicator hU, integral_indicator hV, hiq, zero_add] at hI
  exact hI

/-- When the slab density is globally integrable, its total integral
gives an inverse-cutoff bound for the sublevel mass. -/
theorem scalar_l2 (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (r m : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (hmc : Continuous m) (hm0 : ∀ x, 0 ≤ m x)
    (a : X → ℝ) (_hac : Continuous a) (ha0 : ∀ x, 0 ≤ a x)
    (hi : Integrable a μ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 1 ≤ t → (∫ p in {p | r p ≤ t}, m p ∂μ) ≤
      (B / t ^ 2) * (∫ p in {p | t ≤ r p ∧ r p ≤ t + t}, a p ∂μ)) :
    ∀ p, m p = 0 := by
  let M := ∫ p, a p ∂μ
  have hM : 0 ≤ M := integral_nonneg ha0
  refine (dilute_cut μ r m hr hk hmc hm0 0 le_rfl (B * M) ?_).2
  intro t ht
  rw [zero_add]
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have htsq : t ≤ t ^ 2 := by
    simpa only [pow_two] using le_mul_of_one_le_right htpos.le ht
  have hslab : (∫ p in {p | t ≤ r p ∧ r p ≤ t + t}, a p ∂μ) ≤ M :=
    setIntegral_le_integral hi (Filter.Eventually.of_forall ha0)
  calc
    (∫ p in {p | r p ≤ t}, m p ∂μ) ≤
        (B / t ^ 2) * (∫ p in {p | t ≤ r p ∧ r p ≤ t + t}, a p ∂μ) := h t ht
    _ ≤ (B / t ^ 2) * M := mul_le_mul_of_nonneg_left hslab (div_nonneg hB (sq_nonneg t))
    _ = (B * M) / t ^ 2 := by simp only [div_eq_mul_inv]; ring
    _ ≤ (B * M) / t := div_le_div_of_nonneg_left (mul_nonneg hB hM) htpos htsq

#print axioms scalar_bound
#print axioms scalar_l2

end Knot036.Tail

import CutLimit036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Knot036.Tail

open MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Integrating the pointwise inequality and using the linear cutoff mass
bound leaves a term of order the reciprocal of the cutoff parameter. -/
theorem linear_cut_bound (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (r : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (a m q : X → ℝ) (hac : Continuous a) (hmc : Continuous m)
    (_ha0 : ∀ x, 0 ≤ a x) (_hm0 : ∀ x, 0 ≤ m x) (hq : Integrable q μ)
    (A B t : ℝ) (_hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 1 ≤ t)
    (ha : (∫ p in {p | r p ≤ 2 * t}, a p ∂μ) ≤ A * (2 * t))
    (he : ∀ p, q p + {x | r x ≤ t}.indicator m p ≤
      (B / t ^ 2) * {x | r x ≤ 2 * t}.indicator a p) :
    (∫ p, q p ∂μ) + (∫ p in {p | r p ≤ t}, m p ∂μ) ≤ (2 * B * A) / t := by
  classical
  let U : Set X := {x | r x ≤ t}
  let V : Set X := {x | r x ≤ 2 * t}
  have hU : MeasurableSet U := measurableSet_le hr.measurable measurable_const
  have hV : MeasurableSet V := measurableSet_le hr.measurable measurable_const
  have hmI : Integrable (U.indicator m) μ :=
    (hmc.continuousOn.integrableOn_compact' (hk t) hU).integrable_indicator hU
  have haI : Integrable (V.indicator a) μ :=
    (hac.continuousOn.integrableOn_compact' (hk (2 * t)) hV).integrable_indicator hV
  have hI := integral_mono (hq.add hmI) (haI.const_mul (B / t ^ 2)) he
  simp only [Pi.add_apply] at hI
  rw [integral_add hq hmI, integral_const_mul, integral_indicator hU, integral_indicator hV] at hI
  have htpos : 0 < t := zero_lt_one.trans_le ht
  calc
    (∫ p, q p ∂μ) + (∫ p in {p | r p ≤ t}, m p ∂μ) ≤
        (B / t ^ 2) * (∫ p in V, a p ∂μ) := hI
    _ ≤ (B / t ^ 2) * (A * (2 * t)) :=
      mul_le_mul_of_nonneg_left ha (div_nonneg hB (sq_nonneg t))
    _ = (2 * B * A) / t := by field_simp [htpos.ne'] <;> ring

/-- A quadratic cutoff mass bound controls the scaled sublevel term,
while the tail retains its original coefficient. -/
theorem quadratic_cut_bound (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (r : X → ℝ) (hr : Continuous r) (hk : ∀ t : ℝ, IsCompact {x | r x ≤ t})
    (a m q : X → ℝ) (hac : Continuous a) (hmc : Continuous m)
    (_ha0 : ∀ x, 0 ≤ a x) (_hm0 : ∀ x, 0 ≤ m x) (hq : Integrable q μ)
    (hi : Integrable m μ) (hiq : (∫ p, q p ∂μ) = 0)
    (A B t : ℝ) (_hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 1 ≤ t)
    (ha : (∫ p in {p | r p ≤ 2 * t}, a p ∂μ) ≤ A * (2 * t) ^ 2)
    (ε : ℝ) (hε : 0 < ε)
    (he : ∀ p, {x | r x ≤ t}.indicator m p ≤ q p +
      (ε * (B / t ^ 2)) * {x | r x ≤ 2 * t}.indicator a p +
      ε⁻¹ * {x | t ≤ r x}.indicator m p) :
    (∫ p in {p | r p ≤ t}, m p ∂μ) ≤ ε * (4 * B * A) +
      ε⁻¹ * (∫ p in {p | t ≤ r p}, m p ∂μ) := by
  classical
  let U : Set X := {x | r x ≤ t}
  let V : Set X := {x | r x ≤ 2 * t}
  let W : Set X := {x | t ≤ r x}
  let K := ε * (B / t ^ 2)
  have hU : MeasurableSet U := measurableSet_le hr.measurable measurable_const
  have hV : MeasurableSet V := measurableSet_le hr.measurable measurable_const
  have hW : MeasurableSet W := measurableSet_le measurable_const hr.measurable
  have hmI : Integrable (U.indicator m) μ :=
    (hmc.continuousOn.integrableOn_compact' (hk t) hU).integrable_indicator hU
  have haI : Integrable (V.indicator a) μ :=
    (hac.continuousOn.integrableOn_compact' (hk (2 * t)) hV).integrable_indicator hV
  have hWI : Integrable (W.indicator m) μ := hi.integrableOn.integrable_indicator hW
  have hKa := haI.const_mul K
  have hTail := hWI.const_mul ε⁻¹
  have hI := integral_mono hmI ((hq.add hKa).add hTail) he
  simp only [Pi.add_apply] at hI
  rw [integral_add (show Integrable (fun x => q x + K * V.indicator a x) μ from hq.add hKa) hTail, integral_add hq hKa,
    integral_const_mul, integral_const_mul, integral_indicator hU,
    integral_indicator hV, integral_indicator hW, hiq, zero_add] at hI
  have hK : 0 ≤ K := mul_nonneg hε.le (div_nonneg hB (sq_nonneg t))
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hscale : K * (A * (2 * t) ^ 2) = ε * (4 * B * A) := by
    dsimp [K]
    field_simp [htpos.ne'] <;> ring
  calc
    (∫ p in {p | r p ≤ t}, m p ∂μ) ≤
        K * (∫ p in V, a p ∂μ) + ε⁻¹ * (∫ p in W, m p ∂μ) := hI
    _ ≤ K * (A * (2 * t) ^ 2) + ε⁻¹ * (∫ p in W, m p ∂μ) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hK) le_rfl
    _ = ε * (4 * B * A) + ε⁻¹ * (∫ p in {p | t ≤ r p}, m p ∂μ) := by rw [hscale]

#print axioms linear_cut_bound
#print axioms quadratic_cut_bound

end Knot036.Tail

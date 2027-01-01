import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace Knot036.Tail

open Set MeasureTheory

/-- A linear bound for both the cut volume and the integrated tube term
gives a quadratic bound for the mass on the cut. -/
theorem tube_quadratic {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (r : X → ℝ) (hr : Continuous r) (hk : ∀ t, IsCompact {x | r x ≤ t})
    (m : X → ℝ) (hm : Continuous m) (F : ℝ → X → ℝ)
    (hf : Continuous (fun p : ℝ × X => F p.1 p.2))
    (L A B D : ℝ) (hl : 0 ≤ L) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hv : ∀ t, 1 ≤ t → μ.real {x | r x ≤ t} ≤ L * t)
    (hi : ∀ t : ℝ, 1 ≤ t →
      (∫ p in {x | r x ≤ t}, (∫ s in Icc (0 : ℝ) t, if 1 + s ≤ r p then F s p else 0) ∂μ) ≤ t * A)
    (hp : ∀ t : ℝ, 1 ≤ t → ∀ p, r p ≤ t →
      m p ≤ B + D * t * (∫ s in Icc (0 : ℝ) t, if 1 + s ≤ r p then F s p else 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → (∫ p in {x | r x ≤ t}, m p ∂μ) ≤ C * t ^ 2 := by
  classical
  refine ⟨L * B + D * A, add_nonneg (mul_nonneg hl hb) (mul_nonneg hd ha), ?_⟩
  intro t ht
  let S : Set X := {x | r x ≤ t}
  let I : Set ℝ := Icc 0 t
  let ν : Measure X := μ.restrict S
  let η : Measure ℝ := (volume : Measure ℝ).restrict I
  let J (p : X) : ℝ := ∫ s in I, if 1 + s ≤ r p then F s p else 0
  have hS : MeasurableSet S := measurableSet_le hr.measurable measurable_const
  have hI : MeasurableSet I := measurableSet_Icc
  have hK : IsCompact S := hk t
  have hKt : IsCompact I := isCompact_Icc
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (hK.measure_lt_top (μ := μ)).ne
  letI : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr
    (hKt.measure_lt_top (μ := (volume : Measure ℝ))).ne
  let G (p : X × ℝ) : ℝ := F p.2 p.1
  let E : Set (X × ℝ) := {p | 1 + p.2 ≤ r p.1}
  have hG : Continuous G := hf.comp continuous_swap
  have hE : MeasurableSet E :=
    measurableSet_le (measurable_const.add measurable_snd) (hr.measurable.comp measurable_fst)
  have hProd : Integrable G (ν.prod η) := by
    have hν : ν.restrict S = ν := by
      dsimp only [ν]
      rw [Measure.restrict_restrict hS, inter_self]
    have hη : η.restrict I = η := by
      dsimp only [η]
      rw [Measure.restrict_restrict hI, inter_self]
    have hres : (ν.prod η).restrict (S ×ˢ I) = ν.prod η := by
      rw [← Measure.prod_restrict, hν, hη]
    rw [← hres]
    exact hG.continuousOn.integrableOn_compact (hK.prod hKt)
  have hEq : (fun p => ∫ s, E.indicator G (p, s) ∂η) = J := by
    funext p
    change (∫ s, E.indicator G (p, s) ∂η) =
      ∫ s, (if 1 + s ≤ r p then F s p else 0) ∂η
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun s => ?_
    by_cases hs : 1 + s ≤ r p
    · have he : (p, s) ∈ E := hs
      simp only [indicator_of_mem he, if_pos hs, G]
    · have he : (p, s) ∉ E := hs
      simp only [indicator_of_notMem he, if_neg hs]
  have hJ : IntegrableOn J S μ := hEq ▸ (hProd.indicator hE).integral_prod_left
  have hmI : IntegrableOn m S μ := hm.continuousOn.integrableOn_compact hK
  have hB : Integrable (fun _ : X => B) ν := integrable_const B
  have hDJ := hJ.const_mul (D * t)
  have hle : (∫ p in S, m p ∂μ) ≤ ∫ p in S, B + (D * t) * J p ∂μ :=
    setIntegral_mono_on hmI (hB.add hDJ) hS (hp t ht)
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have htsq : t ≤ t ^ 2 := by
    simpa only [pow_two] using le_mul_of_one_le_right ht0 ht
  calc
    (∫ p in S, m p ∂μ) ≤ ∫ p in S, B + (D * t) * J p ∂μ := hle
    _ = μ.real S * B + (D * t) * (∫ p in S, J p ∂μ) := by
      rw [integral_add hB hDJ, setIntegral_const, smul_eq_mul, integral_const_mul]
    _ ≤ (L * t) * B + (D * t) * (t * A) :=
      add_le_add (mul_le_mul_of_nonneg_right (hv t ht) hb)
        (mul_le_mul_of_nonneg_left (hi t ht) (mul_nonneg hd ht0))
    _ = (L * B) * t + (D * A) * t ^ 2 := by ring
    _ ≤ (L * B + D * A) * t ^ 2 := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left htsq (mul_nonneg hl hb)) le_rfl

#print axioms tube_quadratic

end Knot036.Tail

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000

namespace Knot036.Tail

open Set MeasureTheory

theorem tube_fubini {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (r : X → ℝ) (hr : Continuous r) (hk : ∀ t, IsCompact {x | r x ≤ t})
    (F : ℝ → X → ℝ) (hf : Continuous (fun p : ℝ × X => F p.1 p.2))
    (t A : ℝ) (ht : 1 ≤ t)
    (ha : ∀ s ∈ Icc (0 : ℝ) t, (∫ p in {x | 1 + s ≤ r x ∧ r x ≤ t}, F s p ∂μ) ≤ A) :
    IntegrableOn (fun p => ∫ s in Icc (0 : ℝ) t, if 1 + s ≤ r p then F s p else 0 ∂volume)
        {x | r x ≤ t} μ ∧
      (∫ p in {x | r x ≤ t},
        (∫ s in Icc (0 : ℝ) t, if 1 + s ≤ r p then F s p else 0 ∂volume) ∂μ) ≤ t * A := by
  let P := {x | r x ≤ t}
  let I := Icc (0 : ℝ) t
  let μP := μ.restrict P
  let ν := (volume : Measure ℝ).restrict I
  let W : Set (ℝ × X) := {q | 1 + q.1 ≤ r q.2}
  let G := W.indicator (fun q : ℝ × X => F q.1 q.2)
  let tube (p : X) := ∫ s in I, if 1 + s ≤ r p then F s p else 0 ∂volume
  have hP : IsCompact P := hk t
  have hI : IsCompact I := isCompact_Icc
  letI : IsFiniteMeasure μP := isFiniteMeasure_restrict.mpr (hP.measure_lt_top (μ := μ)).ne
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (hI.measure_lt_top (μ := volume)).ne
  have hRestrictP : μP.restrict P = μP := by
    dsimp only [μP]
    rw [Measure.restrict_restrict hP.measurableSet, inter_self]
  have hRestrictI : ν.restrict I = ν := by
    dsimp only [ν]
    rw [Measure.restrict_restrict hI.measurableSet, inter_self]
  have hRestrict : (ν.prod μP).restrict (I ×ˢ P) = ν.prod μP := by
    rw [← Measure.prod_restrict, hRestrictI, hRestrictP]
  have hJoint : Integrable (fun q : ℝ × X => F q.1 q.2) (ν.prod μP) := by
    rw [← hRestrict]
    exact hf.continuousOn.integrableOn_compact (hI.prod hP)
  have hW : MeasurableSet W :=
    (isClosed_le (continuous_const.add continuous_fst) (hr.comp continuous_snd)).measurableSet
  have hG : Integrable G (ν.prod μP) := hJoint.indicator hW
  have hPoint (s : ℝ) (p : X) : G (s, p) = if 1 + s ≤ r p then F s p else 0 := by
    by_cases hp : 1 + s ≤ r p
    · simp only [G, indicator_of_mem (show (s, p) ∈ W from hp), if_pos hp]
    · simp only [G, indicator_of_notMem (show (s, p) ∉ W from hp), if_neg hp]
  have hTube : tube = fun p => ∫ s, G (s, p) ∂ν := by
    funext p
    change (∫ s, (if 1 + s ≤ r p then F s p else 0) ∂ν) = ∫ s, G (s, p) ∂ν
    simp only [hPoint]
  have hSlice (s : ℝ) : (∫ p, G (s, p) ∂μP) =
      ∫ p in {x | 1 + s ≤ r x ∧ r x ≤ t}, F s p ∂μ := by
    let Q : Set X := {x | 1 + s ≤ r x}
    have hQ : MeasurableSet Q := (isClosed_le continuous_const hr).measurableSet
    have hEq : (fun p => G (s, p)) = Q.indicator (F s) := by
      funext p
      rw [hPoint]
      by_cases hp : p ∈ Q
      · simp only [indicator_of_mem hp, if_pos (show 1 + s ≤ r p from hp)]
      · simp only [indicator_of_notMem hp, if_neg (show ¬1 + s ≤ r p from hp)]
    change (∫ p, G (s, p) ∂(μ.restrict P)) =
      ∫ p in {x | 1 + s ≤ r x ∧ r x ≤ t}, F s p ∂μ
    rw [hEq, integral_indicator hQ, Measure.restrict_restrict hQ] <;> rfl
  change IntegrableOn tube P μ ∧ (∫ p in P, tube p ∂μ) ≤ t * A
  rw [hTube]
  refine ⟨hG.integral_prod_right, ?_⟩
  calc
    _ = ∫ s, (∫ p, G (s, p) ∂μP) ∂ν := (integral_integral_swap (f := fun s p => G (s,p)) hG).symm
    _ ≤ ∫ _ : ℝ, A ∂ν := by
      refine setIntegral_mono_on hG.integral_prod_left (integrable_const A) hI.measurableSet ?_
      intro s hs
      exact (hSlice s).trans_le (ha s hs)
    _ = _ := by
      change (∫ _ in Icc (0 : ℝ) t, A ∂volume) = t * A
      rw [setIntegral_const, Real.volume_real_Icc_of_le (zero_le_one.trans ht), sub_zero, smul_eq_mul]

#print axioms tube_fubini

end Knot036.Tail
end

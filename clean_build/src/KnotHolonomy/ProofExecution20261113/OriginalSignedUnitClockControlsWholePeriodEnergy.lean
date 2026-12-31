import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith

noncomputable section
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedUnitClockControlsWholePeriodEnergy

private theorem dilate_clock (f : ℝ → ℝ≥0∞) (hf : Measurable f) (a : ℝ)
    (ha : a ≠ 0) (J : Set ℝ) (hJ : MeasurableSet J)
    (hpre : (a * ·) ⁻¹' J = Icc (0 : ℝ) 1) :
    (∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |a| * f (a * s)) = ∫⁻ s in J, f s := by
  let m : ℝ → ℝ := (a * ·)
  have hm : Measurable m := (continuous_const.mul continuous_id).measurable
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  have hμ : ENNReal.ofReal |a| • Measure.map m μ = (volume : Measure ℝ).restrict J := by
    change ENNReal.ofReal |a| • Measure.map m ((volume : Measure ℝ).restrict (Icc 0 1)) = _
    rw [← hpre, ← Measure.restrict_map hm hJ, ← Measure.restrict_smul]
    exact congrArg (fun ν : Measure ℝ => ν.restrict J) (Real.smul_map_volume_mul_left ha)
  change (∫⁻ s, ENNReal.ofReal |a| * f (m s) ∂μ) = _
  calc
    _ = ENNReal.ofReal |a| * (∫⁻ s, f (m s) ∂μ) :=
      lintegral_const_mul (μ := μ) (f := fun s : ℝ => f (m s)) _ (hf.comp hm)
    _ = ENNReal.ofReal |a| * (∫⁻ s, f s ∂Measure.map m μ) :=
      congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal |a| * x)
        (lintegral_map (μ := μ) hf hm).symm
    _ = ∫⁻ s, f s ∂(ENNReal.ofReal |a| • Measure.map m μ) := by
      symm
      simpa only [smul_eq_mul] using
        (lintegral_smul_measure (μ := Measure.map m μ) (ENNReal.ofReal |a|) f)
    _ = _ := by rw [hμ]

private theorem translate_negative_clock (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hperiod : ∀ s : ℝ, f (s + 1) = f s) (a : ℝ) :
    (∫⁻ s in Icc a 0, f s) = ∫⁻ s in Icc (a + 1) 1, f s := by
  let T : ℝ → ℝ := (· + 1)
  have hT : MeasurePreserving T (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume (1 : ℝ)
  have hpre : T ⁻¹' (Icc (a + 1) 1) = Icc a 0 := by
    ext s
    change (a + 1 ≤ s + 1 ∧ s + 1 ≤ 1) ↔ (a ≤ s ∧ s ≤ 0)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmap : Measure.map T ((volume : Measure ℝ).restrict (Icc a 0)) =
      (volume : Measure ℝ).restrict (Icc (a + 1) 1) := by
    rw [← hpre, ← Measure.restrict_map hT.measurable measurableSet_Icc, hT.map_eq]
  rw [← hmap, lintegral_map hf hT.measurable]
  exact lintegral_congr (fun s => (hperiod s).symm)

private theorem whole_period_jensen (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (p : ℝ) (hp : 1 ≤ p) :
    (∫⁻ s in Icc (0 : ℝ) 1, f s) ^ p ≤ ∫⁻ s in Icc (0 : ℝ) 1, f s ^ p := by
  rcases hp.eq_or_lt with he | hp'
  · subst p
    simp
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  have hμ : μ univ = 1 := by simp [μ, Real.volume_Icc]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.HolderConjugate.conjExponent hp') (f := f) (g := fun _ => 1)
    hf.aemeasurable measurable_const.aemeasurable
  have h' : (∫⁻ s, f s ∂μ) ≤ (∫⁻ s, f s ^ p ∂μ) ^ (1 / p) := by
    simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      hμ, ENNReal.rpow_one] using h
  have hp0 : 0 < p := zero_lt_one.trans hp'
  calc
    (∫⁻ s, f s ∂μ) ^ p ≤ ((∫⁻ s, f s ^ p ∂μ) ^ (1 / p)) ^ p :=
      ENNReal.rpow_le_rpow h' hp0.le
    _ = ∫⁻ s, f s ^ p ∂μ := by
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp0.ne', ENNReal.rpow_one]

/-- The weighted normalized clock travels at speed |a|, even for negative a. -/
theorem every_variable_signed_clock_has_its_one_full_period_energy_bound :
  ∀ (f : ℝ → ℝ≥0∞), Measurable f → (∀ s : ℝ, f (s + 1) = f s) →
    ∀ a : ℝ, a ∈ Icc (-1 : ℝ) 1 →
      ∀ p : ℝ, 1 ≤ p →
        (∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |a| * f (a * s)) ^ p ≤
          ∫⁻ s in Icc (0 : ℝ) 1, f s ^ p := by
  intro f hf hfPeriod a ha p hp
  apply le_trans (ENNReal.rpow_le_rpow (z := p) ?_ (zero_le_one.trans hp))
    (whole_period_jensen f hf p hp)
  rcases lt_trichotomy a 0 with hn | hz | hP
  · have hpre : (a * ·) ⁻¹' (Icc a 0) = Icc (0 : ℝ) 1 := by
      ext x
      change (a ≤ a * x ∧ a * x ≤ 0) ↔ (0 ≤ x ∧ x ≤ 1)
      constructor
      · rintro ⟨h₁,h₂⟩
        constructor
        · by_contra! hh
          exact (not_lt_of_ge h₂) (mul_pos_of_neg_of_neg hn hh)
        · by_contra! hh
          have := mul_neg_of_neg_of_pos hn (sub_pos.mpr hh)
          nlinarith
      · rintro ⟨h₁,h₂⟩
        refine ⟨?_,mul_nonpos_of_nonpos_of_nonneg hn.le h₁⟩
        have := mul_nonpos_of_nonpos_of_nonneg hn.le (sub_nonneg.mpr h₂)
        nlinarith
    rw [dilate_clock f hf a hn.ne (Icc a 0) measurableSet_Icc hpre,
      translate_negative_clock f hf hfPeriod a]
    exact lintegral_mono_set fun _ hs => ⟨by linarith [ha.1, hs.1],hs.2⟩
  · subst a
    simp
  · have hpre : (a * ·) ⁻¹' (Icc 0 a) = Icc (0 : ℝ) 1 := by
      ext x
      change (0 ≤ a * x ∧ a * x ≤ a) ↔ (0 ≤ x ∧ x ≤ 1)
      constructor
      · rintro ⟨h₁,h₂⟩
        constructor
        · by_contra! hh
          exact (not_lt_of_ge h₁) (mul_neg_of_pos_of_neg hP hh)
        · by_contra! hh
          have := mul_pos hP (sub_pos.mpr hh)
          nlinarith
      · rintro ⟨h₁,h₂⟩
        refine ⟨mul_nonneg hP.le h₁, ?_⟩
        have := mul_nonneg hP.le (sub_nonneg.mpr h₂)
        nlinarith
    rw [dilate_clock f hf a hP.ne' (Icc 0 a) measurableSet_Icc hpre]
    exact lintegral_mono_set fun _ hs => ⟨hs.1,hs.2.trans ha.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalSignedUnitClockControlsWholePeriodEnergy

import KnotHolonomy.ProofExecution20261113.OriginalActualSpectralActionIsBelowOneSixthOfItsFrequency

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy.ProofExecution20261113.OriginalActualSpectralActionIsBelowOneSixthOfItsFrequency

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualCoverDegreesExcludeEverySpuriousSmallCharge

/- Express the curvature budget in frequency units before comparing it
   with either of the two candidates in the minimum. -/
private theorem normalized_budget {m freq : ℝ} (hm : 0 < m)
    (heq : freq = 2 / (21 * m)) :
    8 * (m / 87) * freq ^ 2 = (16 / 1827) * freq := by
  have hmω : freq * (21 * m) = 2 :=
    (eq_div_iff (by positivity : (21 : ℝ) * m ≠ 0)).mp heq
  calc
    _ = (8 / 1827) * (freq * (21 * m)) * freq := by ring
    _ = _ := by rw [hmω]; ring

private theorem budget_below_both {m freq E : ℝ} (hm : 0 < m)
    (heq : freq = 2 / (21 * m)) (hfreq : 0 < freq)
    (hE : 8 * (m / 87) * freq ^ 2 < E) :
    0 < E ∧ 0 < min E (freq / 30) ∧
      4 * Real.pi ^ 2 * 4 * (m / 87) * freq ^ 2 <
        2 * Real.pi ^ 2 * min E (freq / 30) := by
  have hpositive : 0 < 8 * (m / 87) * freq ^ 2 := by positivity
  have hsmall : 8 * (m / 87) * freq ^ 2 < freq / 30 := by
    rw [normalized_budget hm heq]
    linarith only [hfreq]
  have hmin := lt_min hE hsmall
  refine ⟨hpositive.trans hE, hpositive.trans hmin, ?_⟩
  calc
    _ = 2 * Real.pi ^ 2 * (8 * (m / 87) * freq ^ 2) := by ring
    _ < _ := mul_lt_mul_of_pos_left hmin (by positivity)

/- The degree affects only the translation step. At degree five the
   weak inequality is sharp, and strictness comes from the action. -/
private theorem cover_translation_step {d₀ ν : ℕ} {freq : ℝ}
    (hd : d₀ = 4 ∨ d₀ = 5) (hν : 0 < (ν : ℝ))
    (hperiod : (ν : ℝ) * freq = ((2 * d₀ : ℕ) : ℝ)) :
    freq / 5 ≤ 2 / (ν : ℝ) := by
  have hbound : ((2 * d₀ : ℕ) : ℝ) ≤ 10 := by
    rcases hd with rfl | rfl <;> norm_num
  apply (le_div_iff₀ hν).mpr
  calc
    _ = ((ν : ℝ) * freq) / 5 := by ring
    _ ≤ 2 := by rw [hperiod]; linarith only [hbound]

private theorem translated_integer {ν : ℕ} {freq : ℝ}
    (hν : 0 < (ν : ℝ)) (hstep : freq / 5 ≤ 2 / (ν : ℝ))
    {z : ℤ} (hz : z ≠ 0) :
    freq / 5 ≤ |2 * (z : ℝ) / (ν : ℝ)| := by
  have hz' : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hν]
  refine hstep.trans (div_le_div_of_nonneg_right ?_ hν.le)
  linarith only [hz']

private theorem bounded_action_term {σ : ℤ} {E : ℝ}
    (hσ : |σ| ≤ 1) (hE : 0 < E) :
    |(σ : ℝ) * E| ≤ E := by
  have hσ' : |(σ : ℝ)| ≤ 1 := by exact_mod_cast hσ
  rw [abs_mul, abs_of_pos hE]
  exact mul_le_of_le_one_left hE.le hσ'

private theorem strict_translation_gap {ν : ℕ} {freq E : ℝ}
    (hν : 0 < (ν : ℝ)) (hstep : freq / 5 ≤ 2 / (ν : ℝ))
    (hE : 0 < E) (hupper : E < freq / 6)
    {σ z : ℤ} (hσ : |σ| ≤ 1) (hz : z ≠ 0) :
    freq / 30 < |(σ : ℝ) * E + 2 * (z : ℝ) / (ν : ℝ)| := by
  let a := (σ : ℝ) * E
  let b := 2 * (z : ℝ) / (ν : ℝ)
  have ha : |a| < freq / 6 := (bounded_action_term hσ hE).trans_lt hupper
  have hb : freq / 5 ≤ |b| := translated_integer hν hstep hz
  have htri : |b| ≤ |a + b| + |a| := by
    calc
      _ = |a + b + -a| := by rw [show a + b + -a = b by ring]
      _ ≤ |a + b| + |-a| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  change freq / 30 < |a + b|
  linarith only [ha, hb, htri]

private theorem untranslated_integer {σ : ℤ} {E : ℝ}
    (hσ : σ ≠ 0) (hE : 0 < E) :
    E ≤ |(σ : ℝ) * E| := by
  have hσ' : (1 : ℝ) ≤ |(σ : ℝ)| := by exact_mod_cast Int.one_le_abs hσ
  rw [abs_mul, abs_of_pos hE]
  exact le_mul_of_one_le_left hE.le hσ'

private theorem charge_bounds {ν : ℕ} {freq E : ℝ}
    (hν : 0 < (ν : ℝ)) (hstep : freq / 5 ≤ 2 / (ν : ℝ))
    (hE : 0 < E) (hupper : E < freq / 6) :
    let Λ := fun (σ z : ℤ) => 2 * Real.pi ^ 2 * ((σ : ℝ) * E + 2 * (z : ℝ) / (ν : ℝ))
    (∀ σ z : ℤ, |σ| ≤ 1 → (σ ≠ 0 ∨ z ≠ 0) →
      2 * Real.pi ^ 2 * min E (freq / 30) ≤ |Λ σ z|) ∧
    (∀ σ z : ℤ, |σ| ≤ 1 → z ≠ 0 → 2 * Real.pi ^ 2 * (freq / 30) < |Λ σ z|) := by
  intro Λ
  have hscale : 0 < 2 * Real.pi ^ 2 := by positivity
  have hshift : ∀ σ z : ℤ, |σ| ≤ 1 → z ≠ 0 →
      2 * Real.pi ^ 2 * (freq / 30) < |Λ σ z| := by
    intro σ z hσ hz
    dsimp only [Λ]
    rw [abs_mul, abs_of_pos hscale]
    exact mul_lt_mul_of_pos_left (strict_translation_gap hν hstep hE hupper hσ hz) hscale
  refine ⟨?_, hshift⟩
  intro σ z hσ hne
  by_cases hz : z = 0
  · have hs : σ ≠ 0 := hne.resolve_right (not_not.mpr hz)
    subst z
    simp only [Λ, Int.cast_zero, mul_zero, zero_div, add_zero]
    rw [abs_mul, abs_of_pos hscale]
    exact mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans (untranslated_integer hs hE)) hscale.le
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hscale.le).trans
      (hshift σ z hσ hz).le

theorem both_actual_cover_degrees_exclude_every_spurious_small_charge :
    ∀ (x : SourceSpectralPoint),
      let m := x.m
      let freq : ℝ := x.parameter
      freq = 2 / (21 * (m : ℝ)) → 0 < freq →
      8 * ((m : ℝ) / 87) * freq ^ 2 < x.phaseAction →
      ∀ (d₀ ν : ℕ), (d₀ = 4 ∨ d₀ = 5) → 0 < (ν : ℝ) →
      (ν : ℝ) * freq = ((2 * d₀ : ℕ) : ℝ) →
      let L := 2 * Real.pi ^ 2 * min x.phaseAction (freq / 30)
      let Λ := fun (σ z : ℤ) =>
        2 * Real.pi ^ 2 * ((σ : ℝ) * x.phaseAction + 2 * (z : ℝ) / (ν : ℝ))
      x.phaseAction < freq / 6 ∧ 0 < L ∧
      4 * Real.pi ^ 2 * 4 * ((m : ℝ) / 87) * freq ^ 2 < L ∧
      (∀ σ z : ℤ, |σ| ≤ 1 → (σ ≠ 0 ∨ z ≠ 0) → L ≤ |Λ σ z|) ∧
      (∀ σ z : ℤ, |σ| ≤ 1 → z ≠ 0 → 2 * Real.pi ^ 2 * (freq / 30) < |Λ σ z|) := by
  intro x m freq heq hfreq hlo d₀ ν hd hν hperiod L Λ
  have hm : (0 : ℝ) < m := by
    have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast x.hm
    linarith only [hm₂]
  have hupper := the_actual_spectral_action_is_below_one_sixth_of_its_frequency x heq
  obtain ⟨hE, hmin, hbudget⟩ := budget_below_both hm heq hfreq hlo
  have hstep := cover_translation_step hd hν hperiod
  exact ⟨hupper, mul_pos (by positivity) hmin, hbudget, charge_bounds hν hstep hE hupper⟩

private theorem checkedExpected :
  ∀ (x : SourceSpectralPoint),
      let m := x.m
      let freq : ℝ := x.parameter
      freq = 2 / (21 * (m : ℝ)) → 0 < freq →
      8 * ((m : ℝ) / 87) * freq ^ 2 < x.phaseAction →
      ∀ (d₀ ν : ℕ), (d₀ = 4 ∨ d₀ = 5) → 0 < (ν : ℝ) →
      (ν : ℝ) * freq = ((2 * d₀ : ℕ) : ℝ) →
      let L := 2 * Real.pi ^ 2 * min x.phaseAction (freq / 30)
      let Λ := fun (σ z : ℤ) =>
        2 * Real.pi ^ 2 * ((σ : ℝ) * x.phaseAction + 2 * (z : ℝ) / (ν : ℝ))
      x.phaseAction < freq / 6 ∧ 0 < L ∧
      4 * Real.pi ^ 2 * 4 * ((m : ℝ) / 87) * freq ^ 2 < L ∧
      (∀ σ z : ℤ, |σ| ≤ 1 → (σ ≠ 0 ∨ z ≠ 0) → L ≤ |Λ σ z|) ∧
      (∀ σ z : ℤ, |σ| ≤ 1 → z ≠ 0 → 2 * Real.pi ^ 2 * (freq / 30) < |Λ σ z|) := both_actual_cover_degrees_exclude_every_spurious_small_charge

end KnotHolonomy.ProofExecution20261113.OriginalBothActualCoverDegreesExcludeEverySpuriousSmallCharge

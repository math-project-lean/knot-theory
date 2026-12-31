import KnotHolonomy.ProofExecution20261113.OriginalSingleFrequencySeparatesEverySignedChernPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set KnotHolonomy
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy.ProofExecution20261113.OriginalSingleFrequencySeparatesEverySignedChernPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmallGlobalPerturbationControlsAllSignedPhysicalCuts

private theorem phase_index_zero (m : ℕ) (hm : 2 ≤ m) (ω e : ℝ)
    (hw : ω = 2 / (21 * (m : ℝ))) (hw0 : 0 < ω) (he : 0 < e)
    (hu : e < 3 * ω / 4) (σ k l : ℤ) (hs : |σ| ≤ 1)
    (h : 2 * Real.pi^2 * ((σ : ℝ) * e + 2 * (k : ℝ) + 4 * ω * (l : ℝ)) = 0) :
    σ = 0 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hw' : (m : ℝ) * ω = 2 / 21 := by
    rw [hw]
    field_simp
  let z : ℤ := 21 * (m : ℤ) * k + 4 * l
  have hz : 2 * (k : ℝ) + 4 * ω * (l : ℝ) = ω * (z : ℝ) := by
    unfold z
    push_cast
    linarith only [congrArg (fun v : ℝ => v * (k : ℝ)) hw']
  have h0 := (mul_eq_zero.mp h).resolve_left (by positivity)
  rw [add_assoc, hz] at h0
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have hslo : (-1 : ℝ) ≤ σ := by exact_mod_cast hs₁
  have hshi : (σ : ℝ) ≤ 1 := by exact_mod_cast hs₂
  rcases lt_trichotomy z 0 with hz' | hz' | hz'
  · have hn : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith only [h0, hu, hw0, mul_le_mul_of_nonneg_left hn hw0.le,
      mul_le_mul_of_nonneg_right hshi he.le]
  · rw [hz', Int.cast_zero, mul_zero, add_zero] at h0
    have hσ := (mul_eq_zero.mp h0).resolve_right he.ne'
    exact_mod_cast hσ
  · have hn : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    linarith only [h0, hu, hw0, mul_le_mul_of_nonneg_left hn hw0.le,
      mul_le_mul_of_nonneg_right hslo he.le]

theorem one_original_small_perturbation_rules_out_every_large_region_with_an_approximate_period :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    ∃ a : ParameterInterval m, ∃ ha : a ∈ spectralParameters m,
      let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
      let ω : ℝ := a
      ω = 2 / (21 * (m : ℝ)) ∧ 0 < ω ∧
      8 * ((m : ℝ) / 87) * ω^2 < x.phaseAction ∧ x.phaseAction < 3 * ω / 4 ∧
      ∀ η : ℝ, 0 < η →
      ∃ ρ δ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < δ ∧
      ∀ (P : ℕ) (γ b Y : ℝ), (P : ℝ) ≤ (m : ℝ) / 87 → |γ| ≤ ρ → |b| ≤ ρ →
        (1 - γ^2) * Y ≤ 4 * Real.pi^2 * (4 * (P : ℝ) * ω^2) + 2 * (1/2 : ℝ)^2 * b^2 →
        Y ≤ 2 * Real.pi^2 * ω ∧
        ∀ T Q : ℝ, 0 ≤ T → T ≤ Y → 0 ≤ T - Q →
          T - Q ≤ γ^2 * Y + 2 * (1/2 : ℝ)^2 * b^2 →
          ∀ σ k l : ℤ, |σ| ≤ 1 →
          let E := 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * ω * (l : ℝ))
          |Q - E| ≤ δ → E = 0 ∧ σ = 0 ∧ T < η := by
  intro m hm
  obtain ⟨a, ha, hw, hwpos, hl, hu, r, Δ, hr, hr1, hd, gap⟩ :=
    the_same_rational_frequency_separates_every_signed_period_by_one_strict_gap m hm
  let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
  let ω : ℝ := a
  have hw0 : 0 < ω := hwpos
  have he : 0 < x.phaseAction := lt_of_le_of_lt
    (by positivity : 0 ≤ 8 * ((m : ℝ) / 87) * ω^2) hl
  refine ⟨a, ha, hw, hwpos, hl, hu, ?_⟩
  intro η hη
  let D := 2 * Real.pi^2 * ω
  have hD : 0 < D := by unfold D; positivity
  let δ := min (Δ / 4) (η / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδd : δ ≤ Δ / 4 := min_le_left _ _
  have hδη : δ ≤ η / 4 := min_le_right _ _
  let ρ := min r (δ / (D + 1))
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρ1 := hρr.trans_lt hr1
  have hbudget : ρ * (D + 1) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have small : ∀ u : ℝ, |u| ≤ ρ → u^2 ≤ ρ := by
    intro u hu'
    have hh := mul_le_mul hu' (hu'.trans hρ1.le) (abs_nonneg u) hρ.le
    rwa [← sq, sq_abs, mul_one] at hh
  refine ⟨ρ, δ, hρ, hρ1, hδ, ?_⟩
  intro P γ b Y hP hg hb hy
  obtain ⟨hY, hsep⟩ := gap P γ b Y hP (hg.trans hρr) (hb.trans hρr) hy
  have hYD : Y ≤ D := (le_add_of_nonneg_right hd.le).trans hY
  refine ⟨hYD, ?_⟩
  intro T Q hT hTY hQ hdiff σ k l hs
  let E := 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * ω * (l : ℝ))
  change |Q - E| ≤ δ → E = 0 ∧ σ = 0 ∧ T < η
  intro hclose
  obtain ⟨hlo, hhi⟩ := abs_le.mp hclose
  have herr : T - Q ≤ δ := by
    linarith only [hdiff, hbudget, mul_le_mul_of_nonneg_left hYD (sq_nonneg γ),
      mul_le_mul_of_nonneg_right (small γ hg) hD.le, small b hb, hρ]
  have hzero : E = 0 := by
    have hlt : |E| < Y + Δ := abs_lt.mpr ⟨by
      linarith only [hhi, herr, hT, hTY, hδd, hd], by
      linarith only [hlo, hQ, hTY, hδd, hd]⟩
    exact (hsep σ k l hs).resolve_right (not_le.mpr hlt)
  exact ⟨hzero, phase_index_zero m hm ω x.phaseAction hw hw0 he hu σ k l hs hzero,
    by linarith only [hzero, hhi, herr, hδη, hη]⟩

end KnotHolonomy.ProofExecution20261113.OriginalOneSmallGlobalPerturbationControlsAllSignedPhysicalCuts

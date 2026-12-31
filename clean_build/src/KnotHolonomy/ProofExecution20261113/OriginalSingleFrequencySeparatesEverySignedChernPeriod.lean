import KnotHolonomy.ProofExecution20261113.OriginalSourceHasASingleRationalPhaseBarrier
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
open KnotHolonomy.ProofExecution20261113.OriginalSourceHasASingleRationalPhaseBarrier

namespace KnotHolonomy.ProofExecution20261113.OriginalSingleFrequencySeparatesEverySignedChernPeriod

private theorem phase_upper (m : ℕ) (hm : 2 ≤ m) (a : ParameterInterval m)
    (ha : a ∈ spectralParameters m) (hw : (a : ℝ) = 2 / (21 * (m : ℝ))) :
    (SourceSpectralPoint.mk m hm a ha).phaseAction < 3 * (a : ℝ) / 4 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp : (0 : ℝ) < (m : ℝ) := by linarith
  let model := concretePhaseModel m hm
  change model.action (a : ℝ) < 3 * (a : ℝ) / 4
  have hb := holonomyAction_bounds_on (beta := model.beta)
    (w0 := birthFrequency (m : ℝ)) (hi := 3 / (10 * Real.pi * (m : ℝ)))
    (w := (a : ℝ)) a.property
    (by rw [scaled_holonomy_endpoint (m : ℝ) hp]; exact model.continuous_phase)
    (by rw [scaled_holonomy_endpoint (m : ℝ) hp]; exact model.phase_range)
  refine lt_of_le_of_lt hb.2 ?_
  apply (mul_lt_mul_iff_right₀ hp).mp
  have h : (13 : ℝ) / 168 < 1 / (4 * Real.pi) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [Real.pi_lt_d4]
  have hw' : (m : ℝ) * (a : ℝ) = 2 / 21 := by rw [hw]; field_simp
  linarith only [hw', h.trans_le (birthFrequency_bounds hmR).2.1]

private theorem uniform_gap (R D : ℝ) (hR : 0 ≤ R) (hD : R < D) :
    ∃ ρ Δ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < Δ ∧
      ∀ γ b Y : ℝ, |γ| ≤ ρ → |b| ≤ ρ →
        (1 - γ^2) * Y ≤ R + 2 * (1/2 : ℝ)^2 * b^2 → Y + Δ ≤ D := by
  let T := (R + D) / 2
  have hRT : R < T := by unfold T; linarith
  have hTD : T < D := by unfold T; linarith
  have hT := hR.trans_lt hRT
  let ρ := min (1/2 : ℝ) ((T - R) / (T + 1))
  have hr : 0 < ρ := lt_min (by norm_num) (div_pos (sub_pos.mpr hRT) (by positivity))
  have hr1 : ρ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num : (1/2 : ℝ) < 1)
  have hbudget : ρ * (T + 1) ≤ T - R :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have small : ∀ u : ℝ, |u| ≤ ρ → u^2 ≤ ρ := by
    intro u hu
    have hh := mul_le_mul hu (hu.trans hr1.le) (abs_nonneg u) hr.le
    rwa [← sq, sq_abs, mul_one] at hh
  refine ⟨ρ, D - T, hr, hr1, sub_pos.mpr hTD, ?_⟩
  intro γ b Y hg hb hy
  have hg' := small γ hg
  have hY : Y ≤ T := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (hg'.trans_lt hr1))
    linarith only [hy, hbudget, small b hb, mul_le_mul_of_nonneg_right hg' hT.le, hr]
  linarith only [hY]

private theorem signed_gap (ω e : ℝ) (hw : 0 < ω) (he : 0 < e)
    (hu : e < 3 * ω / 4) (σ z : ℤ) (hs : |σ| ≤ 1) :
    (σ : ℝ) * e + ω * (z : ℝ) = 0 ∨
      min e (ω / 4) ≤ |(σ : ℝ) * e + ω * (z : ℝ)| := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have hslo : (-1 : ℝ) ≤ σ := by exact_mod_cast hs₁
  have hshi : (σ : ℝ) ≤ 1 := by exact_mod_cast hs₂
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    right
    refine (min_le_right _ _).trans (le_trans ?_ (neg_le_abs _))
    linarith only [hu, mul_le_mul_of_nonneg_left hz' hw.le,
      mul_le_mul_of_nonneg_right hshi he.le]
  · subst z
    have hs' : σ = -1 ∨ σ = 0 ∨ σ = 1 := by omega
    rcases hs' with h | h | h
    · subst σ
      right
      simp [abs_of_pos he]
    · subst σ
      left
      simp
    · subst σ
      right
      simp [abs_of_pos he]
  · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    right
    refine (min_le_right _ _).trans (le_trans ?_ (le_abs_self _))
    linarith only [hu, mul_le_mul_of_nonneg_left hz' hw.le,
      mul_le_mul_of_nonneg_right hslo he.le]

theorem the_same_rational_frequency_separates_every_signed_period_by_one_strict_gap :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    ∃ a : ParameterInterval m, ∃ ha : a ∈ spectralParameters m,
      let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
      let ω : ℝ := a
      ω = 2 / (21 * (m : ℝ)) ∧ 0 < ω ∧
      8 * ((m : ℝ) / 87) * ω^2 < x.phaseAction ∧ x.phaseAction < 3 * ω / 4 ∧
      ∃ ρ Δ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < Δ ∧
      ∀ (P : ℕ) (γ b Y : ℝ), (P : ℝ) ≤ (m : ℝ) / 87 → |γ| ≤ ρ → |b| ≤ ρ →
        (1 - γ^2) * Y ≤ 4 * Real.pi^2 * (4 * (P : ℝ) * ω^2) + 2 * (1/2 : ℝ)^2 * b^2 →
        Y + Δ ≤ 2 * Real.pi^2 * ω ∧
        ∀ σ k l : ℤ, |σ| ≤ 1 →
          let E := 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * ω * (l : ℝ))
          E = 0 ∨ Y + Δ ≤ |E| := by
  intro m hm
  obtain ⟨a, ha, hw, hwpos, hl, _⟩ := the_actual_source_has_its_single_rational_phase_barrier m hm
  let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
  let ω : ℝ := a
  let e := x.phaseAction
  let c := 8 * ((m : ℝ) / 87) * ω^2
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hw' : (m : ℝ) * ω = 2 / 21 := by
    unfold ω
    rw [hw]
    field_simp
  have hc : c = (16 / 1827) * ω := by
    unfold c
    linarith only [congrArg (fun v : ℝ => v * ω) hw']
  have hw0 : 0 < ω := hwpos
  have hc0 : 0 < c := by rw [hc]; positivity
  have he : c < e := hl
  have hu : e < 3 * ω / 4 := phase_upper m hm a ha hw
  have hmin : c < min e (ω / 4) := lt_min he (by linarith only [hc, hw0])
  let A := 2 * Real.pi^2
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨ρ, Δ, hr, hr1, hd, gap⟩ := uniform_gap (A * c) (A * min e (ω / 4))
    (mul_pos hA hc0).le (mul_lt_mul_of_pos_left hmin hA)
  refine ⟨a, ha, hw, hwpos, hl, hu, ρ, Δ, hr, hr1, hd, ?_⟩
  intro P γ b Y hP hg hb hy
  have hbnd : 4 * Real.pi^2 * (4 * (P : ℝ) * ω^2) ≤ A * c := by
    unfold A c
    linarith only [mul_le_mul_of_nonneg_left hP (mul_nonneg (sq_nonneg Real.pi) (sq_nonneg ω))]
  have hY := gap γ b Y hg hb (hy.trans (add_le_add hbnd le_rfl))
  constructor
  · exact hY.trans (mul_le_mul_of_nonneg_left
      ((min_le_right e (ω / 4)).trans (by linarith only [hw0] : ω / 4 ≤ ω)) hA.le)
  intro σ k l hs
  let z : ℤ := 21 * (m : ℤ) * k + 4 * l
  have hz : 2 * (k : ℝ) + 4 * ω * (l : ℝ) = ω * (z : ℝ) := by
    unfold z
    push_cast
    linarith only [congrArg (fun v : ℝ => v * (k : ℝ)) hw']
  change A * ((σ : ℝ) * e + 2 * (k : ℝ) + 4 * ω * (l : ℝ)) = 0 ∨
    Y + Δ ≤ |A * ((σ : ℝ) * e + 2 * (k : ℝ) + 4 * ω * (l : ℝ))|
  rw [add_assoc, hz]
  rcases signed_gap ω e hw0 (hc0.trans he) hu σ z hs with h | h
  · left
    rw [h, mul_zero]
  · right
    rw [abs_mul, abs_of_pos hA]
    exact hY.trans (mul_le_mul_of_nonneg_left h hA.le)

end KnotHolonomy.ProofExecution20261113.OriginalSingleFrequencySeparatesEverySignedChernPeriod

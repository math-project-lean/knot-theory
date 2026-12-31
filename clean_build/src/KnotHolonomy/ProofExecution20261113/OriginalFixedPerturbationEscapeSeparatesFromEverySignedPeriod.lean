import KnotHolonomy.ProofExecution20261113.OriginalEscapingEnergySelectsArbitrarilySmallSimultaneousEndCuts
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
open Filter Topology
open KnotHolonomy.ProofExecution20261113.OriginalEscapingEnergySelectsArbitrarilySmallSimultaneousEndCuts
open KnotHolonomy.ProofExecution20261113.OriginalSingleFrequencySeparatesEverySignedChernPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedPerturbationEscapeSeparatesFromEverySignedPeriod

theorem the_same_fixed_perturbation_is_tight_or_every_signed_period_is_separated_along_good_cuts :
  ∀ (m : ℕ) (hm : 2 ≤ m) (a : ParameterInterval m) (ha : a ∈ spectralParameters m),
    let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
    let ω : ℝ := a
    ω = 2 / (21 * (m : ℝ)) →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (P : ℕ) (γ b : ℝ), (P : ℝ) ≤ (m : ℝ) / 87 → |γ| ≤ ρ → |b| ≤ ρ →
    ∀ (Y : ℕ → ℝ) (T Q : ℕ → ℝ → ℝ) (B : ℕ → Bool → ℝ → ℝ) (G : ℕ → ℝ → Prop),
    (∀ j, (1 - γ^2) * Y j ≤ 4 * Real.pi^2 * (4 * (P : ℝ) * ω^2) + 2 * (1/2 : ℝ)^2 * b^2) →
    (∀ j, Antitone (T j)) →
    (∀ j t, 2 ≤ t → 0 ≤ T j t ∧ (1 - γ^2) * T j t ≤ Q j t ∧ Q j t ≤ T j t ∧ T j t ≤ Y j) →
    (∀ j a θ, 2 ≤ a → 0 < θ → T j a - T j (a+1) ≤ θ →
      ∃ t ∈ Ioo a (a+1), G j t ∧ (∀ e, 0 ≤ B j e t ∧ B j e t ≤ 2 * θ)) →
    (∀ η : ℝ, 0 < η → ∃ R : ℝ, 2 ≤ R ∧ ∀ j t, R ≤ t → T j t < η) ∨
    ∃ (η δ : ℝ) (j : ℕ → ℕ) (t : ℕ → ℝ), 0 < η ∧ 0 < δ ∧
      StrictMono t ∧ Tendsto t atTop atTop ∧
      (∀ n : ℕ, (n : ℝ) + 2 < t n ∧ G (j n) (t n) ∧ η ≤ T (j n) (t n) ∧
        (∀ σ k l : ℤ, |σ| ≤ 1 → δ ≤ |Q (j n) (t n) - 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * ω * (l : ℝ))|) ∧
        ∀ e, 0 ≤ B (j n) e (t n) ∧ B (j n) e (t n) ≤ 1 / ((n : ℝ) + 1)) ∧
      ∀ e, Tendsto (fun n => B (j n) e (t n)) atTop (𝓝 0) := by
  intro m hm a ha x ω hω
  obtain ⟨a', ha', hω', _, _, _, ρ, Δ, hρ, hρ1, hΔ, hgap⟩ :=
    the_same_rational_frequency_separates_every_signed_period_by_one_strict_gap m hm
  have heq : a' = a := Subtype.ext (hω'.trans hω.symm)
  subst a'
  refine ⟨ρ, hρ, hρ1, ?_⟩
  intro P γ b hP hγ hb Y T Q B G hY hanti hT hcut
  have hpos : 0 < 1 - γ^2 :=
    sub_pos.mpr ((sq_lt_one_iff_abs_lt_one γ).mpr (hγ.trans_lt hρ1))
  have hsep (j : ℕ) := hgap P γ b (Y j) hP hγ hb (hY j)
  have hbound (j : ℕ) (t : ℝ) (ht : 2 ≤ t) :
      0 ≤ T j t ∧ T j t ≤ 2 * Real.pi^2 * ω := by
    obtain ⟨h0, _, _, hle⟩ := hT j t ht
    exact ⟨h0, hle.trans ((le_add_of_nonneg_right hΔ.le).trans (hsep j).1)⟩
  rcases failure_of_uniform_tightness_selects_increasing_good_cuts_with_both_slice_energies_tending_to_zero
      (2 * Real.pi^2 * ω) T B G hanti hbound hcut with
    htight | ⟨η, j, t, hη, hmono, htop, hgood, hlim⟩
  · exact Or.inl htight
  right
  let δ := min ((1 - γ^2) * η) Δ
  refine ⟨η, δ, j, t, hη, lt_min (mul_pos hpos hη) hΔ, hmono, htop, ?_, hlim⟩
  intro n
  obtain ⟨ht, hg, htail, hslice⟩ := hgood n
  refine ⟨ht, hg, htail, ?_, hslice⟩
  have ht2 : 2 ≤ t n := (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans ht.le
  obtain ⟨_, hlo, hhi, hy⟩ := hT (j n) (t n) ht2
  have hlow : (1 - γ^2) * η ≤ Q (j n) (t n) :=
    (mul_le_mul_of_nonneg_left htail hpos.le).trans hlo
  have hQ : 0 ≤ Q (j n) (t n) := (mul_pos hpos hη).le.trans hlow
  intro σ k l hσ
  let E := 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * ω * (l : ℝ))
  change δ ≤ |Q (j n) (t n) - E|
  have hperiod : E = 0 ∨ Y (j n) + Δ ≤ |E| := (hsep (j n)).2 σ k l hσ
  rcases hperiod with he | he
  · rw [he, sub_zero, abs_of_nonneg hQ]
    exact (min_le_left _ _).trans hlow
  · calc
      δ ≤ Δ := min_le_right _ _
      _ ≤ |E| - |Q (j n) (t n)| := by
        rw [abs_of_nonneg hQ]
        linarith only [he, hhi, hy]
      _ ≤ |E - Q (j n) (t n)| := abs_sub_abs_le_abs_sub _ _
      _ = _ := abs_sub_comm _ _

end KnotHolonomy.ProofExecution20261113.OriginalFixedPerturbationEscapeSeparatesFromEverySignedPeriod

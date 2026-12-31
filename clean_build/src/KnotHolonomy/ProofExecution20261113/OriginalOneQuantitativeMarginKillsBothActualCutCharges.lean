import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoverDegreesExcludeEverySpuriousSmallCharge

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy.ProofExecution20261113.OriginalBothActualCoverDegreesExcludeEverySpuriousSmallCharge

namespace KnotHolonomy.ProofExecution20261113.OriginalOneQuantitativeMarginKillsBothActualCutCharges

private theorem small_charge_vanishes {L : ℝ} {Λ : ℤ → ℤ → ℝ}
    (hgap : ∀ σ z : ℤ, |σ| ≤ 1 → (σ ≠ 0 ∨ z ≠ 0) → L ≤ |Λ σ z|)
    {s k : ℤ} (hs : |s| ≤ 1) (hsmall : |Λ s k| < L) :
    s = 0 ∧ k = 0 := by
  constructor
  · by_contra h
    exact hsmall.not_ge (hgap s k hs (Or.inl h))
  · by_contra h
    exact hsmall.not_ge (hgap s k hs (Or.inr h))

private theorem perturbed_bound {L V Δ T P q j : ℝ}
    (hΔ : 0 < Δ) (hgap : V + 4 * Δ ≤ L)
    (hT : T ≤ V + Δ) (hP : P ≤ Δ)
    (hq : |q| ≤ T + P) (hj : |j| ≤ Δ) :
    |q - j| < L := by
  calc
    _ ≤ |q| + |j| := abs_sub _ _
    _ ≤ T + P + Δ := add_le_add hq hj
    _ < L := by linarith only [hΔ, hgap, hT, hP]

theorem one_quantitative_margin_kills_both_actual_cut_charges :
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
      let V := 4 * Real.pi ^ 2 * 4 * ((m : ℝ) / 87) * freq ^ 2
      ∃ Δ : ℝ, 0 < Δ ∧ V + 4 * Δ ≤ L ∧
      ∀ (T Q P : ℝ) (J : Bool → ℝ) (σ z : ℤ),
        0 ≤ P → P ≤ Δ → 0 ≤ T → T ≤ V + Δ → Q ≤ T → T ≤ Q + P →
        |J true| + |J false| ≤ Δ → |σ| ≤ 1 → Q - J true + J false = Λ σ z →
        σ = 0 ∧ z = 0 ∧ |Q| ≤ |J true| + |J false| ∧
        T ≤ |J true| + |J false| + P ∧
        (∀ (κ j : ℝ) (s k : ℤ), |s| ≤ 1 → |κ| ≤ T + P →
          |j| ≤ Δ → κ - j = Λ s k → s = 0 ∧ k = 0) := by
  intro x m freq heq hfreq hlo d₀ ν hd hν hperiod L Λ V
  obtain ⟨_, _, hbudget, hgap, _⟩ :=
    both_actual_cover_degrees_exclude_every_spurious_small_charge
      x heq hfreq hlo d₀ ν hd hν hperiod
  change V < L at hbudget
  change ∀ σ z : ℤ, |σ| ≤ 1 → (σ ≠ 0 ∨ z ≠ 0) → L ≤ |Λ σ z| at hgap
  let Δ := (L - V) / 4
  have hΔ : 0 < Δ := div_pos (sub_pos.mpr hbudget) (by norm_num)
  have hmargin : V + 4 * Δ ≤ L := by
    dsimp only [Δ]
    linarith
  refine ⟨Δ, hΔ, hmargin, ?_⟩
  intro T Q P J σ z hP₀ hP hT₀ hT hQT hTQ hJ hσ hcharge
  have hkill : ∀ (κ j : ℝ) (s k : ℤ), |s| ≤ 1 → |κ| ≤ T + P →
      |j| ≤ Δ → κ - j = Λ s k → s = 0 ∧ k = 0 := by
    intro κ j s k hs hκ hj he
    apply small_charge_vanishes hgap hs
    rw [← he]
    exact perturbed_bound hΔ hmargin hT hP hκ hj
  have hQ : |Q| ≤ T + P := by
    rw [abs_le]
    constructor <;> linarith only [hP₀, hT₀, hQT, hTQ]
  have hdiff : |J true - J false| ≤ |J true| + |J false| := abs_sub _ _
  have he : Q - (J true - J false) = Λ σ z := by
    rw [← hcharge]
    ring
  obtain ⟨hs, hz⟩ := hkill Q (J true - J false) σ z hσ hQ (hdiff.trans hJ) he
  have hzero : Λ σ z = 0 := by simp [Λ, hs, hz]
  have hvalue := sub_eq_zero.mp (he.trans hzero)
  have habs : |Q| ≤ |J true| + |J false| := by rw [hvalue]; exact hdiff
  exact ⟨hs, hz, habs, hTQ.trans (add_le_add ((le_abs_self Q).trans habs) le_rfl), hkill⟩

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
      let V := 4 * Real.pi ^ 2 * 4 * ((m : ℝ) / 87) * freq ^ 2
      ∃ Δ : ℝ, 0 < Δ ∧ V + 4 * Δ ≤ L ∧
      ∀ (T Q P : ℝ) (J : Bool → ℝ) (σ z : ℤ),
        0 ≤ P → P ≤ Δ → 0 ≤ T → T ≤ V + Δ → Q ≤ T → T ≤ Q + P →
        |J true| + |J false| ≤ Δ → |σ| ≤ 1 → Q - J true + J false = Λ σ z →
        σ = 0 ∧ z = 0 ∧ |Q| ≤ |J true| + |J false| ∧
        T ≤ |J true| + |J false| + P ∧
        (∀ (κ j : ℝ) (s k : ℤ), |s| ≤ 1 → |κ| ≤ T + P →
          |j| ≤ Δ → κ - j = Λ s k → s = 0 ∧ k = 0) := one_quantitative_margin_kills_both_actual_cut_charges

end KnotHolonomy.ProofExecution20261113.OriginalOneQuantitativeMarginKillsBothActualCutCharges

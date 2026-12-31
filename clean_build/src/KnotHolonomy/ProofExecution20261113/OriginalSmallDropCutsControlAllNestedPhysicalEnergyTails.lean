import KnotHolonomy.ProofExecution20261113.OriginalOneSmallGlobalPerturbationControlsAllSignedPhysicalCuts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set KnotHolonomy
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy.ProofExecution20261113.OriginalOneSmallGlobalPerturbationControlsAllSignedPhysicalCuts

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallDropCutsControlAllNestedPhysicalEnergyTails

theorem one_original_small_drop_cut_controls_all_nested_energy_tails :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    ∃ a : ParameterInterval m, ∃ ha : a ∈ spectralParameters m,
      let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
      let ω : ℝ := a
      ω = 2 / (21 * (m : ℝ)) ∧ 0 < ω ∧
      8 * ((m : ℝ) / 87) * ω^2 < x.phaseAction ∧ x.phaseAction < 3 * ω / 4 ∧
      ∀ η : ℝ, 0 < η →
      ∃ ρ δ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < δ ∧
      ∀ θ : ℝ, 0 < θ →
      ∃ N : ℕ, 0 < N ∧
      ∀ (P : ℕ) (γ b Y : ℝ), (P : ℝ) ≤ (m : ℝ) / 87 → |γ| ≤ ρ → |b| ≤ ρ →
        (1 - γ^2) * Y ≤ 4 * Real.pi^2 * (4 * (P : ℝ) * ω^2) + 2 * (1/2 : ℝ)^2 * b^2 →
        ∀ T : ℕ → ℝ, Antitone T → (∀ n, 0 ≤ T n ∧ T n ≤ Y) →
        (∀ i, i < N → T i - T (i+1) ≤ θ →
          ∃ (A Q : ℝ) (σ k l : ℤ), T (i+1) ≤ A ∧ A ≤ T i ∧
            0 ≤ A - Q ∧ A - Q ≤ γ^2 * Y + 2 * (1/2 : ℝ)^2 * b^2 ∧
            |σ| ≤ 1 ∧
            |Q - 2 * Real.pi^2 * ((σ : ℝ) * x.phaseAction + 2 * (k : ℝ) + 4 * ω * (l : ℝ))| ≤ δ) →
        T N < η ∧
        ∃ (i : ℕ) (A Q : ℝ) (k l : ℤ), i < N ∧ T i - T (i+1) ≤ θ ∧
          T (i+1) ≤ A ∧ A ≤ T i ∧ A < η ∧
          0 ≤ A - Q ∧ A - Q ≤ γ^2 * Y + 2 * (1/2 : ℝ)^2 * b^2 ∧
          2 * (k : ℝ) + 4 * ω * (l : ℝ) = 0 ∧ |Q| ≤ δ := by
  intro m hm
  obtain ⟨a, ha, hw, hwpos, hl, hu, control⟩ :=
    one_original_small_perturbation_rules_out_every_large_region_with_an_approximate_period m hm
  let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
  let ω : ℝ := a
  have hw0 : 0 < ω := hwpos
  refine ⟨a, ha, hw, hwpos, hl, hu, ?_⟩
  intro η hη
  obtain ⟨ρ, δ, hr, hr1, hd, bound⟩ := control η hη
  refine ⟨ρ, δ, hr, hr1, hd, ?_⟩
  intro θ hθ
  let D := 2 * Real.pi^2 * ω
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (D / θ)
  have hN0 : 0 < N := by
    exact_mod_cast ((div_pos hD hθ).trans hN)
  have hlarge : D < (N : ℝ) * θ := (div_lt_iff₀ hθ).mp hN
  refine ⟨N, hN0, ?_⟩
  intro P γ b Y hP hg hb hy T hanti hT cuts
  obtain ⟨hY, period⟩ := bound P γ b Y hP hg hb hy
  have htop : T 0 ≤ D := (hT 0).2.trans hY
  have hex : ∃ i : ℕ, i < N ∧ T i - T (i+1) ≤ θ := by
    by_contra hnone
    have hsum : ∀ n : ℕ, n ≤ N → (n : ℝ) * θ + T n ≤ T 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have hstep : θ < T n - T (n+1) :=
          lt_of_not_ge (fun h => hnone ⟨n, hn, h⟩)
        rw [Nat.cast_succ]
        linarith only [hstep, ih (Nat.le_of_succ_le hn)]
    linarith only [hlarge, hsum N le_rfl, (hT N).1, htop]
  obtain ⟨i, hi, hdrop⟩ := hex
  obtain ⟨A, Q, σ, k, l, hlow, hhigh, hQ, herr, hs, hnear⟩ := cuts i hi hdrop
  have hA0 := (hT (i+1)).1.trans hlow
  have hAY := hhigh.trans (hT i).2
  obtain ⟨hE, hσ, hsmall⟩ := period A Q hA0 hAY hQ herr σ k l hs hnear
  have hQδ : |Q| ≤ δ := by
    rw [hE, sub_zero] at hnear
    exact hnear
  have hkl := (mul_eq_zero.mp hE).resolve_left (by positivity)
  rw [hσ, Int.cast_zero, zero_mul, zero_add] at hkl
  have htail : T N ≤ T (i+1) := hanti (Nat.succ_le_of_lt hi)
  exact ⟨(htail.trans hlow).trans_lt hsmall, i, A, Q, k, l, hi, hdrop, hlow, hhigh,
    hsmall, hQ, herr, hkl, hQδ⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmallDropCutsControlAllNestedPhysicalEnergyTails

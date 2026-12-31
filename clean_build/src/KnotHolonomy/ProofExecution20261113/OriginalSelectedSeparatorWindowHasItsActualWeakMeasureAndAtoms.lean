import KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms

noncomputable section

open Set Filter MeasureTheory KnotHolonomy.FullContracts20261013
open scoped Classical _root_.Topology ENNReal NNReal BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorWindowHasItsActualWeakMeasureAndAtoms

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def ExpectedWholeB2619 : Prop :=
  ∀ (μ : ℕ → Measure E4) (ι : ℕ → ℕ)
    (p : ℕ → E4) (s : ℕ → ℝ) (E η : ℝ),
    let c := Real.exp 1
    let H : Set E4 := Metric.closedBall 0 c \ Metric.ball 0 c⁻¹
    let Kwin : Set E4 := Metric.closedBall 0 (2 * c) \ Metric.ball 0 (c⁻¹ / 2)
    let std : Set E4 := Metric.ball 0 c \ Metric.ball 0 c⁻¹
    let norm := fun n (z : E4) => (s n)⁻¹ • (z - p n)
    let aff := fun n (z : E4) => p n + s n • z
    let raw := fun n => Measure.map (norm n) (μ (ι n))
    StrictMono ι → (∀ n, 0 < s n) → 0 ≤ E → 0 < η →
    (∀ n, μ (ι n) univ ≤ ENNReal.ofReal E) →
    (∀ n, ENNReal.ofReal η ≤ raw n std) →
    ∃ (m : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (L : FiniteMeasure E4),
      StrictMono κ ∧ StrictMono (ι ∘ κ) ∧
      (∀ n, (m n : Measure E4) = (raw n).restrict Kwin) ∧
      Tendsto (m ∘ κ) atTop (𝓝 L) ∧
      (L : Measure E4) Kwinᶜ = 0 ∧ (L : Measure E4) univ ≤ ENNReal.ofReal E ∧
      ENNReal.ofReal η ≤ (L : Measure E4) H ∧
      (∀ n (B : Set E4), MeasurableSet B → B ⊆ Kwin →
        norm n ⁻¹' B = aff n '' B ∧ (m n : Measure E4) B = μ (ι n) (aff n '' B)) ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ T : Finset E4,
          (∀ x, x ∈ T ↔ x ∈ H ∧ ENNReal.ofReal δ ≤ (L : Measure E4) {x}) ∧
          (∀ x ∈ H, x ∉ T → ∃ r > 0,
            Metric.closedBall x r ⊆ interior Kwin ∧
            (L : Measure E4) (Metric.closedBall x r) < ENNReal.ofReal δ ∧
            ∀ᶠ n in atTop, (m (κ n) : Measure E4) (Metric.closedBall x r) < ENNReal.ofReal δ) ∧
          ((T.Nonempty ∧
            ∃ (κ' : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono κ' ∧
              StrictMono (ι ∘ κ ∘ κ') ∧ Tendsto τ atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧
              (∀ n x, x ∈ T →
                let k := κ (κ' n)
                let q := aff k x
                let ρ := s k * τ n
                Metric.ball x (τ n) ⊆ Kwin ∧ 0 < ρ ∧
                dist q (p k) = s k * ‖x‖ ∧
                norm k ⁻¹' Metric.ball x (τ n) = Metric.ball q ρ ∧
                (m k : Measure E4) (Metric.ball x (τ n)) = μ (ι k) (Metric.ball q ρ) ∧
                ENNReal.ofReal (δ / 2) ≤ μ (ι k) (Metric.ball q ρ)) ∧
              (∀ᶠ n in atTop, ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
                let k := κ (κ' n)
                Disjoint (Metric.ball (aff k x) (s k * τ n)) (Metric.ball (aff k y) (s k * τ n))) ∧
              Tendsto (fun n => (s (κ (κ' n)) * τ n) / s (κ (κ' n))) atTop (𝓝 0)) ∨
            (T = ∅ ∧ ∃ x ∈ H, ∃ r > 0,
              Metric.closedBall x r ⊆ interior Kwin ∧
              0 < (L : Measure E4) (Metric.ball x r) ∧
              (L : Measure E4) (Metric.closedBall x r) < ENNReal.ofReal δ ∧
              (∀ᶠ n in atTop, 0 < (m (κ n) : Measure E4) (Metric.ball x r) ∧
                (m (κ n) : Measure E4) (Metric.closedBall x r) < ENNReal.ofReal δ)))

end KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorWindowHasItsActualWeakMeasureAndAtoms


namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorWindowHasItsActualWeakMeasureAndAtoms

open private d191_restricted_window_subsequence d191_window_shell_geometry d191_raw_map_univ
  d191_finite_threshold_atoms d191_nonatom_eventual_closed_ball d191_threshold_balls_in_original_coordinates
  d191_empty_atoms_same_positive_window from
    KnotHolonomy.ProofExecution20261113.OriginalPositiveSeparatorWindowsHaveTheirActualMeasureLimitsAndAtoms

theorem the_same_selected_separator_window_has_its_actual_weak_measure_and_atoms :
    ExpectedWholeB2619 := by
  intro μ ι p s E η c H Kwin std norm aff raw hι hs hE hη hMass hWindowPos
  let d := min (c / 2) (c⁻¹ / 4)
  obtain ⟨hH, hK, hStdH, hHI, hd, hSmall⟩ := d191_window_shell_geometry c (Real.exp_pos _)
  have hHsub : H ⊆ Kwin := hHI.trans interior_subset
  have hRawBound (n : ℕ) : raw n univ ≤ ENNReal.ofReal E :=
    (d191_raw_map_univ (μ (ι n)) (p n) (s n)).trans_le (hMass n)
  have hRawPositive (n : ℕ) : ENNReal.ofReal η ≤ raw n H :=
    (hWindowPos n).trans (measure_mono hStdH)
  obtain ⟨m, κ, L, hκ, hM, hL, hSupp, hBound, hPositive⟩ :=
    d191_restricted_window_subsequence raw H Kwin E η hK hH hHsub hE hη hRawBound hRawPositive
  refine ⟨m, κ, L, hκ, hι.comp hκ, hM, hL, hSupp, hBound, hPositive, ?_, ?_⟩
  · intro n B hB hBK
    have hNormAff (x : E4) : norm n (aff n x) = x := by
      change (s n)⁻¹ • (p n + s n • x - p n) = x
      have h : p n + s n • x - p n = s n • x := by abel
      rw [h, inv_smul_smul₀ (hs n).ne']
    have hAffNorm (x : E4) : aff n (norm n x) = x := by
      change p n + s n • ((s n)⁻¹ • (x - p n)) = x
      rw [smul_inv_smul₀ (hs n).ne', add_comm, sub_add_cancel]
    have hPre : norm n ⁻¹' B = aff n '' B := by
      ext x
      constructor
      · intro hx
        exact ⟨norm n x, hx, hAffNorm x⟩
      · rintro ⟨y, hy, rfl⟩
        change norm n (aff n y) ∈ B
        rwa [hNormAff y]
    have hMeas : Measurable (norm n) :=
      (show Continuous (fun z : E4 => (s n)⁻¹ • (z - p n)) from by fun_prop).measurable
    refine ⟨hPre, ?_⟩
    rw [hM n, Measure.restrict_apply hB, Set.inter_eq_left.mpr hBK]
    change (Measure.map (norm n) (μ (ι n))) B = _
    rw [Measure.map_apply hMeas hB, hPre]
  · intro δ hδ
    obtain ⟨T, hT⟩ := d191_finite_threshold_atoms L H δ hδ
    refine ⟨T, hT, d191_nonatom_eventual_closed_ball hL hHI hT, ?_⟩
    by_cases hNE : T.Nonempty
    · left
      refine ⟨hNE, ?_⟩
      exact d191_threshold_balls_in_original_coordinates μ ι κ p s m L
        H Kwin T δ d hι hκ hs hM hL hδ hd hSmall (fun x hx => (hT x).1 hx)
    · right
      have hEmpty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNE
      have hLPositive : 0 < (L : Measure E4) H := (ENNReal.ofReal_pos.mpr hη).trans_le hPositive
      exact ⟨hEmpty, d191_empty_atoms_same_positive_window hL
        (hK.of_isClosed_subset hH hHsub) hHI hLPositive hT hEmpty⟩

end KnotHolonomy.ProofExecution20261113.OriginalSelectedSeparatorWindowHasItsActualWeakMeasureAndAtoms

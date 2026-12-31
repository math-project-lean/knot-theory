import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeFiniteHolonomyDetectorSelection

noncomputable section
open Set Function
open scoped _root_.Topology InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeCountableHolonomyKeepsPhysicalDetection

universe u v

private theorem assembled_row_difference_norm_le
    {k n : ℕ}
    (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (rows : Fin n → EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hEntry : ∀ (x : EuclideanSpace ℝ (Fin k)) (i : Fin n), L x i = rows i x)
    (hRowNorm : ∀ i : Fin n, ‖rows i‖ ≤ δ) :
    ‖L‖ ≤ ((n : ℝ) + 1) * δ := by
  refine ContinuousLinearMap.opNorm_le_bound L (by positivity) ?_
  intro x
  have hNormSq : ‖L x‖ ^ 2 = ∑ i : Fin n, ‖L x i‖ ^ 2 := by
    simpa using EuclideanSpace.norm_sq_eq (L x)
  have hSum : ∑ i : Fin n, ‖L x i‖ ^ 2 ≤ ∑ _i : Fin n, (δ * ‖x‖) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : ‖L x i‖ ≤ δ * ‖x‖ := by
      rw [hEntry x i]
      exact ((rows i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hRowNorm i) (norm_nonneg x))
    nlinarith [norm_nonneg (L x i)]
  have hCard : (∑ _i : Fin n, (δ * ‖x‖) ^ 2) = (n : ℝ) * (δ * ‖x‖) ^ 2 := by
    simp
  have hN : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hScale : (n : ℝ) * (δ * ‖x‖) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (δ * ‖x‖) ^ 2 :=
    mul_le_mul_of_nonneg_right hN (sq_nonneg _)
  have hEq : ((n : ℝ) + 1) ^ 2 * (δ * ‖x‖) ^ 2 = (((n : ℝ) + 1) * δ * ‖x‖) ^ 2 := by ring
  have hSq : ‖L x‖ ^ 2 ≤ (((n : ℝ) + 1) * δ * ‖x‖) ^ 2 := by
    linarith
  have hLhs : 0 ≤ ‖L x‖ := norm_nonneg _
  have hRhs : 0 ≤ ((n : ℝ) + 1) * δ * ‖x‖ := by positivity
  nlinarith

private theorem countable_value_gap
    {Index : Type v} (m : ℕ)
    (countable : ℕ → Index)
    (target : Index → ℝ) (anchor : Index → Fin m → ℝ)
    (γ : ℝ) (hγ : 0 < γ)
    (hGap : ∃ a₀ : Index, ∀ j : Fin m, γ ≤ |target a₀ - anchor a₀ j|)
    (hApproxVal : ∀ (a : Index) (ε : ℝ), 0 < ε → ∃ j : ℕ,
      |target (countable j) - target a| < ε ∧
      ∀ i : Fin m, |anchor (countable j) i - anchor a i| < ε) :
    ∃ j : ℕ, ∀ i : Fin m, γ / 2 ≤ |target (countable j) - anchor (countable j) i| := by
  obtain ⟨a₀, ha₀⟩ := hGap
  obtain ⟨j, hTarget, hAnchor⟩ := hApproxVal a₀ (γ / 4) (by linarith)
  refine ⟨j, ?_⟩
  intro i
  have hSplit :
      target a₀ - anchor a₀ i =
        ((target a₀ - target (countable j)) + (target (countable j) - anchor (countable j) i)) +
          (anchor (countable j) i - anchor a₀ i) := by ring
  have hLe :
      |target a₀ - anchor a₀ i| ≤
        |target a₀ - target (countable j)| + |target (countable j) - anchor (countable j) i| +
          |anchor (countable j) i - anchor a₀ i| := by
    calc
      |target a₀ - anchor a₀ i|
          = |((target a₀ - target (countable j)) +
              (target (countable j) - anchor (countable j) i)) +
              (anchor (countable j) i - anchor a₀ i)| := by rw [hSplit]
      _ ≤ |(target a₀ - target (countable j)) +
            (target (countable j) - anchor (countable j) i)| +
            |anchor (countable j) i - anchor a₀ i| := abs_add_le _ _
      _ ≤ |target a₀ - target (countable j)| +
            |target (countable j) - anchor (countable j) i| +
            |anchor (countable j) i - anchor a₀ i| := by
        linarith [abs_add_le (target a₀ - target (countable j))
          (target (countable j) - anchor (countable j) i)]
  have hT : |target a₀ - target (countable j)| < γ / 4 := by
    simpa [abs_sub_comm] using hTarget
  linarith [ha₀ i, hLe, hT, hAnchor i]

theorem countable_relative_rows_keep_the_same_finite_slice_dual_and_value_gap :
    ∀ (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H]
        (Index : Type v) (k m : ℕ)
        (slice : EuclideanSpace ℝ (Fin k) →L[ℝ] H)
        (read : Index → H →L[ℝ] ℝ)
        (countable : ℕ → Index)
        (target : Index → ℝ) (anchor : Index → Fin m → ℝ)
        (hessian : Index → EuclideanSpace ℝ (Fin k) →L[ℝ]
          (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ))
        (γ : ℝ),
      let E := EuclideanSpace ℝ (Fin k);
      let row := fun a => (read a).comp slice;
      0 < γ →
      (∀ x : E, (∀ a : Index, read a (slice x) = 0) → x = 0) →
      (∃ a₀ : Index, ∀ j : Fin m, γ ≤ |target a₀ - anchor a₀ j|) →
      (∀ (a : Index) (ε : ℝ), 0 < ε → ∃ j : ℕ,
        ‖row (countable j) - row a‖ < ε ∧
        ‖hessian (countable j) - hessian a‖ < ε ∧
        |target (countable j) - target a| < ε ∧
        ∀ i : Fin m, |anchor (countable j) i - anchor a i| < ε) →
      ∀ η : ℝ, 0 < η →
      ∃ (n : ℕ) (old : Fin n → Index) (selected : Fin n → ℕ)
        (A A' : E →L[ℝ] EuclideanSpace ℝ (Fin n))
        (D D' : EuclideanSpace ℝ (Fin n) →L[ℝ] E),
        (∀ x i, A x i = read (old i) (slice x) ∧
          A' x i = read (countable (selected i)) (slice x)) ∧
        (∀ i, ‖row (countable (selected i)) - row (old i)‖ < η ∧
          ‖hessian (countable (selected i)) - hessian (old i)‖ < η) ∧
        D.comp A = ContinuousLinearMap.id ℝ E ∧
        D'.comp A' = ContinuousLinearMap.id ℝ E ∧
        ‖D'‖ ≤ 2 * ‖D‖ ∧
        ∃ j : ℕ, ∀ i : Fin m, γ / 2 ≤ |target (countable j) - anchor (countable j) i| := by
  intro H _ _ Index k m slice read countable target anchor hessian γ E row hγ hSep hGap hApprox η hη
  obtain ⟨n, old, A, D, hA, hDA, _hLower, ε, hεPos, hStable⟩ :=
    OriginalASDRelativeFiniteHolonomyDetectorSelection.actual_separating_holonomy_rows_admit_stable_finite_slice_dual
      H Index k slice read hSep
  let δ : ℝ := min η (ε / (2 * ((n : ℝ) + 1)))
  have hDenPos : 0 < 2 * ((n : ℝ) + 1) := by positivity
  have hδPos : 0 < δ := lt_min hη (div_pos hεPos hDenPos)
  have hδLeη : δ ≤ η := min_le_left _ _
  have hδLeε : δ ≤ ε / (2 * ((n : ℝ) + 1)) := min_le_right _ _
  let selected : Fin n → ℕ := fun i => Classical.choose (hApprox (old i) δ hδPos)
  have hSel (i : Fin n) := Classical.choose_spec (hApprox (old i) δ hδPos)
  let A' : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i : Fin n => row (countable (selected i))))
  have hA' : ∀ x i, A' x i = read (countable (selected i)) (slice x) := fun _ _ => rfl
  have hDiffEntry : ∀ (x : E) (i : Fin n),
      (A' - A) x i = (row (countable (selected i)) - row (old i)) x := by
    intro x i
    change A' x i - A x i = read (countable (selected i)) (slice x) - read (old i) (slice x)
    rw [hA' x i, hA x i]
  have hDiffNormLe : ‖A' - A‖ ≤ ((n : ℝ) + 1) * δ :=
    assembled_row_difference_norm_le (A' - A)
      (fun i => row (countable (selected i)) - row (old i)) δ hδPos.le hDiffEntry
      (fun i => (hSel i).1.le)
  have hScaledLe : ((n : ℝ) + 1) * δ ≤ ε / 2 := by
    have h1 : ((n : ℝ) + 1) * δ ≤ ((n : ℝ) + 1) * (ε / (2 * ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hδLeε (by positivity)
    have hNe : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 1) * (ε / (2 * ((n : ℝ) + 1))) = ε / 2 := by
      field_simp [hNe]
    linarith
  have hClose : ‖A' - A‖ < ε := by linarith
  obtain ⟨D', hD'A', hD'Norm⟩ := hStable A' hClose
  have hValueGap :
      ∃ j : ℕ, ∀ i : Fin m, γ / 2 ≤ |target (countable j) - anchor (countable j) i| :=
    countable_value_gap m countable target anchor γ hγ hGap (fun a e he => by
      obtain ⟨j, _, _, ht, ha⟩ := hApprox a e he
      exact ⟨j, ht, ha⟩)
  refine ⟨n, old, selected, A, A', D, D', ?_, ?_, hDA, hD'A', hD'Norm, hValueGap⟩
  · intro x i
    exact ⟨hA x i, hA' x i⟩
  · intro i
    exact ⟨lt_of_lt_of_le (hSel i).1 hδLeη, lt_of_lt_of_le (hSel i).2.1 hδLeη⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeCountableHolonomyKeepsPhysicalDetection

import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeCountableHolonomyKeepsPhysicalDetection

noncomputable section
open Set Filter Function
open scoped BigOperators

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeFiniteHolonomyPerturbationsSpanTheDifferential

universe u v

private def precompDual
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) :
    (Y →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.comp T
      map_add' := fun f g => by
        apply ContinuousLinearMap.ext
        intro x
        simp
      map_smul' := fun r f => by
        apply ContinuousLinearMap.ext
        intro x
        simp }
    ‖T‖
    (fun f => by
      change ‖f.comp T‖ ≤ ‖T‖ * ‖f‖
      calc
        ‖f.comp T‖ ≤ ‖f‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le f T
        _ = ‖T‖ * ‖f‖ := mul_comm _ _)

private theorem precompDual_norm_le
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) :
    ‖precompDual T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

theorem countable_relative_rows_realize_every_physical_slice_covector :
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
            (D D' : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
            (synthesize : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
            (extend : (E →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)),
            (∀ x i, A x i = read (old i) (slice x) ∧
              A' x i = read (countable (selected i)) (slice x)) ∧
            (∀ i, ‖row (countable (selected i)) - row (old i)‖ < η ∧
              ‖hessian (countable (selected i)) - hessian (old i)‖ < η) ∧
            D.comp A = ContinuousLinearMap.id ℝ E ∧
            D'.comp A' = ContinuousLinearMap.id ℝ E ∧
            ‖D'‖ ≤ 2 * ‖D‖ ∧
            (∀ f z, extend f z = f (D' z)) ∧
            (∀ c x, synthesize c x = c (A' x)) ∧
            (∀ c x, synthesize c x = ∑ i : Fin n,
              c (EuclideanSpace.basisFun (Fin n) ℝ i) * read (countable (selected i)) (slice x)) ∧
            synthesize.comp extend = ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ) ∧
            ‖extend‖ ≤ ‖D'‖ ∧
            (∀ (f : E →L[ℝ] ℝ) (i : Fin n),
              |extend f (EuclideanSpace.basisFun (Fin n) ℝ i)| ≤ 2 * ‖D‖ * ‖f‖) ∧
            ∃ j : ℕ, ∀ i : Fin m, γ / 2 ≤ |target (countable j) - anchor (countable j) i| := by
  intro H _ _ Index k m slice read countable target anchor hessian γ E row hγ hSep hGap hApprox η hη
  obtain ⟨n, old, selected, A, A', D, D', hEntries, hApproxSel, hDA, hD'A', hD'Norm, hValueGap⟩ :=
    OriginalASDRelativeCountableHolonomyKeepsPhysicalDetection.countable_relative_rows_keep_the_same_finite_slice_dual_and_value_gap
      H Index k m slice read countable target anchor hessian γ hγ hSep hGap hApprox η hη
  let synthesize : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := precompDual A'
  let extend : (E →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := precompDual D'
  have hExtendApply : ∀ f z, extend f z = f (D' z) := fun _ _ => rfl
  have hSynthApply : ∀ c x, synthesize c x = c (A' x) := fun _ _ => rfl
  have hSynthSum : ∀ c x, synthesize c x = ∑ i : Fin n,
      c (EuclideanSpace.basisFun (Fin n) ℝ i) * read (countable (selected i)) (slice x) := by
    intro c x
    have hExpand : A' x = ∑ i : Fin n, A' x i • EuclideanSpace.basisFun (Fin n) ℝ i := by
      simpa [EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (A' x)).symm
    calc
      synthesize c x = c (A' x) := rfl
      _ = c (∑ i : Fin n, A' x i • EuclideanSpace.basisFun (Fin n) ℝ i) := congrArg c hExpand
      _ = ∑ i : Fin n, c (A' x i • EuclideanSpace.basisFun (Fin n) ℝ i) := map_sum c _ _
      _ = ∑ i : Fin n, A' x i * c (EuclideanSpace.basisFun (Fin n) ℝ i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
      _ = ∑ i : Fin n,
            c (EuclideanSpace.basisFun (Fin n) ℝ i) * read (countable (selected i)) (slice x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hEntries x i).2, mul_comm]
  have hRightInv : synthesize.comp extend = ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro f
    apply ContinuousLinearMap.ext
    intro x
    change f (D' (A' x)) = f x
    have hId : D' (A' x) = x := DFunLike.congr_fun hD'A' x
    rw [hId]
  have hExtendNorm : ‖extend‖ ≤ ‖D'‖ := precompDual_norm_le D'
  have hCoeffBound : ∀ (f : E →L[ℝ] ℝ) (i : Fin n),
      |extend f (EuclideanSpace.basisFun (Fin n) ℝ i)| ≤ 2 * ‖D‖ * ‖f‖ := by
    intro f i
    have hBasisNorm : ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ = 1 :=
      (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
    calc
      |extend f (EuclideanSpace.basisFun (Fin n) ℝ i)|
          = ‖f (D' (EuclideanSpace.basisFun (Fin n) ℝ i))‖ := by
            rw [Real.norm_eq_abs]
            rfl
      _ ≤ ‖f‖ * ‖D' (EuclideanSpace.basisFun (Fin n) ℝ i)‖ := f.le_opNorm _
      _ ≤ ‖f‖ * (‖D'‖ * ‖EuclideanSpace.basisFun (Fin n) ℝ i‖) :=
          mul_le_mul_of_nonneg_left (D'.le_opNorm _) (norm_nonneg f)
      _ = ‖D'‖ * ‖f‖ := by rw [hBasisNorm, mul_one, mul_comm]
      _ ≤ 2 * ‖D‖ * ‖f‖ := mul_le_mul_of_nonneg_right hD'Norm (norm_nonneg f)
  exact ⟨n, old, selected, A, A', D, D', synthesize, extend, hEntries, hApproxSel, hDA, hD'A',
    hD'Norm, hExtendApply, hSynthApply, hSynthSum, hRightInv, hExtendNorm, hCoeffBound, hValueGap⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeFiniteHolonomyPerturbationsSpanTheDifferential

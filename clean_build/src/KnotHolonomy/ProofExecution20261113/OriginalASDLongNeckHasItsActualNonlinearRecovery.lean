import KnotHolonomy.ProofExecution20261113.OriginalASDLongNeckHasItsActualTwoCapAugmentedInverse
import KnotHolonomy.ProofExecution20261113.GluingNeumannGeneric
import KnotHolonomy.ProofExecution20261113.GluingQuantitativeNonlinearGeneric
import KnotHolonomy.ProofExecution20261113.GluingCorrectedDerivativeInverseGeneric
import Mathlib.Analysis.Calculus.FDeriv.Basic

noncomputable section

open Set Function Filter
open scoped Topology

set_option autoImplicit false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLongNeckHasItsActualNonlinearRecovery

universe u v w

private theorem norm_prod_zero_right
    {Y : Type v} [NormedAddCommGroup Y] (e : Y) :
    ‖(e, (0 : ℝ))‖ = ‖e‖ := by
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg e)]

/-- On the original long-neck carriers `X, Y` and left/right cap operators, binding AGY124's
marker-augmented inverse `(Q, w, R, J)` to the phase-fixed nonlinear map `H : X → Y × ℝ`
yields the unique quantitative zero `x` in `closedBall 0 r`, its Picard limit, Lipschitz residual
stability, the Fréchet derivative defect `‖fderiv ℝ H x - A‖ ≤ 2 * B * ‖x‖`, and the exact
two-sided corrected derivative inverse `K = correctedInverseExpression J (fderiv ℝ H x - A)`. -/
theorem the_same_original_long_neck_has_its_phase_fixed_zero_and_corrected_inverse :
  ∀ (X XL XR : Type u) (Y YL YR : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup XL] [NormedSpace ℝ XL]
    [NormedAddCommGroup XR] [NormedSpace ℝ XR]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup YL] [NormedSpace ℝ YL]
    [NormedAddCommGroup YR] [NormedSpace ℝ YR],
    ∀ (L : X →L[ℝ] Y) (LL : XL →L[ℝ] YL) (LR : XR →L[ℝ] YR)
      (QL : YL →L[ℝ] XL) (QR : YR →L[ℝ] XR)
      (CXl : X →L[ℝ] XL) (CXr : X →L[ℝ] XR)
      (CYl : Y →L[ℝ] YL) (CYr : Y →L[ℝ] YR)
      (RXl : XL →L[ℝ] X) (RXr : XR →L[ℝ] X)
      (RYl : YL →L[ℝ] Y) (RYr : YR →L[ℝ] Y)
      (κ : XR) (phaseR : XR →L[ℝ] ℝ) (ell : X →L[ℝ] ℝ),
      LL.comp QL = ContinuousLinearMap.id ℝ YL →
      QL.comp LL = ContinuousLinearMap.id ℝ XL →
      LR.comp QR = ContinuousLinearMap.id ℝ YR →
      LR κ = 0 → phaseR κ = 1 →
      (∀ x : XR, x = QR (LR x) + phaseR x • κ) →
      RXl.comp CXl + RXr.comp CXr = ContinuousLinearMap.id ℝ X →
      RYl.comp CYl + RYr.comp CYr = ContinuousLinearMap.id ℝ Y →
      let EretL := L.comp RXl - RYl.comp LL
      let EretR := L.comp RXr - RYr.comp LR
      let EcutL := LL.comp CXl - CYl.comp L
      let EcutR := LR.comp CXr - CYr.comp L
      let Qapp := RXl.comp (QL.comp CYl) + RXr.comp (QR.comp CYr)
      let _c := phaseR.comp CXr
      let vT := RXr κ
      let M₀ := ‖RXl‖ * ‖QL‖ * ‖CYl‖ + ‖RXr‖ * ‖QR‖ * ‖CYr‖
      ∀ (eRet eCut d₀ : ℝ), 0 ≤ eRet → 0 ≤ eCut → 0 < d₀ →
        ‖EretL‖ ≤ eRet → ‖EretR‖ ≤ eRet →
        ‖EcutL‖ ≤ eCut → ‖EcutR‖ ≤ eCut →
        let aRet := eRet * (‖QL‖ * ‖CYl‖ + ‖QR‖ * ‖CYr‖)
        let aCut := eCut * (‖RXl‖ * ‖QL‖ + ‖RXr‖ * ‖QR‖)
        aRet ≤ (1 / 2 : ℝ) → aCut < 1 →
        d₀ + ‖ell‖ * (2 * M₀ * eRet * ‖κ‖) ≤ |ell vT| →
        ∀ (H : X → Y × ℝ) (e : Y) (M B r₀ r : ℝ),
          H 0 = (e, 0) →
          0 ≤ M → 0 ≤ B → 0 < r → r < r₀ →
          2 * M * B * r ≤ (1 / 2 : ℝ) → M * ‖e‖ ≤ r / 2 →
          (2 * M₀ * (1 + (‖vT‖ + 2 * M₀ * eRet * ‖κ‖) * ‖ell‖ / d₀) +
            (‖vT‖ + 2 * M₀ * eRet * ‖κ‖) / d₀ ≤ M) →
          let A : X →L[ℝ] Y × ℝ := L.prod ell
          let N : X → Y × ℝ := fun x => H x - (e, 0) - A x
          (∀ x ∈ Metric.closedBall (0 : X) r₀, ∀ y ∈ Metric.closedBall (0 : X) r₀,
            ‖N x - N y‖ ≤ B * (‖x‖ + ‖y‖) * ‖x - y‖) →
          DifferentiableOn ℝ H (Metric.ball 0 r₀) →
          ∃ (hUnit : ‖ContinuousLinearMap.id ℝ Y - L.comp Qapp‖ < 1)
            (Q : Y →L[ℝ] X) (w : X) (R : Y →L[ℝ] X) (J : (Y × ℝ) →L[ℝ] X)
            (x : X) (K : (Y × ℝ) →L[ℝ] X),
            Q = GluingNeumannGeneric.exactRightInverse L Qapp hUnit ∧
            L.comp Q = ContinuousLinearMap.id ℝ Y ∧ ‖Q‖ ≤ 2 * M₀ ∧
            w = vT - Q (L vT) ∧ d₀ ≤ |ell w| ∧
            (∀ a : X, L a = 0 ↔ ∃ q : ℝ, a = q • w) ∧
            (∀ y, R y = Q y - (ell (Q y) / ell w) • w) ∧
            (∀ z : Y × ℝ, J z = R z.1 + (z.2 / ell w) • w) ∧
            (∀ z, A (J z) = z) ∧ (∀ a, J (A a) = a) ∧ ‖J‖ ≤ M ∧
            x ∈ Metric.closedBall (0 : X) r ∧ H x = 0 ∧ ‖x‖ ≤ 2 * M * ‖e‖ ∧
            x = -J ((e, 0) + N x) ∧
            (∀ a ∈ Metric.closedBall (0 : X) r, H a = 0 → a = x) ∧
            (∀ a ∈ Metric.closedBall (0 : X) r, ∀ b ∈ Metric.closedBall (0 : X) r,
              ‖a - b‖ ≤ 2 * M * ‖H a - H b‖) ∧
            Filter.Tendsto (fun n : ℕ =>
              (GluingQuantitativeNonlinearGeneric.correctionMap (e, 0) J N)^[n] (0 : X))
                Filter.atTop (nhds x) ∧
            HasFDerivAt H (fderiv ℝ H x) x ∧
            ‖fderiv ℝ H x - A‖ ≤ 2 * B * ‖x‖ ∧
            (∀ z, fderiv ℝ H x (K z) = z) ∧ (∀ a, K (fderiv ℝ H x a) = a) ∧
            ‖K‖ ≤ 2 * M ∧
            K = GluingCorrectedDerivativeInverseGeneric.correctedInverseExpression J (fderiv ℝ H x - A) := by
  intro X XL XR Y YL YR _ _ _ _ _ _ _ _ _ _ _ _ _ _
    L LL LR QL QR CXl CXr CYl CYr RXl RXr RYl RYr κ phaseR ell
    hLLQL hQLLL hLRQR hLRκ hphaseκ hXRsplit hPartX hPartY
    EretL EretR EcutL EcutR Qapp _c vT M₀
    eRet eCut d₀ heRet heCut hd₀ hEretL hEretR hEcutL hEcutR
    aRet aCut haRet haCut hEllvT
    H e M B r₀ r hH0 hM hB hr hrr0 hslope hsmall hMBound A N hN hDiff
  have h124 :=
    OriginalASDLongNeckHasItsActualTwoCapAugmentedInverse.the_same_original_long_neck_has_its_actual_two_cap_augmented_inverse
      X XL XR Y YL YR L LL LR QL QR CXl CXr CYl CYr RXl RXr RYl RYr κ phaseR ell
      hLLQL hQLLL hLRQR hLRκ hphaseκ hXRsplit hPartX hPartY
      eRet eCut d₀ heRet heCut hd₀ hEretL hEretR hEcutL hEcutR haRet haCut hEllvT
  obtain ⟨hUnit, Q, w, R, J, hQeq, hLQ, hQnorm, hwEq, _hLvT, hwDiff, hd0w,
    hKer, hR, hJ, hAJ_pair, hJA_pair, hJnorm0⟩ := h124.2.2.2.2.2
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hwNorm : ‖w‖ ≤ ‖vT‖ + 2 * M₀ * eRet * ‖κ‖ := by
    calc
      ‖w‖ = ‖(w - vT) + vT‖ := by congr 1; abel
      _ ≤ ‖w - vT‖ + ‖vT‖ := norm_add_le _ _
      _ ≤ 2 * M₀ * eRet * ‖κ‖ + ‖vT‖ := add_le_add hwDiff le_rfl
      _ = ‖vT‖ + 2 * M₀ * eRet * ‖κ‖ := by ring
  have hJnorm : ‖J‖ ≤ M := by
    have hDiv1 : ‖w‖ * ‖ell‖ / d₀ ≤ (‖vT‖ + 2 * M₀ * eRet * ‖κ‖) * ‖ell‖ / d₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwNorm (norm_nonneg ell)) (le_of_lt hd₀)
    have hDiv2 : ‖w‖ / d₀ ≤ (‖vT‖ + 2 * M₀ * eRet * ‖κ‖) / d₀ :=
      div_le_div_of_nonneg_right hwNorm (le_of_lt hd₀)
    have hTerm1 :
        2 * M₀ * (1 + ‖w‖ * ‖ell‖ / d₀) ≤
          2 * M₀ * (1 + (‖vT‖ + 2 * M₀ * eRet * ‖κ‖) * ‖ell‖ / d₀) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hDiv1) (by positivity)
    exact (hJnorm0.trans (add_le_add hTerm1 hDiv2)).trans hMBound
  have hAJ : ∀ z : Y × ℝ, A (J z) = z := hAJ_pair
  have hJA : ∀ a : X, J (A a) = a := hJA_pair
  have hN0 : N 0 = 0 := by
    dsimp [N]
    rw [hH0, map_zero, sub_self, sub_zero]
  have hH_decomp : ∀ a : X, (e, (0 : ℝ)) + A a + N a = H a := by
    intro a
    dsimp [N]
    abel
  have hsmallProd : M * ‖(e, (0 : ℝ))‖ ≤ r / 2 := by
    rw [norm_prod_zero_right]
    exact hsmall
  obtain ⟨x, hxBall, hxFix, hxEq0, hxNorm0, hxUnique0, hxStab0, hxTend⟩ :=
    GluingQuantitativeNonlinearGeneric.quantitativeNonlinearCorrection
      (e, (0 : ℝ)) A J N M B r₀ r hJnorm hB hr hrr0 hAJ hJA hN0 hN hslope hsmallProd
  have hxEq : H x = 0 := by
    rw [← hH_decomp x]
    exact hxEq0
  have hxNorm : ‖x‖ ≤ 2 * M * ‖e‖ := by
    rwa [norm_prod_zero_right] at hxNorm0
  have hxUnique : ∀ a ∈ Metric.closedBall (0 : X) r, H a = 0 → a = x := by
    intro a ha hHa
    exact hxUnique0 a ha (by rw [hH_decomp a]; exact hHa)
  have hxStab : ∀ a ∈ Metric.closedBall (0 : X) r, ∀ b ∈ Metric.closedBall (0 : X) r,
      ‖a - b‖ ≤ 2 * M * ‖H a - H b‖ := by
    intro a ha b hb
    simpa only [hH_decomp] using hxStab0 a ha b hb
  have hxNormLeR : ‖x‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxBall
  have hxOpen : x ∈ Metric.ball (0 : X) r₀ := by
    simpa only [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hxNormLeR hrr0
  have hxBall0 : x ∈ Metric.closedBall (0 : X) r₀ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using le_of_lt (lt_of_le_of_lt hxNormLeR hrr0)
  have hHderiv : HasFDerivAt H (fderiv ℝ H x) x :=
    (hDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hxOpen)).hasFDerivAt
  let D : X →L[ℝ] Y × ℝ := fderiv ℝ H x - A
  have hDnorm : ‖D‖ ≤ 2 * B * ‖x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      apply le_of_forall_pos_le_add
      intro η hη
      let ε : ℝ := η / ‖v‖
      have hε : 0 < ε := div_pos hη hvpos
      have hLittle := hHderiv.isLittleO.bound (half_pos hε)
      obtain ⟨δ, hδ, hδBound⟩ := Metric.eventually_nhds_iff.mp hLittle
      have hGap : 0 < r₀ - ‖x‖ := sub_pos.mpr (lt_of_le_of_lt hxNormLeR hrr0)
      let t : ℝ := min (δ / (2 * ‖v‖)) (min ((r₀ - ‖x‖) / ‖v‖) (ε / (2 * (B + 1) * ‖v‖)))
      have htPos : 0 < t := by
        dsimp [t]
        refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
      have htNormDelta : t * ‖v‖ < δ := by
        have h1 : t ≤ δ / (2 * ‖v‖) := min_le_left _ _
        have h2 : t * (2 * ‖v‖) ≤ δ := (le_div_iff₀ (by positivity)).mp h1
        linarith [mul_pos htPos hvpos]
      have htNormGap : t * ‖v‖ ≤ r₀ - ‖x‖ :=
        (le_div_iff₀ hvpos).mp (le_trans (min_le_right _ _) (min_le_left _ _))
      have htNormEps : B * (t * ‖v‖) ≤ ε / 2 := by
        have h1 : t ≤ ε / (2 * (B + 1) * ‖v‖) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 : t * (2 * (B + 1) * ‖v‖) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
        have h3 : (B + 1) * (t * ‖v‖) ≤ ε / 2 := by linarith
        have h4 : B * (t * ‖v‖) ≤ (B + 1) * (t * ‖v‖) := by
          have : 0 ≤ t * ‖v‖ := mul_nonneg (le_of_lt htPos) (le_of_lt hvpos)
          nlinarith
        exact h4.trans h3
      let y : X := x + t • v
      have hyx : y - x = t • v := by dsimp [y]; abel
      have hNormYX : ‖y - x‖ = t * ‖v‖ := by
        rw [hyx, norm_smul, Real.norm_of_nonneg (le_of_lt htPos)]
      have hyDist : dist y x < δ := by
        rw [dist_eq_norm, hNormYX]
        exact htNormDelta
      have hyNorm : ‖y‖ ≤ ‖x‖ + t * ‖v‖ := by
        calc
          ‖y‖ = ‖x + t • v‖ := rfl
          _ ≤ ‖x‖ + ‖t • v‖ := norm_add_le _ _
          _ = ‖x‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (le_of_lt htPos)]
      have hyBall0 : y ∈ Metric.closedBall (0 : X) r₀ := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          (hyNorm.trans (by linarith : ‖x‖ + t * ‖v‖ ≤ r₀))
      have hRemEq : N y - N x - D (y - x) = H y - H x - fderiv ℝ H x (y - x) := by
        dsimp [N, D]
        simp only [sub_apply, map_sub]
        abel
      have hRemBound : ‖N y - N x - D (y - x)‖ ≤ (ε / 2) * (t * ‖v‖) := by
        rw [hRemEq, ← hNormYX]
        exact hδBound hyDist
      have hNBound : ‖N y - N x‖ ≤ B * (2 * ‖x‖ + t * ‖v‖) * (t * ‖v‖) := by
        have h1 := hN y hyBall0 x hxBall0
        rw [hNormYX] at h1
        have h2 : B * (‖y‖ + ‖x‖) ≤ B * (2 * ‖x‖ + t * ‖v‖) := by
          apply mul_le_mul_of_nonneg_left _ hB
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg (le_of_lt htPos) (le_of_lt hvpos)))
      have hDyx : ‖D (y - x)‖ = t * ‖D v‖ := by
        rw [hyx, map_smul, norm_smul, Real.norm_of_nonneg (le_of_lt htPos)]
      have hCombined : t * ‖D v‖ ≤ t * ((2 * B * ‖x‖) * ‖v‖ + η) := by
        have htri : ‖D (y - x)‖ ≤ ‖N y - N x‖ + ‖N y - N x - D (y - x)‖ := by
          have heq : D (y - x) = (N y - N x) - (N y - N x - D (y - x)) := by abel
          calc
            ‖D (y - x)‖ = ‖(N y - N x) - (N y - N x - D (y - x))‖ := congrArg norm heq
            _ ≤ ‖N y - N x‖ + ‖N y - N x - D (y - x)‖ := norm_sub_le _ _
        have hEpsMul : ε * ‖v‖ = η := div_mul_cancel₀ η (ne_of_gt hvpos)
        calc
          t * ‖D v‖ = ‖D (y - x)‖ := hDyx.symm
          _ ≤ ‖N y - N x‖ + ‖N y - N x - D (y - x)‖ := htri
          _ ≤ B * (2 * ‖x‖ + t * ‖v‖) * (t * ‖v‖) + (ε / 2) * (t * ‖v‖) :=
            add_le_add hNBound hRemBound
          _ = t * ((2 * B * ‖x‖ + B * (t * ‖v‖) + ε / 2) * ‖v‖) := by ring
          _ ≤ t * ((2 * B * ‖x‖ + ε / 2 + ε / 2) * ‖v‖) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt htPos)
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hvpos)
            linarith
          _ = t * ((2 * B * ‖x‖) * ‖v‖ + ε * ‖v‖) := by ring
          _ = t * ((2 * B * ‖x‖) * ‖v‖ + η) := by rw [hEpsMul]
      exact le_of_mul_le_mul_left hCombined htPos
  have hJDhalf : ‖J.comp D‖ ≤ (1 / 2 : ℝ) := by
    calc
      ‖J.comp D‖ ≤ ‖J‖ * ‖D‖ := J.opNorm_comp_le D
      _ ≤ M * (2 * B * ‖x‖) := mul_le_mul hJnorm hDnorm (norm_nonneg D) hM
      _ ≤ M * (2 * B * r) := by
        apply mul_le_mul_of_nonneg_left _ hM
        exact mul_le_mul_of_nonneg_left hxNormLeR (by positivity)
      _ = 2 * M * B * r := by ring
      _ ≤ (1 / 2 : ℝ) := hslope
  have hJDsmall : ‖J.comp D‖ < 1 := lt_of_le_of_lt hJDhalf (by norm_num)
  have hJDunit : ‖-(J.comp D)‖ < 1 := by simpa only [norm_neg] using hJDsmall
  obtain ⟨K, hKR, hKL, hKnorm0, hKeq0⟩ :=
    GluingCorrectedDerivativeInverseGeneric.gl_corrected_derivative_inverse
      A J D hAJ hJA hJDsmall hJDunit
  have hAD : A + D = fderiv ℝ H x := by dsimp [D]; abel
  have hKR' : ∀ z : Y × ℝ, fderiv ℝ H x (K z) = z := by
    intro z
    rw [← hAD]
    exact hKR z
  have hKL' : ∀ a : X, K (fderiv ℝ H x a) = a := by
    intro a
    rw [← hAD]
    exact hKL a
  have hKnorm : ‖K‖ ≤ 2 * M := by
    have hDenom : (1 / 2 : ℝ) ≤ 1 - ‖J.comp D‖ := by linarith
    have hDiv : ‖J‖ / (1 - ‖J.comp D‖) ≤ M / (1 / 2 : ℝ) :=
      div_le_div₀ hM hJnorm (by norm_num) hDenom
    calc
      ‖K‖ ≤ ‖J‖ / (1 - ‖J.comp D‖) := hKnorm0
      _ ≤ M / (1 / 2 : ℝ) := hDiv
      _ = 2 * M := by ring
  have hKeq : K = GluingCorrectedDerivativeInverseGeneric.correctedInverseExpression J D := by
    rw [GluingCorrectedDerivativeInverseGeneric.correctedInverseExpression_eq J D hJDunit]
    exact hKeq0
  exact ⟨hUnit, Q, w, R, J, x, K,
    hQeq, hLQ, hQnorm, hwEq, hd0w, hKer, hR, hJ, hAJ, hJA, hJnorm,
    hxBall, hxEq, hxNorm, hxFix, hxUnique, hxStab, hxTend,
    hHderiv, hDnorm, hKR', hKL', hKnorm, hKeq⟩

/-- Direct two-sided right-cap augmentation, exponential residual decay on both cut caps via
`capApproximationExponentialEstimate`, combined re-spliced distance estimate, and large-neck
entry into the fixed unique zero ball recovering the actual original orbit. -/
theorem the_same_original_cut_caps_recover_the_actual_long_neck_orbit :
  ∀ (X XL XR : Type u) (Y YL YR : Type v) (OriginalOrbits : Type w)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup XL] [NormedSpace ℝ XL] [CompleteSpace XL]
    [NormedAddCommGroup XR] [NormedSpace ℝ XR] [CompleteSpace XR]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup YL] [NormedSpace ℝ YL] [CompleteSpace YL]
    [NormedAddCommGroup YR] [NormedSpace ℝ YR] [CompleteSpace YR],
    ∀ (LL : XL →L[ℝ] YL) (LR : XR →L[ℝ] YR)
      (QL : YL →L[ℝ] XL) (QR : YR →L[ℝ] XR)
      (phaseR : XR →L[ℝ] ℝ) (κ : XR),
      LL.comp QL = ContinuousLinearMap.id ℝ YL →
      QL.comp LL = ContinuousLinearMap.id ℝ XL →
      LR.comp QR = ContinuousLinearMap.id ℝ YR →
      LR κ = 0 → phaseR κ = 1 →
      (∀ a : XR, a = QR (LR a) + phaseR a • κ) →
      let AR : XR →L[ℝ] YR × ℝ := LR.prod phaseR
      let JR : (YR × ℝ) →L[ℝ] XR :=
        QR.comp (ContinuousLinearMap.fst ℝ YR ℝ) +
          (ContinuousLinearMap.snd ℝ YR ℝ).smulRight κ
      ∀ (HL : XL → YL) (HR : XR → YR × ℝ),
        HL 0 = 0 → HR 0 = 0 →
        let NL := fun a : XL => HL a - LL a
        let NR := fun a : XR => HR a - AR a
        ∀ (ML MR BL BR rL₀ rR₀ rL rR CL CR s γ T₀ : ℝ),
          ‖QL‖ ≤ ML → ‖JR‖ ≤ MR →
          0 ≤ BL → 0 ≤ BR →
          0 < rL → rL < rL₀ → 0 < rR → rR < rR₀ →
          0 ≤ CL → 0 ≤ CR → 0 < s → s < γ →
          2 * ML * BL * rL ≤ (1 / 2 : ℝ) →
          2 * MR * BR * rR ≤ (1 / 2 : ℝ) →
          (∀ a ∈ Metric.closedBall (0 : XL) rL₀, ∀ b ∈ Metric.closedBall (0 : XL) rL₀,
            ‖NL a - NL b‖ ≤ BL * (‖a‖ + ‖b‖) * ‖a - b‖) →
          (∀ a ∈ Metric.closedBall (0 : XR) rR₀, ∀ b ∈ Metric.closedBall (0 : XR) rR₀,
            ‖NR a - NR b‖ ≤ BR * (‖a‖ + ‖b‖) * ‖a - b‖) →
          ∀ (cutL : ℝ → XL) (cutR : ℝ → XR),
            (∀ T ≥ T₀, cutL T ∈ Metric.closedBall (0 : XL) rL ∧
              cutR T ∈ Metric.closedBall (0 : XR) rR) →
            (∀ T ≥ T₀, ‖HL (cutL T)‖ ≤ CL * Real.exp (-s * T) ∧
              ‖HR (cutR T)‖ ≤ CR * Real.exp (-s * T)) →
            ∀ (RXl : ℝ → XL →L[ℝ] X) (RXr : ℝ → XR →L[ℝ] X)
              (d err : ℝ → X) (bL bR CE r : ℝ),
              (∀ T ≥ T₀, ‖RXl T‖ ≤ bL ∧ ‖RXr T‖ ≤ bR) →
              (∀ T ≥ T₀, d T = RXl T (cutL T) + RXr T (cutR T) + err T ∧
                ‖err T‖ ≤ CE * Real.exp (-s * T)) →
              0 < r →
              ∀ (H : ℝ → X → Y × ℝ) (glued : ℝ → X) (toOrbit : ℝ → X → OriginalOrbits)
                (sourceOrbit : ℝ → OriginalOrbits),
                (∀ T ≥ T₀, H T (d T) = 0 ∧ toOrbit T (d T) = sourceOrbit T) →
                (∀ T ≥ T₀, ∀ a ∈ Metric.closedBall (0 : X) r, H T a = 0 → a = glued T) →
                let C := bL * (2 * ML * CL) + bR * (2 * MR * CR) + CE
                (∀ y, AR (JR y) = y) ∧ (∀ a, JR (AR a) = a) ∧
                (∀ T ≥ T₀, ‖cutL T‖ ≤ (2 * ML * CL) * Real.exp (-s * T) ∧
                  ‖cutR T‖ ≤ (2 * MR * CR) * Real.exp (-s * T) ∧
                  ‖d T‖ ≤ C * Real.exp (-s * T)) ∧
                ∃ T₁ ≥ T₀, ∀ T ≥ T₁,
                  d T ∈ Metric.closedBall (0 : X) r ∧ d T = glued T ∧
                  sourceOrbit T = toOrbit T (glued T) := by
  intro X XL XR Y YL YR OriginalOrbits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    LL LR QL QR phaseR κ hLLQL hQLLL hLRQR hLRκ hphaseκ hXRsplit AR JR
    HL HR hHL0 hHR0 NL NR
    ML MR BL BR rL₀ rR₀ rL rR CL CR s γ T₀
    hQL hJR hBL hBR hrL hrL0 hrR hrR0 hCL hCR hs hsγ hslopeL hslopeR hNL hNR
    cutL cutR hcutBall hcutRes RXl RXr d err bL bR CE r hRXnorm hdDecomp hr
    H glued toOrbit sourceOrbit hHd hUnique C
  have hPhaseQR : ∀ y : YR, phaseR (QR y) = 0 := by
    intro y
    have hsplit := hXRsplit (QR y)
    have hLRQRy : LR (QR y) = y := DFunLike.congr_fun hLRQR y
    rw [hLRQRy] at hsplit
    have hsmul0 : phaseR (QR y) • κ = 0 := by
      have h := congrArg (fun v : XR => v - QR y) hsplit.symm
      simpa only [add_sub_cancel_left, sub_self] using h
    have hph := congrArg phaseR hsmul0
    simpa only [map_smul, smul_eq_mul, hphaseκ, mul_one, map_zero] using hph
  have hARJR : ∀ y : YR × ℝ, AR (JR y) = y := by
    intro y
    have hLRQRy : LR (QR y.1) = y.1 := DFunLike.congr_fun hLRQR y.1
    apply Prod.ext
    · change LR (QR y.1 + y.2 • κ) = y.1
      rw [map_add, map_smul, hLRQRy, hLRκ, smul_zero, add_zero]
    · change phaseR (QR y.1 + y.2 • κ) = y.2
      rw [map_add, map_smul, smul_eq_mul, hPhaseQR y.1, hphaseκ, zero_add, mul_one]
  have hJRAR : ∀ a : XR, JR (AR a) = a := by
    intro a
    change QR (LR a) + phaseR a • κ = a
    exact (hXRsplit a).symm
  have hLLQL' : ∀ y : YL, LL (QL y) = y := fun y => DFunLike.congr_fun hLLQL y
  have hQLLL' : ∀ a : XL, QL (LL a) = a := fun a => DFunLike.congr_fun hQLLL a
  have hNL0 : NL 0 = 0 := by dsimp [NL]; rw [hHL0, map_zero, sub_self]
  have hNR0 : NR 0 = 0 := by dsimp [NR]; rw [hHR0, map_zero, sub_self]
  have hCutLBound : ∀ T ≥ T₀, ‖cutL T‖ ≤ (2 * ML * CL) * Real.exp (-s * T) :=
    (GluingQuantitativeNonlinearGeneric.capApproximationExponentialEstimate
      LL QL NL ML BL rL₀ rL CL s γ T₀
      hQL hBL hrL hrL0 hLLQL' hQLLL' hNL0 hNL hslopeL hCL ⟨hs, hsγ⟩
      cutL (fun T hT => (hcutBall T hT).1)
      (fun T hT => by
        have heq : LL (cutL T) + NL (cutL T) = HL (cutL T) := by dsimp [NL]; abel
        rw [heq]
        exact (hcutRes T hT).1)).1
  have hCutRBound : ∀ T ≥ T₀, ‖cutR T‖ ≤ (2 * MR * CR) * Real.exp (-s * T) :=
    (GluingQuantitativeNonlinearGeneric.capApproximationExponentialEstimate
      AR JR NR MR BR rR₀ rR CR s γ T₀
      hJR hBR hrR hrR0 hARJR hJRAR hNR0 hNR hslopeR hCR ⟨hs, hsγ⟩
      cutR (fun T hT => (hcutBall T hT).2)
      (fun T hT => by
        have heq : AR (cutR T) + NR (cutR T) = HR (cutR T) := by dsimp [NR]; abel
        rw [heq]
        exact (hcutRes T hT).2)).1
  have hML : 0 ≤ ML := le_trans (norm_nonneg QL) hQL
  have hMR : 0 ≤ MR := le_trans (norm_nonneg JR) hJR
  have hbL : 0 ≤ bL := le_trans (norm_nonneg (RXl T₀)) (hRXnorm T₀ le_rfl).1
  have hbR : 0 ≤ bR := le_trans (norm_nonneg (RXr T₀)) (hRXnorm T₀ le_rfl).2
  have hCE : 0 ≤ CE :=
    nonneg_of_mul_nonneg_left (le_trans (norm_nonneg (err T₀)) (hdDecomp T₀ le_rfl).2) (Real.exp_pos _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdBound : ∀ T ≥ T₀, ‖d T‖ ≤ C * Real.exp (-s * T) := by
    intro T hT
    have hRXlT := (hRXnorm T hT).1
    have hRXrT := (hRXnorm T hT).2
    obtain ⟨hdEq, herrT⟩ := hdDecomp T hT
    have hTermL : ‖RXl T (cutL T)‖ ≤ bL * ((2 * ML * CL) * Real.exp (-s * T)) :=
      ((RXl T).le_opNorm (cutL T)).trans
        (mul_le_mul hRXlT (hCutLBound T hT) (norm_nonneg _) hbL)
    have hTermR : ‖RXr T (cutR T)‖ ≤ bR * ((2 * MR * CR) * Real.exp (-s * T)) :=
      ((RXr T).le_opNorm (cutR T)).trans
        (mul_le_mul hRXrT (hCutRBound T hT) (norm_nonneg _) hbR)
    calc
      ‖d T‖ = ‖RXl T (cutL T) + RXr T (cutR T) + err T‖ := congrArg norm hdEq
      _ ≤ ‖RXl T (cutL T) + RXr T (cutR T)‖ + ‖err T‖ := norm_add_le _ _
      _ ≤ (‖RXl T (cutL T)‖ + ‖RXr T (cutR T)‖) + ‖err T‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (bL * ((2 * ML * CL) * Real.exp (-s * T)) +
            bR * ((2 * MR * CR) * Real.exp (-s * T))) + CE * Real.exp (-s * T) :=
        add_le_add (add_le_add hTermL hTermR) herrT
      _ = C * Real.exp (-s * T) := by dsimp [C]; ring
  refine ⟨hARJR, hJRAR, fun T hT => ⟨hCutLBound T hT, hCutRBound T hT, hdBound T hT⟩, ?_⟩
  let T₁ : ℝ := max T₀ ((C / r) / s)
  refine ⟨T₁, le_max_left _ _, ?_⟩
  intro T hT
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hTs : (C / r) / s ≤ T := le_trans (le_max_right _ _) hT
  have hCr : C / r ≤ s * T := by
    have h := (div_le_iff₀ hs).mp hTs
    linarith
  have hExpGe : C / r ≤ Real.exp (s * T) := by
    calc
      C / r ≤ s * T := hCr
      _ ≤ s * T + 1 := by linarith
      _ ≤ Real.exp (s * T) := Real.add_one_le_exp (s * T)
  have hCLe : C ≤ r * Real.exp (s * T) := by
    have h := (div_le_iff₀ hr).mp hExpGe
    linarith
  have hdNormLeR : ‖d T‖ ≤ r := by
    calc
      ‖d T‖ ≤ C * Real.exp (-s * T) := hdBound T hT₀
      _ ≤ (r * Real.exp (s * T)) * Real.exp (-s * T) :=
        mul_le_mul_of_nonneg_right hCLe (le_of_lt (Real.exp_pos _))
      _ = r * (Real.exp (s * T) * Real.exp (-(s * T))) := by rw [neg_mul]; ring
      _ = r * Real.exp (s * T + -(s * T)) := by rw [← Real.exp_add]
      _ = r := by rw [add_neg_cancel, Real.exp_zero, mul_one]
  have hdBall : d T ∈ Metric.closedBall (0 : X) r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hdNormLeR
  have hdEqGlued : d T = glued T := hUnique T hT₀ (d T) hdBall (hHd T hT₀).1
  have hOrbit : sourceOrbit T = toOrbit T (glued T) := by
    rw [← hdEqGlued]
    exact (hHd T hT₀).2.symm
  exact ⟨hdBall, hdEqGlued, hOrbit⟩

/-- In fixed Banach coordinates on `U = Set.Ioi T₀`, uniform contraction of the phase-fixed
correction maps `Φ T` on the common ball `closedBall 0 r` together with pointwise parameter
continuity of `T ↦ Φ T a` yields the unique zero curve `x : ℝ → X`, the quantitative fixed-point
comparison `‖x T - x T'‖ ≤ 2 * ‖Φ T (x T') - Φ T' (x T')‖`, and continuity `ContinuousOn x U`. -/
theorem the_same_original_phase_fixed_zeros_are_continuous_in_fixed_coordinates :
  ∀ (X : Type u) (Y : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    ∀ (H : ℝ → X → Y × ℝ) (A : ℝ → X →L[ℝ] Y × ℝ) (J : ℝ → (Y × ℝ) →L[ℝ] X)
      (e : ℝ → Y) (M B r₀ r T₀ : ℝ),
      0 ≤ M → 0 ≤ B → 0 < r → r < r₀ → 2 * M * B * r ≤ (1 / 2 : ℝ) →
      let U := Set.Ioi T₀
      let N := fun T x => H T x - (e T, 0) - A T x
      let Φ := fun T => GluingQuantitativeNonlinearGeneric.correctionMap (e T, 0) (J T) (N T)
      (∀ T ∈ U, H T 0 = (e T, 0) ∧ ‖J T‖ ≤ M ∧ M * ‖e T‖ ≤ r / 2 ∧
        (∀ z, A T (J T z) = z) ∧ (∀ x, J T (A T x) = x)) →
      (∀ T ∈ U, ∀ a ∈ Metric.closedBall (0 : X) r₀,
        ∀ b ∈ Metric.closedBall (0 : X) r₀,
          ‖N T a - N T b‖ ≤ B * (‖a‖ + ‖b‖) * ‖a - b‖) →
      (∀ a ∈ Metric.closedBall (0 : X) r, ContinuousOn (fun T => Φ T a) U) →
      ∃ x : ℝ → X, ContinuousOn x U ∧
        (∀ T ∈ U, x T ∈ Metric.closedBall (0 : X) r ∧ H T (x T) = 0 ∧
          ‖x T‖ ≤ 2 * M * ‖e T‖ ∧
          (∀ a ∈ Metric.closedBall (0 : X) r, H T a = 0 → a = x T)) ∧
        ∀ T ∈ U, ∀ T' ∈ U,
          ‖x T - x T'‖ ≤ 2 * ‖Φ T (x T') - Φ T' (x T')‖ := by
  intro X Y _ _ _ _ _ _ H A J e M B r₀ r T₀
    hM hB hr hrr0 hslope U N Φ hLin hN hCont
  have hH_decomp : ∀ (T : ℝ) (a : X), (e T, (0 : ℝ)) + A T a + N T a = H T a := by
    intro T a
    dsimp [N]
    abel
  have hEx : ∀ T ∈ U,
      ∃ u ∈ Metric.closedBall (0 : X) r,
        u = Φ T u ∧ H T u = 0 ∧ ‖u‖ ≤ 2 * M * ‖e T‖ ∧
        (∀ a ∈ Metric.closedBall (0 : X) r, H T a = 0 → a = u) := by
    intro T hT
    obtain ⟨hH0, hJT, hsmall, hAJ, hJA⟩ := hLin T hT
    have hN0 : N T 0 = 0 := by
      dsimp [N]
      rw [hH0, map_zero, sub_self, sub_zero]
    have hsmallProd : M * ‖(e T, (0 : ℝ))‖ ≤ r / 2 := by
      rw [norm_prod_zero_right]
      exact hsmall
    obtain ⟨u, huBall, huFix, huEq0, huNorm0, huUnique0, _, _⟩ :=
      GluingQuantitativeNonlinearGeneric.quantitativeNonlinearCorrection
        (e T, (0 : ℝ)) (A T) (J T) (N T) M B r₀ r
        hJT hB hr hrr0 hAJ hJA hN0 (hN T hT) hslope hsmallProd
    refine ⟨u, huBall, huFix, ?_, ?_, ?_⟩
    · rw [← hH_decomp T u]
      exact huEq0
    · rwa [norm_prod_zero_right] at huNorm0
    · intro a ha hHa
      exact huUnique0 a ha (by rw [hH_decomp T a]; exact hHa)
  let x : ℝ → X := fun T => if hT : T ∈ U then Classical.choose (hEx T hT) else 0
  have hxProps : ∀ T ∈ U,
      x T ∈ Metric.closedBall (0 : X) r ∧ x T = Φ T (x T) ∧ H T (x T) = 0 ∧
      ‖x T‖ ≤ 2 * M * ‖e T‖ ∧
      (∀ a ∈ Metric.closedBall (0 : X) r, H T a = 0 → a = x T) := by
    intro T hT
    have hxEq : x T = Classical.choose (hEx T hT) := by
      dsimp [x]
      split_ifs
      rfl
    rw [hxEq]
    exact Classical.choose_spec (hEx T hT)
  have hΦlip : ∀ T ∈ U, ∀ a ∈ Metric.closedBall (0 : X) r, ∀ b ∈ Metric.closedBall (0 : X) r,
      ‖Φ T a - Φ T b‖ ≤ (1 / 2 : ℝ) * ‖a - b‖ := by
    intro T hT a ha b hb
    have hJT : ‖J T‖ ≤ M := (hLin T hT).2.1
    have hanorm : ‖a‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
    have hbnorm : ‖b‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hb
    have ha0 : a ∈ Metric.closedBall (0 : X) r₀ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hanorm.trans (le_of_lt hrr0)
    have hb0 : b ∈ Metric.closedBall (0 : X) r₀ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hbnorm.trans (le_of_lt hrr0)
    have hdiff : Φ T a - Φ T b = -J T (N T a - N T b) := by
      dsimp [Φ, GluingQuantitativeNonlinearGeneric.correctionMap]
      simp only [map_sub, map_add]
      abel
    rw [hdiff, norm_neg]
    have hNab := hN T hT a ha0 b hb0
    have hcoef : M * (B * (‖a‖ + ‖b‖)) ≤ (1 / 2 : ℝ) := by
      have h1 : B * (‖a‖ + ‖b‖) ≤ B * (2 * r) := by nlinarith
      calc
        M * (B * (‖a‖ + ‖b‖)) ≤ M * (B * (2 * r)) := mul_le_mul_of_nonneg_left h1 hM
        _ = 2 * M * B * r := by ring
        _ ≤ (1 / 2 : ℝ) := hslope
    calc
      ‖J T (N T a - N T b)‖ ≤ ‖J T‖ * ‖N T a - N T b‖ := (J T).le_opNorm _
      _ ≤ M * ‖N T a - N T b‖ := mul_le_mul_of_nonneg_right hJT (norm_nonneg _)
      _ ≤ M * (B * (‖a‖ + ‖b‖) * ‖a - b‖) := mul_le_mul_of_nonneg_left hNab hM
      _ = M * (B * (‖a‖ + ‖b‖)) * ‖a - b‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖a - b‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  have hComp : ∀ T ∈ U, ∀ T' ∈ U, ‖x T - x T'‖ ≤ 2 * ‖Φ T (x T') - Φ T' (x T')‖ := by
    intro T hT T' hT'
    have hFixT : x T = Φ T (x T) := (hxProps T hT).2.1
    have hFixT' : x T' = Φ T' (x T') := (hxProps T' hT').2.1
    have hsub : x T - x T' = (Φ T (x T) - Φ T (x T')) + (Φ T (x T') - Φ T' (x T')) := by
      conv_lhs => rw [hFixT, hFixT']
      abel
    have htri : ‖x T - x T'‖ ≤ ‖Φ T (x T) - Φ T (x T')‖ + ‖Φ T (x T') - Φ T' (x T')‖ := by
      rw [hsub]
      exact norm_add_le _ _
    have hlip := hΦlip T hT (x T) (hxProps T hT).1 (x T') (hxProps T' hT').1
    linarith
  have hContX : ContinuousOn x U := by
    intro T' hT'
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.continuousWithinAt_iff.mp (hCont (x T') (hxProps T' hT').1 T' hT') (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, ?_⟩
    intro T hT hdist
    have h1 : ‖Φ T (x T') - Φ T' (x T')‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hclose hT hdist
    have h2 : ‖x T - x T'‖ ≤ 2 * ‖Φ T (x T') - Φ T' (x T')‖ := hComp T hT T' hT'
    rw [dist_eq_norm]
    linarith
  exact ⟨x, hContX, fun T hT =>
    ⟨(hxProps T hT).1, (hxProps T hT).2.2.1, (hxProps T hT).2.2.2.1, (hxProps T hT).2.2.2.2⟩,
    hComp⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDLongNeckHasItsActualNonlinearRecovery

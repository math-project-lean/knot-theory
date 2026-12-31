import KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl

noncomputable section
open Set Matrix
open scoped Matrix BigOperators MatrixOrder Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit
open KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (nativePairRead positiveProjectedPair)
open KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
  (metricTwoSquare)

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound

open private pairSign raisedWeight distribute_raised_coefficients from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
open private raisedRow coordinateHodge coordinateHodge_change wedgeCoeff unitVec mulVec_unitVec
  inverse_sqrt_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private inverse_sqrt_is_a_positive_metric_frame raw_metric_square_reads_the_same_six_coefficients from
  KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit

/-- The six original signed coordinates are 01, 02, 03, 23, 31, 12 in that order. -/
def expandNativeOrderedPairs (z : Fin 6 → V) : Row :=
  ![![0, z 0, z 1, z 2],
    ![-z 0, 0, z 5, -z 4],
    ![-z 1, -z 5, 0, z 3],
    ![-z 2, z 4, -z 3, 0]]

private theorem expand_signs (z : Fin 6 → V) (i j : Fin 4) :
    expandNativeOrderedPairs z i j = ∑ p : Fin 6, pairSign i j p • z p := by
  fin_cases i <;> fin_cases j <;>
    norm_num [expandNativeOrderedPairs, Fin.sum_univ_six, pairSign, pairFirst, pairSecond,
      zero_smul, one_smul, neg_smul]

private theorem expand_skew (z : Fin 6 → V) (i j : Fin 4) :
    expandNativeOrderedPairs z j i = -expandNativeOrderedPairs z i j := by
  fin_cases i <;> fin_cases j <;> simp [expandNativeOrderedPairs]

private theorem form_diag_zero (F : Row) (hF : ∀ i j, F j i = -F i j) (i : Fin 4) :
    F i i = 0 := by
  have hDouble : (2 : ℝ) • F i i = 0 := by
    rw [two_smul]
    exact (congrArg (fun z : V => F i i + z) (hF i i)).trans (add_neg_cancel _)
  rcases smul_eq_zero.mp hDouble with h | h
  · norm_num at h
  · exact h

private theorem expand_native_skew (F : Row) (hF : ∀ i j, F j i = -F i j) :
    expandNativeOrderedPairs (nativePairRead F) = F := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [expandNativeOrderedPairs, nativePairRead, pairFirst, pairSecond]
  all_goals first
    | exact (form_diag_zero F hF _).symm
    | exact (hF _ _).symm

private theorem expand_native_add_half (z w : Fin 6 → V) (i j : Fin 4) :
    expandNativeOrderedPairs (fun p => (1/2 : ℝ) • (z p + w p)) i j =
      (1/2 : ℝ) • (expandNativeOrderedPairs z i j + expandNativeOrderedPairs w i j) := by
  fin_cases i <;> fin_cases j <;> simp [expandNativeOrderedPairs, smul_add, add_comm]

private theorem contracted_pairSign (x y : Fin 4 → ℝ) (p : Fin 6) :
    (∑ i : Fin 4, ∑ j : Fin 4, x i * y j * pairSign i j p) = wedgeCoeff x y p := by
  fin_cases p <;>
    norm_num [Fin.sum_univ_four, pairSign, pairFirst, pairSecond, wedgeCoeff] <;> ring

private theorem eval_expanded (z : Fin 6 → V) (x y : Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, (x i*y j) • expandNativeOrderedPairs z i j) =
      ∑ p : Fin 6, wedgeCoeff x y p • z p := by
  let T (i j : Fin 4) (p : Fin 6) : V := (x i*y j*pairSign i j p) • z p
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 6, T i j p := by
      simp only [expand_signs, Finset.smul_sum, smul_smul, T]
    _ = ∑ p : Fin 6, ∑ i : Fin 4, ∑ j : Fin 4, T i j p := by
      calc
        _ = ∑ i : Fin 4, ∑ p : Fin 6, ∑ j : Fin 4, T i j p :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [T, ← Finset.sum_smul, contracted_pairSign]

private def originalCoordinateStar (G : Mat4) (F : Row) (p : Fin 6) : V :=
  ∑ q : Fin 6, physicalHodgeCoefficient G p q • nativePairRead F q

private theorem originalCoordinateStar_eq_raised (G : Mat4) (F : Row)
    (hF : ∀ i j, F j i = -F i j) (p : Fin 6) :
    originalCoordinateStar G F p = Real.sqrt G.det •
      raisedRow G⁻¹ F (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) := by
  have h := distribute_raised_coefficients (Real.sqrt G.det) (raisedWeight G p) (nativePairRead F)
  change originalCoordinateStar G F p =
      Real.sqrt G.det • ∑ i : Fin 4, ∑ j : Fin 4, raisedWeight G p i j • F i j
  calc
    originalCoordinateStar G F p =
        Real.sqrt G.det • (∑ i : Fin 4, ∑ j : Fin 4, raisedWeight G p i j •
          expandNativeOrderedPairs (nativePairRead F) i j) := by
      simpa only [expand_signs, originalCoordinateStar, physicalHodgeCoefficient] using h.symm
    _ = _ := by rw [expand_native_skew F hF]

private theorem pullback_actual_coordinate_star (G : Mat4) (hG : G.PosDef) (F : Row)
    (hF : ∀ i j, F j i = -F i j) (p : Fin 6) :
    let Q := (CFC.sqrt G)⁻¹
    originalHodgeSlots (metricFrameCurvatureRow Q
      (expandNativeOrderedPairs (originalCoordinateStar G F))) p =
      originalHodgeSlots (metricFrameCurvatureRow Q F) (complementaryPair p) := by
  intro Q
  let i := pairFirst p
  let j := pairSecond p
  have hPick (q : Fin 6) :
      wedgeCoeff (unitVec i) (unitVec j) q = if q = p then (1 : ℝ) else 0 := by
    dsimp [i,j]
    fin_cases p <;> fin_cases q <;>
      norm_num [wedgeCoeff, unitVec, pairFirst, pairSecond]
  have hC := coordinateHodge_change Q F hF (unitVec i) (unitVec j)
  have hInv : G⁻¹ = Q * Qᵀ := (inverse_sqrt_gram G hG).1
  have hVol : Real.sqrt G.det * Q.det = 1 := (inverse_sqrt_gram G hG).2
  rw [← hInv, mulVec_unitVec, mulVec_unitVec] at hC
  have hBase : coordinateHodge Qᵀ F (unitVec i) (unitVec j) =
      originalHodgeSlots (metricFrameCurvatureRow Q F) (complementaryPair p) := by
    simp only [coordinateHodge, hPick, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] <;> rfl
  change (∑ a : Fin 4, ∑ b : Fin 4, (Q a i * Q b j) •
      expandNativeOrderedPairs (originalCoordinateStar G F) a b) = _
  rw [eval_expanded]
  simp only [originalCoordinateStar_eq_raised G F hF, smul_comm _ (Real.sqrt G.det),
    ← Finset.smul_sum]
  change Real.sqrt G.det • coordinateHodge G⁻¹ F (fun a => Q a i) (fun b => Q b j) = _
  rw [hC, hBase, smul_smul, hVol, one_smul]

/-- The coordinate projector appearing literally in B2150 and the metric-coframe
projector in B2848 agree as genuine Hodge reads of the same skew two-form. -/
def ExpectedOriginalB2858CoframeComparison : Prop :=
  ∀ (G : Mat4) (F : Row), G.PosDef → (∀ i j, F j i = -F i j) →
    let Q := (CFC.sqrt G)⁻¹
    let PF := expandNativeOrderedPairs (positiveProjectedPair G (nativePairRead F))
    (∀ p, actualMetricPlusProjection Q F p =
      originalHodgeSlots (metricFrameCurvatureRow Q PF) p) ∧
    actualMetricFrameWeightedPlusDensity G Q F = Real.sqrt G.det * metricTwoSquare G⁻¹ PF

theorem the_same_b2150_projected_rows_read_the_b2848_coframe :
    ExpectedOriginalB2858CoframeComparison := by
  intro G F hG hF Q PF
  have hStar := pullback_actual_coordinate_star G hG F hF
  have hEq (k l : Fin 4) :
      metricFrameCurvatureRow Q PF k l =
        (1/2 : ℝ) • (metricFrameCurvatureRow Q F k l +
          metricFrameCurvatureRow Q (expandNativeOrderedPairs (originalCoordinateStar G F)) k l) := by
    unfold metricFrameCurvatureRow
    change (∑ i : Fin 4, ∑ j : Fin 4, (Q i k * Q j l) •
      expandNativeOrderedPairs (fun p => (1/2 : ℝ) • (nativePairRead F p +
        originalCoordinateStar G F p)) i j) = _
    simp_rw [expand_native_add_half, expand_native_skew F hF]
    simp only [smul_comm _ (1/2 : ℝ), smul_add, Finset.smul_sum, Finset.sum_add_distrib]
  have hh (p : Fin 6) :
      actualMetricPlusProjection Q F p = originalHodgeSlots (metricFrameCurvatureRow Q PF) p := by
    change _ = metricFrameCurvatureRow Q PF (pairFirst p) (pairSecond p)
    rw [hEq]
    change _ = (1/2 : ℝ) • (originalHodgeSlots (metricFrameCurvatureRow Q F) p +
      originalHodgeSlots (metricFrameCurvatureRow Q (expandNativeOrderedPairs
        (originalCoordinateStar G F))) p)
    rw [hStar p] <;> rfl
  refine ⟨hh, ?_⟩
  unfold actualMetricFrameWeightedPlusDensity
  simp only [hh]
  rw [raw_metric_square_reads_the_same_six_coefficients G Q PF
    (inverse_sqrt_is_a_positive_metric_frame G hG) (expand_skew _)]

end KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound

open Set Filter MeasureTheory Matrix
open scoped Topology ENNReal NNReal ContDiff
open KnotHolonomy.Dots.Development.SphereIntegration (E4)
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (MetricField)
open KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (curvatureRow)
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16
  (physicalVolume)

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound

open private physical_curvature_is_antisymmetric from
  KnotHolonomy.ProofExecution20261113.OriginalLogShellMetricHasItsActualSelfDualEnergySplit
open private continuous_inverse_on_actual_compact from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau

private def NativeFin4RealCount : Prop :=
  ∀ x : ℝ, (∑ _i : Fin 4, ∑ _j : Fin 4, ∑ _k : Fin 4, ∑ _l : Fin 4, x) = 256 * x

private theorem native_fin4_real_count : NativeFin4RealCount := by
  intro x
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

open private volume_ball_scale from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl

private lemma same_real_ball_volume_power_four (c : E4) (R : ℝ) (hR : 0 < R) :
    (volume : Measure E4).real (Metric.ball c R) =
      R ^ 4 * (volume : Measure E4).real (Metric.ball (0 : E4) 1) := by
  exact volume_ball_scale c hR

private def OriginalScalarE4RestrictedMass : Prop :=
  ∀ (f : E4 → ℝ) (N : Set E4) (center : E4) (R C : ℝ),
    0 < R → 0 ≤ C → MeasurableSet N → N ⊆ Metric.ball center R →
    AEStronglyMeasurable f ((volume : Measure E4).restrict N) →
    (∀ᵐ x ∂(volume : Measure E4).restrict N, 0 ≤ f x ∧ f x ≤ C) →
    let P := ∫ x in N, f x
    IntegrableOn f N ∧ 0 ≤ P ∧
      P ≤ C * (volume : Measure E4).real (Metric.ball (0 : E4) 1) * R ^ 4

private theorem actual_scalar_restricted_e4_ball_mass : OriginalScalarE4RestrictedMass := by
  intro f N center R C hR hC hN hsub hf hpt
  have hfinite : (volume : Measure E4) N < ⊤ :=
    (measure_mono hsub).trans_lt measure_ball_lt_top
  letI : IsFiniteMeasure ((volume : Measure E4).restrict N) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hfinite⟩
  have hConst : Integrable (fun _ : E4 => C) ((volume : Measure E4).restrict N) :=
    integrable_const C
  have hInt : IntegrableOn f N := hConst.mono' hf (hpt.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)
  refine ⟨hInt, integral_nonneg_of_ae (hpt.mono fun _ hx => hx.1), ?_⟩
  have hB : (volume : Measure E4).real N ≤ (volume : Measure E4).real (Metric.ball center R) :=
    ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
  calc
    (∫ x in N, f x) ≤ ∫ _ in N, C ∂(volume : Measure E4) :=
       integral_mono_ae hInt hConst (hpt.mono fun _ hx => hx.2)
    _ = (volume : Measure E4).real N * C := by rw [setIntegral_const] <;> rfl
    _ ≤ (volume : Measure E4).real (Metric.ball center R) * C :=
       mul_le_mul_of_nonneg_right hB hC
    _ = _ := by rw [same_real_ball_volume_power_four center R hR]; ring

private def OriginalScalarE4ShrinkingMass : Prop :=
  ∀ (f : ℕ → E4 → ℝ) (N : ℕ → Set E4) (center : ℕ → E4) (R : ℕ → ℝ) (C : ℝ),
    0 ≤ C → Tendsto R atTop (𝓝 0) →
    (∀ n, 0 < R n ∧ MeasurableSet (N n) ∧ N n ⊆ Metric.ball (center n) (R n)) →
    (∀ n, AEStronglyMeasurable (f n) ((volume : Measure E4).restrict (N n))) →
    (∀ n, ∀ᵐ x ∂(volume : Measure E4).restrict (N n), 0 ≤ f n x ∧ f n x ≤ C) →
    let P := fun n => ∫ x in N n, f n x
    (∀ n, IntegrableOn (f n) (N n) ∧ 0 ≤ P n ∧
      P n ≤ C * (volume : Measure E4).real (Metric.ball (0 : E4) 1) * (R n) ^ 4) ∧
    Tendsto P atTop (𝓝 0)

private theorem actual_scalar_restricted_e4_mass_tends_zero : OriginalScalarE4ShrinkingMass := by
  intro f N center R C hC hR hSet hMeas hAll
  have hBounds (n : ℕ) := actual_scalar_restricted_e4_ball_mass (f n) (N n) (center n) (R n) C
    (hSet n).1 hC (hSet n).2.1 (hSet n).2.2 (hMeas n) (hAll n)
  refine ⟨hBounds, ?_⟩
  have hb : Tendsto (fun n => C * (volume : Measure E4).real (Metric.ball (0 : E4) 1) *
      (R n) ^ 4) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (4 : ℕ) ≠ 0),mul_zero] using
      ((tendsto_const_nhds (x := C * (volume : Measure E4).real (Metric.ball (0 : E4) 1))).mul
        (hR.pow 4))
  exact squeeze_zero (fun n => (hBounds n).2.1) (fun n => (hBounds n).2.2) hb

section NativeSignedProjectionEstimates

local instance : NormedAddCommGroup V :=
  inferInstanceAs (NormedAddCommGroup KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel)

local instance : InnerProductSpace ℝ V :=
  inferInstanceAs (InnerProductSpace ℝ KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel)

private theorem native_absBound_metricTwoSquare (G : Mat4) (F : Row) (B M : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hG : ∀ i j, |G i j| ≤ B) (hF : ∀ i j, ‖F i j‖ ≤ M) :
    metricTwoSquare G F ≤ 128 * B ^ 2 * M ^ 2 := by
  have ht (i j k l : Fin 4) :
      (G i k * G j l) * inner ℝ (F i j) (F k l) ≤ B * B * (M * M) := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hG i k) (hG j l) (abs_nonneg _) hB)
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hF i j) (hF k l) (norm_nonneg _) hM))
      (abs_nonneg _) (mul_nonneg hB hB)
  unfold metricTwoSquare
  calc
    _ ≤ (1/2 : ℝ) * ∑ _i : Fin 4, ∑ _j : Fin 4, ∑ _k : Fin 4, ∑ _l : Fin 4,
        B * B * (M * M) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => ht i j k l))))) (by norm_num)
    _ = (1/2 : ℝ) * (256 * (B * B * (M * M))) :=
      congrArg (fun x : ℝ => (1/2 : ℝ) * x) (native_fin4_real_count (B * B * (M * M)))
    _ = _ := by ring

/-- The exact signed 01,02,03,23,31,12 row. False means the same row, true its negative. -/
private def nativeOrderedSlot : Fin 4 → Fin 4 → Option (Bool × Fin 6) :=
  ![![none, some (false,0), some (false,1), some (false,2)],
    ![some (true,0), none, some (false,5), some (true,4)],
    ![some (true,1), some (true,5), none, some (false,3)],
    ![some (true,2), some (false,4), some (true,3), none]]

private def readNativeOrderedSlot (f : Fin 6 → V) : Option (Bool × Fin 6) → V
  | none => 0
  | some (false,p) => f p
  | some (true,p) => -f p

private theorem native_expansion_reads_ordered_slot (f : Fin 6 → V) (i j : Fin 4) :
    expandNativeOrderedPairs f i j = readNativeOrderedSlot f (nativeOrderedSlot i j) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem norm_expandedNativeOrderedPair_le (f : Fin 6 → V) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ p, ‖f p‖ ≤ M) (i j : Fin 4) :
    ‖expandNativeOrderedPairs f i j‖ ≤ M := by
  rw [native_expansion_reads_ordered_slot]
  cases h : nativeOrderedSlot i j with
  | none =>
      change ‖(0 : V)‖ ≤ M
      simpa only [norm_zero] using hM
  | some q =>
      rcases q with ⟨b,p⟩
      cases b
      · exact hf p
      · change ‖-(f p)‖ ≤ M
        rw [norm_neg]
        exact hf p

private lemma same_positive_native_chart_ae {U : Set E4} {d : E4 → ℝ} {P : E4 → Prop}
    (hU : MeasurableSet U) (hd : Measurable d) (hp : ∀ x ∈ U, 0 < d x) :
    (∀ᵐ x ∂physicalVolume U d, P x) ↔ ∀ᵐ x ∂(volume : Measure E4).restrict U, P x := by
  unfold physicalVolume
  rw [ae_withDensity_iff (p := P) hd.ennreal_ofReal]
  refine ⟨fun h => ?_, fun h => h.mono fun _ hx _ => hx⟩
  filter_upwards [h, ae_restrict_mem (μ := (volume : Measure E4)) hU] with x hx hm
  exact hx (ENNReal.ofReal_pos.2 (hp x hm)).ne'

private theorem native_chart_lebesgue_absolutelyContinuous {U : Set E4} {d : E4 → ℝ}
    (hU : MeasurableSet U) (hd : Measurable d) (hp : ∀ x ∈ U, 0 < d x) :
    (volume : Measure E4).restrict U ≪ physicalVolume U d := by
  intro p h
  have hpSet : {x : E4 | x ∈ p} = p := rfl
  have ht : ∀ᵐ x ∂physicalVolume U d, x ∉ p := by
    simpa only [ae_iff,not_not,hpSet] using h
  have ht' := (same_positive_native_chart_ae hU hd hp).1 ht
  simpa only [ae_iff,not_not,hpSet] using ht'

end NativeSignedProjectionEstimates

private lemma row_essential_bound_of_top {μ : Measure E4} {u : E4 → V} {M : ℝ}
    (hM : 0 ≤ M) (hm : MemLp u ⊤ μ) (hb : eLpNorm u ⊤ μ ≤ ENNReal.ofReal M) :
    ∀ᵐ x ∂μ, ‖u x‖ ≤ M := by
  rw [eLpNorm_exponent_top hm.aestronglyMeasurable] at hb
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := u)] with x hx
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp
    (by simpa only [ofReal_norm] using hx.trans hb)

def ActualB2150NativeProjectedEnvelope
    (g : MetricField) (U : Set E4)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (M : ℝ) : Prop :=
  let d₀ := fun x : E4 => Real.sqrt ((g x).det)
  let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
  let ξ₀ := fun n x => positiveProjectedPair (g x) (nativePairRead (F₀ n x))
  ∀ n p, MemLp (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ∧
    eLpNorm (fun x => ξ₀ n x p) ⊤ (physicalVolume U d₀) ≤ ENNReal.ofReal M

def ExpectedOriginalB2858PhysicalPlusMass : Prop :=
  ∀ (K₀ U : Set E4) (g : MetricField),
    IsCompact K₀ → IsOpen U → U ⊆ K₀ → Measurable g →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M : ℝ), 0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
        (∀ n, ∀ᵐ x ∂(volume : Measure E4).restrict U,
          0 ≤ physicalMetricPlusDensity g (A n) (J n) x ∧
          physicalMetricPlusDensity g (A n) (J n) x ≤
            C * M ^ 2 * Real.sqrt ((g x).det)) ∧
        ∀ (ι : ℕ → ℕ) (c : ℕ → E4) (R : ℕ → ℝ) (N : ℕ → Set E4),
          Tendsto R atTop (𝓝 0) →
          (∀ n, 0 < R n ∧ MeasurableSet (N n) ∧ N n ⊆ U ∩ Metric.ball (c n) (R n)) →
          let plusMass := fun n => ∫ x in N n, physicalMetricPlusDensity g (A (ι n)) (J (ι n)) x
          (∀ n, IntegrableOn (physicalMetricPlusDensity g (A (ι n)) (J (ι n))) (N n) ∧
            0 ≤ plusMass n ∧ plusMass n ≤ D * M ^ 2 * (R n) ^ 4) ∧
          Tendsto plusMass atTop (𝓝 0)

open private continuous_on_compact_memLp_top from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau


set_option maxHeartbeats 900000 in
theorem the_same_b2150_rows_bound_their_actual_small_physical_plus_mass :
    ExpectedOriginalB2858PhysicalPlusMass := by
  classical
  letI : NormedAddCommGroup V :=
    inferInstanceAs (NormedAddCommGroup KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel)
  letI : InnerProductSpace ℝ V :=
    inferInstanceAs (InnerProductSpace ℝ KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel)
  intro K U g hK hU hUK hMeas hg hp
  have hc : ContinuousOn g K := continuousOn_pi.2 fun i => continuousOn_pi.2 (hg i)
  have hInv := continuous_inverse_on_actual_compact hc hp
  have hEntry (i j : Fin 4) : ContinuousOn (fun x => ((g x)⁻¹) i j) K :=
    (continuous_id.matrix_elem i j).comp_continuousOn' hInv
  let d : E4 → ℝ := fun x => Real.sqrt ((g x).det)
  have hd : Measurable d := Real.continuous_sqrt.measurable.comp
    (continuous_id.matrix_det.measurable.comp hMeas)
  have hdc : ContinuousOn d K := Real.continuous_sqrt.comp_continuousOn'
    (continuous_id.matrix_det.comp_continuousOn' hc)
  have hdp (x : E4) (hx : x ∈ U) : 0 < d x := Real.sqrt_pos.2 (hp x (hUK hx)).det_pos
  choose b hb using fun i j => hK.exists_bound_of_continuousOn (hEntry i j)
  let B := 1 + ∑ i : Fin 4, ∑ j : Fin 4, |b i j|
  have hB : 0 < B := by dsimp [B]; positivity
  have hBij (i j : Fin 4) : b i j ≤ B := by
    have h₁ : |b i j| ≤ ∑ k : Fin 4, |b i k| :=
      Finset.single_le_sum (fun q _ => abs_nonneg (b i q)) (Finset.mem_univ j)
    have h₂ : (∑ k : Fin 4, |b i k|) ≤ ∑ l : Fin 4, ∑ k : Fin 4, |b l k| :=
      Finset.single_le_sum (fun q _ => Finset.sum_nonneg fun k _ => abs_nonneg (b q k))
        (Finset.mem_univ i)
    exact (le_abs_self _).trans (h₁.trans (h₂.trans (by dsimp [B]; linarith)))
  obtain ⟨dmax, hdmax⟩ := hK.exists_bound_of_continuousOn hdc
  let dTop := max dmax 1
  let C := 128 * B ^ 2
  let VB := (volume : Measure E4).real (Metric.ball (0 : E4) 1)
  let D := C * dTop * VB
  have hdTop : 0 < dTop := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC : 0 < C := by dsimp [C]; positivity
  have hVB : 0 < VB := ENNReal.toReal_pos
    (ne_of_gt (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩))
    (measure_ball_lt_top (μ := (volume : Measure E4))).ne
  have hD : 0 < D := mul_pos (mul_pos hC hdTop) hVB
  refine ⟨C,D,hC,hD,?_⟩
  intro A J M hM hEnv
  let F := fun (n : ℕ) (x : E4) => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
  let ξ := fun (n : ℕ) (x : E4) => positiveProjectedPair (g x) (nativePairRead (F n x))
  let PF := fun n x => expandNativeOrderedPairs (ξ n x)
  let S := fun n => physicalMetricPlusDensity g (A n) (J n)
  let μ := (volume : Measure E4).restrict U
  let ν := physicalVolume U d
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure E4).restrict U) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (measure_mono hUK).trans_lt hK.measure_lt_top⟩
  change (∀ n p, MemLp (fun x => ξ n x p) ⊤ ν ∧
    eLpNorm (fun x => ξ n x p) ⊤ ν ≤ ENNReal.ofReal M) at hEnv
  have hEq (n : ℕ) (x : E4) (hx : x ∈ U) :
      S n x = d x * metricTwoSquare (g x)⁻¹ (PF n x) :=
    (the_same_b2150_projected_rows_read_the_b2848_coframe (g x) (F n x)
      (hp x (hUK hx)) (physical_curvature_is_antisymmetric _ _)).2
  have hAc : μ ≪ ν := native_chart_lebesgue_absolutelyContinuous hU.measurableSet hd hdp
  have hE (n : ℕ) : ∀ᵐ x ∂μ, ∀ p, ‖ξ n x p‖ ≤ M := by
    apply ae_all_iff.2; intro p
    exact (same_positive_native_chart_ae hU.measurableSet hd hdp).1
      (row_essential_bound_of_top hM (hEnv n p).1 (hEnv n p).2)
  have hPoint (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ S n x ∧ S n x ≤ C * M ^ 2 * d x := by
    filter_upwards [hE n, ae_restrict_mem (μ := (volume : Measure E4)) hU.measurableSet] with x hx hu
    have h0 : 0 ≤ S n x :=
      (the_original_native_log_shell_curvature_has_its_exact_self_dual_energy_split
        g (A n) (J n) x (hp x (hUK hu))).2.1
    have hbVal (i j : Fin 4) : |(g x)⁻¹ i j| ≤ B := by
      have htemp : |(g x)⁻¹ i j| ≤ b i j := by
        simpa only [Real.norm_eq_abs] using hb i j x (hUK hu)
      exact htemp.trans (hBij i j)
    have hBVal := native_absBound_metricTwoSquare (g x)⁻¹ (PF n x)
      B M hB.le hM hbVal (norm_expandedNativeOrderedPair_le _ M hM hx)
    refine ⟨h0,?_⟩
    rw [hEq n x hu]
    convert mul_le_mul_of_nonneg_left hBVal (hdp x hu).le using 1 <;> dsimp [C] <;> ring
  refine ⟨hPoint,?_⟩
  have hMeasOrder (n : ℕ) (p : Fin 6) :
      AEStronglyMeasurable (fun x => ξ n x p) μ :=
    (hEnv n p).1.aestronglyMeasurable.mono_ac hAc
  have hFrow (n : ℕ) (i j : Fin 4) :
      AEStronglyMeasurable (fun x => PF n x i j) μ := by
    have hs : (fun x => PF n x i j) =
        (fun x => readNativeOrderedSlot (ξ n x) (nativeOrderedSlot i j)) :=
      funext fun x => native_expansion_reads_ordered_slot (ξ n x) i j
    rw [hs]
    cases hSlot : nativeOrderedSlot i j with
    | none =>
        change AEStronglyMeasurable (fun _ : E4 => (0 : V)) μ
        exact aestronglyMeasurable_const
    | some slot =>
        rcases slot with ⟨sign,k⟩
        cases sign
        · exact hMeasOrder n k
        · exact (hMeasOrder n k).neg
  have hRestr : μ ≤ (volume : Measure E4).restrict K := Measure.restrict_mono hUK le_rfl
  have hGram (i j : Fin 4) : AEStronglyMeasurable (fun x => (g x)⁻¹ i j) μ :=
    ((continuous_on_compact_memLp_top hK (hEntry i j)).mono_measure hRestr).aestronglyMeasurable
  have hDensityUpper (x : E4) (hx : x ∈ U) : d x ≤ dTop := by
    have ht : |d x| ≤ dmax := by
      simpa only [Real.norm_eq_abs] using hdmax x (hUK hx)
    exact (le_abs_self _).trans (ht.trans (le_max_left _ _))
  have hMeasS (n : ℕ) : AEStronglyMeasurable (S n) μ := by
    have hSquare : AEStronglyMeasurable (fun x => metricTwoSquare (g x)⁻¹ (PF n x)) μ := by
      unfold metricTwoSquare
      refine aestronglyMeasurable_const.mul
        (Finset.univ.aestronglyMeasurable_fun_sum fun i _ => ?_)
      refine Finset.univ.aestronglyMeasurable_fun_sum fun j _ => ?_
      refine Finset.univ.aestronglyMeasurable_fun_sum fun k _ => ?_
      refine Finset.univ.aestronglyMeasurable_fun_sum fun l _ => ?_
      exact ((hGram i k).mul (hGram j l)).mul ((hFrow n i j).inner (hFrow n k l))
    have hWeighted : AEStronglyMeasurable (fun x => d x * metricTwoSquare (g x)⁻¹ (PF n x)) μ :=
      hd.aestronglyMeasurable.mul hSquare
    have hEqAE : (fun x => d x * metricTwoSquare (g x)⁻¹ (PF n x)) =ᵐ[μ] S n := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hU.measurableSet] with x hx
      exact (hEq n x hx).symm
    exact hWeighted.congr hEqAE
  intro ι c R N hR hN
  let e : ℝ := C * M ^ 2 * dTop
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hUsub (n : ℕ) : N n ⊆ U := fun _ hx => ((hN n).2.2 hx).1
  have hRestrN (n : ℕ) : (volume : Measure E4).restrict (N n) ≤ μ :=
    Measure.restrict_mono (hUsub n) le_rfl
  have hShape (n : ℕ) : 0 < R n ∧ MeasurableSet (N n) ∧ N n ⊆ Metric.ball (c n) (R n) :=
    ⟨(hN n).1, (hN n).2.1, fun _ hx => ((hN n).2.2 hx).2⟩
  have hBound (n : ℕ) : ∀ᵐ x ∂(volume : Measure E4).restrict (N n),
      0 ≤ S (ι n) x ∧ S (ι n) x ≤ e := by
    filter_upwards [(hPoint (ι n)).filter_mono (ae_mono (hRestrN n)),
      ae_restrict_mem (μ := (volume : Measure E4)) (hN n).2.1] with x hx hw
    exact ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_left (hDensityUpper x (hUsub n hw)) (by positivity))⟩
  have hMass := actual_scalar_restricted_e4_mass_tends_zero (fun n => S (ι n)) N c R e he hR
    hShape (fun n => (hMeasS (ι n)).mono_measure (hRestrN n)) hBound
  refine ⟨fun n => ?_, hMass.2⟩
  have hActual := hMass.1 n
  refine ⟨hActual.1, hActual.2.1, ?_⟩
  calc
    (∫ x in N n, S (ι n) x) ≤ e * (volume : Measure E4).real (Metric.ball (0 : E4) 1) * (R n) ^ 4 :=
       hActual.2.2
    _ = D * M ^ 2 * (R n) ^ 4 := by dsimp [e,D,VB]; ring

end KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound

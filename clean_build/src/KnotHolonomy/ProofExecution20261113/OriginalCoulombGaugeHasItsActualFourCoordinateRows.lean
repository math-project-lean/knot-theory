import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows

open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ MetricField)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (FieldJet metricDelta)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket curvatureRow)

abbrev Gram := Matrix (Fin 4) (Fin 4) ℝ
abbrev PairValues := Fin 6 → V

def firstPairs (r : Fin 3) : Fin 6 := ⟨r.val, lt_trans r.isLt (by decide)⟩

def nativePairRead (b : Fin 4 → Fin 4 → V) : PairValues :=
  fun p => b (pairFirst p) (pairSecond p)

def positiveProjectedPair (g : Gram) (b : PairValues) (p : Fin 6) : V :=
  (1 / 2 : ℝ) • (b p + ∑ q : Fin 6, physicalHodgeCoefficient g p q • b q)

def sameSDRead (g : Gram) (b : PairValues) (r : Fin 3) : V :=
  b (firstPairs r) + ∑ p : Fin 6, physicalHodgeCoefficient g (firstPairs r) p • b p

def exteriorEntry (p : Fin 6) (j i : Fin 4) : ℝ :=
  (if j = pairFirst p ∧ i = pairSecond p then 1 else 0) -
    (if i = pairFirst p ∧ j = pairSecond p then 1 else 0)

def curvedPrincipal (g : Gram) (a j i : Fin 4) : ℝ :=
  Fin.cases (-(g⁻¹ j i))
    (fun r => exteriorEntry (firstPairs r) j i +
      ∑ p : Fin 6, physicalHodgeCoefficient g (firstPairs r) p * exteriorEntry p j i) a

def flatSymbol (ξ : Fin 4 → ℝ) : Gram :=
  !![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
     -ξ 1,  ξ 0, -ξ 3,  ξ 2;
     -ξ 2,  ξ 3,  ξ 0, -ξ 1;
     -ξ 3, -ξ 2,  ξ 1,  ξ 0]

def flatPrincipal (a j i : Fin 4) : ℝ := flatSymbol (Pi.single j (1 : ℝ)) a i

def principalError (g : Gram) (a j i : Fin 4) : ℝ :=
  flatPrincipal a j i - curvedPrincipal g a j i

def lowerCorrection (ρ : E4 → ℝ) (G : MetricField) (x : E4) (a i : Fin 4) : ℝ :=
  Fin.cases ((ρ x)⁻¹ * ∑ j : Fin 4,
    fderiv ℝ (fun y => G y j i) x (S4StereographicMetric.basis j)) (fun _ => 0) a

def forcingRead (ξ : PairValues) (a : Fin 4) : V :=
  Fin.cases 0 (fun r => (2 : ℝ) • ξ (firstPairs r)) a

def quadraticRead (g : Gram) (b : Fin 4 → V) (a : Fin 4) : V :=
  Fin.cases 0 (sameSDRead g (nativePairRead (fun i j => bracket (b i) (b j)))) a

def ExpectedOriginalCoulombEuclideanSymbolAndSigns : Prop :=
  (∀ a j i, curvedPrincipal (1 : Gram) a j i = flatPrincipal a j i) ∧
  ∀ b : Fin 4 → Fin 4 → V,
    sameSDRead (1 : Gram) (nativePairRead b) 0 = b 0 1 + b 2 3 ∧
    sameSDRead (1 : Gram) (nativePairRead b) 1 = b 0 2 + b 3 1 ∧
    sameSDRead (1 : Gram) (nativePairRead b) 2 = b 0 3 + b 1 2

def ExpectedOriginalCoulombPrincipalErrorIsSmall : Prop :=
  (∀ a j i, ContinuousAt (fun g : Gram => principalError g a j i) 1) ∧
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ g : Gram, ‖g - 1‖ < η → ∀ a j i, |principalError g a j i| ≤ ε

def ExpectedOriginalCoulombReadsItsActualProjectedPairs : Prop :=
  (∀ (g : Gram) (b ξ : PairValues), (∀ p, positiveProjectedPair g b p = ξ p) →
    ∀ r, sameSDRead g b r = (2 : ℝ) • ξ (firstPairs r)) ∧
  ∀ (g : Gram) (J : Fin 4 → Fin 4 → V) (r : Fin 3),
    (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal g r.succ j i • J j i) =
      sameSDRead g (nativePairRead (fun i j => J i j - J j i)) r

def ExpectedOriginalCoulombHasItsActualWeakFourRows : Prop :=
  ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (u : FieldJet 2) (ξ : E4 → PairValues),
    physicalCoefficientRows g ρ G n →
    metricDelta ρ G u =ᵐ[μ] (0 : E4 → V) →
    (∀ᵐ x ∂μ, ∀ p, positiveProjectedPair (g x)
      (nativePairRead (curvatureRow (fun i => (u i).1 x) (fun j i => (u i).2 j x))) p = ξ x p) →
    ∀ᵐ x ∂μ, ∀ a : Fin 4,
      (∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal a j i • (u i).2 j x) =
        forcingRead (ξ x) a +
          (∑ j : Fin 4, ∑ i : Fin 4, principalError (g x) a j i • (u i).2 j x) +
          (∑ i : Fin 4, lowerCorrection ρ G x a i • (u i).1 x) -
          quadraticRead (g x) (fun i => (u i).1 x) a


open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalDelta)

private theorem hodge_coefficient_one (p q : Fin 6) :
    physicalHodgeCoefficient (1 : Gram) p q = if q = complementaryPair p then 1 else 0 :=
  FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.1 p q

private theorem hodge_read_one (b : PairValues) (r : Fin 3) :
    sameSDRead (1 : Gram) b r = b (firstPairs r) + b (complementaryPair (firstPairs r)) := by
  simp [sameSDRead, hodge_coefficient_one, ite_smul]

private theorem principal_read_one (r : Fin 3) (j i : Fin 4) :
    curvedPrincipal (1 : Gram) r.succ j i =
      exteriorEntry (firstPairs r) j i + exteriorEntry (complementaryPair (firstPairs r)) j i := by
  simp [curvedPrincipal, hodge_coefficient_one, ite_mul]

theorem the_same_coulomb_euclidean_operator_is_its_actual_flat_symbol :
    ExpectedOriginalCoulombEuclideanSymbolAndSigns := by
  constructor
  · intro a
    refine Fin.cases ?_ (fun r => ?_) a
    · intro j i
      fin_cases j <;> fin_cases i <;>
        norm_num [curvedPrincipal, inv_one, Matrix.one_apply, flatPrincipal, flatSymbol, Pi.single, Function.update_apply, Fin.mk.injEq]
    · intro j i
      rw [principal_read_one]
      fin_cases r <;> fin_cases j <;> fin_cases i <;>
        norm_num [firstPairs, exteriorEntry, complementaryPair, pairFirst, pairSecond,
          flatPrincipal, flatSymbol, Pi.single, Function.update_apply, Fin.mk.injEq]
  · intro b
    exact ⟨hodge_read_one (nativePairRead b) 0, hodge_read_one (nativePairRead b) 1,
      hodge_read_one (nativePairRead b) 2⟩

private theorem inverse_entry_continuous_at_one (j i : Fin 4) :
    ContinuousAt (fun g : Gram => g⁻¹ j i) (1 : Gram) := by
  have hReal : ContinuousAt (Ring.inverse : ℝ → ℝ) 1 := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hInverse : ContinuousAt (Inv.inv : Gram → Gram) 1 :=
    continuousAt_matrix_inv 1 (by simpa only [Matrix.det_one] using hReal)
  have hEval : Continuous (fun g : Gram => g j i) := continuous_id.matrix_elem j i
  exact hEval.continuousAt.comp hInverse

private theorem hodge_entry_continuous_at_one (p q : Fin 6) :
    ContinuousAt (fun g : Gram => physicalHodgeCoefficient g p q) 1 := by
  have hEval : Continuous (fun h : Matrix (Fin 6) (Fin 6) ℝ => h p q) :=
    continuous_id.matrix_elem p q
  exact hEval.continuousAt.comp
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.2

private theorem curved_principal_continuous_at_one (a j i : Fin 4) :
    ContinuousAt (fun g : Gram => curvedPrincipal g a j i) 1 := by
  refine Fin.cases ?_ (fun r => ?_) a
  · exact (inverse_entry_continuous_at_one j i).neg
  · change ContinuousAt (fun g : Gram => exteriorEntry (firstPairs r) j i +
        ∑ p : Fin 6, physicalHodgeCoefficient g (firstPairs r) p * exteriorEntry p j i) 1
    apply continuousAt_const.add
    apply tendsto_finsetSum Finset.univ
    intro p _
    exact (hodge_entry_continuous_at_one (firstPairs r) p).mul continuousAt_const

theorem the_same_coulomb_principal_error_has_its_actual_small_bound :
    ExpectedOriginalCoulombPrincipalErrorIsSmall := by
  have hError (a j i : Fin 4) : ContinuousAt (fun g : Gram => principalError g a j i) 1 :=
    continuousAt_const.sub (curved_principal_continuous_at_one a j i)
  have hAtOne (a j i : Fin 4) : principalError (1 : Gram) a j i = 0 := by
    rw [principalError, the_same_coulomb_euclidean_operator_is_its_actual_flat_symbol.1,
      sub_self]
  refine ⟨hError, ?_⟩
  intro ε hε
  have hEach (a j i : Fin 4) : ∀ᶠ g : Gram in 𝓝 1, |principalError g a j i| ≤ ε := by
    obtain ⟨η, hη, hBound⟩ := Metric.continuousAt_iff.mp (hError a j i) ε hε
    have hBall : ∀ᶠ g : Gram in 𝓝 1, g ∈ Metric.ball 1 η := Metric.ball_mem_nhds _ hη
    filter_upwards [hBall] with g hg
    have hDist := hBound (Metric.mem_ball.mp hg)
    simpa only [Real.dist_eq, hAtOne, sub_zero] using le_of_lt hDist
  have hAll : ∀ᶠ g : Gram in 𝓝 1, ∀ a j i, |principalError g a j i| ≤ ε :=
    eventually_all.mpr (fun a => eventually_all.mpr (fun j => eventually_all.mpr (hEach a j)))
  obtain ⟨η, hη, hBall⟩ := Metric.mem_nhds_iff.mp hAll
  exact ⟨η, hη, fun g hg => hBall (by simpa only [Metric.mem_ball, dist_eq_norm] using hg)⟩

private theorem selected_entry_sum (j₀ i₀ : Fin 4) (J : Fin 4 → Fin 4 → V) :
    (∑ j : Fin 4, ∑ i : Fin 4, if j = j₀ ∧ i = i₀ then J j i else 0) = J j₀ i₀ := by
  have hInner (j : Fin 4) :
      (∑ i : Fin 4, if j = j₀ ∧ i = i₀ then J j i else 0) =
        if j = j₀ then J j i₀ else 0 := by
    by_cases hj : j = j₀ <;> simp [hj]
  simp [hInner]

private theorem exterior_contraction (p : Fin 6) (J : Fin 4 → Fin 4 → V) :
    (∑ j : Fin 4, ∑ i : Fin 4, exteriorEntry p j i • J j i) =
      J (pairFirst p) (pairSecond p) - J (pairSecond p) (pairFirst p) := by
  simp only [exteriorEntry, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib]
  rw [selected_entry_sum]
  simp only [and_comm (a := _ = pairFirst p)]
  rw [selected_entry_sum]

private theorem projected_pair_double (g : Gram) (b : PairValues) (r : Fin 3) :
    (2 : ℝ) • positiveProjectedPair g b (firstPairs r) = sameSDRead g b r := by
  rw [positiveProjectedPair, sameSDRead, smul_smul]
  norm_num

private theorem selfdual_principal_contraction (g : Gram) (J : Fin 4 → Fin 4 → V) (r : Fin 3) :
    (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal g r.succ j i • J j i) =
      sameSDRead g (nativePairRead (fun i j => J i j - J j i)) r := by
  simp only [curvedPrincipal, Fin.cases_succ, sameSDRead, nativePairRead, add_smul,
    Finset.sum_smul, mul_smul, Finset.sum_add_distrib, exterior_contraction]
  congr 1
  calc
    _ = ∑ j : Fin 4, ∑ p : Fin 6, ∑ i : Fin 4,
        physicalHodgeCoefficient g (firstPairs r) p • (exteriorEntry p j i • J j i) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ p : Fin 6, ∑ j : Fin 4, ∑ i : Fin 4,
        physicalHodgeCoefficient g (firstPairs r) p • (exteriorEntry p j i • J j i) :=
      Finset.sum_comm
    _ = _ := by
      simp only [← Finset.smul_sum, exterior_contraction]

theorem the_same_coulomb_hodge_reads_its_actual_projected_pairs :
    ExpectedOriginalCoulombReadsItsActualProjectedPairs := by
  refine ⟨?_, selfdual_principal_contraction⟩
  intro g b ξ hξ r
  rw [← projected_pair_double, hξ]

private theorem selfdual_add (g : Gram) (b c : PairValues) (r : Fin 3) :
    sameSDRead g (b + c) r = sameSDRead g b r + sameSDRead g c r := by
  simp only [sameSDRead, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

private theorem zero_metric_delta_curved_row (g G : MetricField) (ρ : E4 → ℝ)
    (u : FieldJet 2) (x : E4) (hρ : 0 < ρ x) (hG : G x = ρ x • (g x)⁻¹)
    (hZero : metricDelta ρ G u x = 0) :
    (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal (g x) 0 j i • (u i).2 j x) =
      ∑ i : Fin 4, lowerCorrection ρ G x 0 i • (u i).1 x := by
  let D (j i : Fin 4) := fderiv ℝ (fun y => G y j i) x (S4StereographicMetric.basis j)
  let A (i : Fin 4) := (u i).1 x
  let J (j i : Fin 4) := (u i).2 j x
  change (∑ j : Fin 4, ∑ i : Fin 4, -((g x)⁻¹ j i) • J j i) =
    ∑ i : Fin 4, ((ρ x)⁻¹ * ∑ j : Fin 4, D j i) • A i
  have hWeight (j i : Fin 4) : -(ρ x)⁻¹ * G x j i = -((g x)⁻¹ j i) := by
    rw [hG, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, neg_mul, inv_mul_cancel₀ hρ.ne',
      neg_one_mul]
  have hLower :
      (∑ j : Fin 4, ∑ i : Fin 4, ((ρ x)⁻¹ * D j i) • A i) =
        ∑ i : Fin 4, ((ρ x)⁻¹ * ∑ j : Fin 4, D j i) • A i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_smul]
  change -(ρ x)⁻¹ • (∑ j : Fin 4, ∑ i : Fin 4, (D j i • A i + G x j i • J j i)) = 0 at hZero
  simp only [Finset.smul_sum, smul_add, smul_smul, hWeight, neg_mul, neg_smul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, hLower] at hZero ⊢
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, add_comm] using hZero)

private theorem selfdual_curvature_row (g : Gram) (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V)
    (ξ : PairValues) (hξ : ∀ p, positiveProjectedPair g (nativePairRead (curvatureRow A J)) p = ξ p)
    (r : Fin 3) :
    (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal g r.succ j i • J j i) =
      forcingRead ξ r.succ - quadraticRead g A r.succ := by
  have hPair : nativePairRead (curvatureRow A J) =
      nativePairRead (fun i j => J i j - J j i) +
        nativePairRead (fun i j => bracket (A i) (A j)) := rfl
  have hProjected := the_same_coulomb_hodge_reads_its_actual_projected_pairs.1 g _ ξ hξ r
  rw [hPair, selfdual_add] at hProjected
  rw [selfdual_principal_contraction]
  exact eq_sub_of_add_eq hProjected

set_option maxHeartbeats 1000000 in
theorem the_same_coulomb_gauge_has_its_actual_weak_four_coordinate_rows :
    ExpectedOriginalCoulombHasItsActualWeakFourRows := by
  intro g G ρ n u ξ hPhysical hDelta hProjection
  have hBall : ∀ᵐ x ∂μ, x ∈ ClosedBall :=
    (ae_restrict_mem (μ := (volume : Measure E4)) (s := Ball) Metric.isOpen_ball.measurableSet).mono
      (fun _ hx => Metric.ball_subset_closedBall hx)
  filter_upwards [hBall, hDelta, hProjection] with x hx hxDelta hxProjection
  have hCoefficients := hPhysical.2.2.1 x hx
  let A (i : Fin 4) := (u i).1 x
  let J (j i : Fin 4) := (u i).2 j x
  have hCurved (a : Fin 4) :
      (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal (g x) a j i • J j i) =
        forcingRead (ξ x) a + (∑ i : Fin 4, lowerCorrection ρ G x a i • A i) -
          quadraticRead (g x) A a := by
    refine Fin.cases ?_ (fun r => ?_) a
    · simpa only [forcingRead, quadraticRead, Fin.cases_zero, zero_add, sub_zero] using
        zero_metric_delta_curved_row g G ρ u x hCoefficients.1 hCoefficients.2.2 hxDelta
    · simpa only [lowerCorrection, Fin.cases_succ, zero_smul, Finset.sum_const_zero, add_zero] using
        selfdual_curvature_row (g x) A J (ξ x) hxProjection r
  intro a
  change (∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal a j i • J j i) =
    forcingRead (ξ x) a + (∑ j : Fin 4, ∑ i : Fin 4, principalError (g x) a j i • J j i) +
      (∑ i : Fin 4, lowerCorrection ρ G x a i • A i) - quadraticRead (g x) A a
  calc
    _ = (∑ j : Fin 4, ∑ i : Fin 4, curvedPrincipal (g x) a j i • J j i) +
        (∑ j : Fin 4, ∑ i : Fin 4, principalError (g x) a j i • J j i) := by
      simp only [principalError, sub_smul, Finset.sum_sub_distrib]
      abel
    _ = _ := by
      rw [hCurved]
      abel

end KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows

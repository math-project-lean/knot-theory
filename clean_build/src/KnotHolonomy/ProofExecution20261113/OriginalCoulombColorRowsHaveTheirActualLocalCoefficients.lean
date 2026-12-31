import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombColorRowsHaveTheirActualLocalCoefficients

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (metricDelta)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (Gram PairValues nativePairRead positiveProjectedPair sameSDRead principalError
  flatPrincipal lowerCorrection forcingRead)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead fieldColor derivativeColor)

def principalColor (m : ℕ) (g : Gram) (c : Fin m) (a : Fin 4) (d : Fin m) (j i : Fin 4) : ℝ :=
  if c = d then principalError g a j i else 0

def lowerColor (m : ℕ) (ρ : E4 → ℝ) (G : MetricField) (x : E4)
    (c : Fin m) (a : Fin 4) (d : Fin m) (i : Fin 4) : ℝ :=
  if c = d then lowerCorrection ρ G x a i else 0

def quadraticColor {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (g : Gram)
    (c : Fin m) (a : Fin 4) (d : Fin m) (j : Fin 4) (f : Fin m) (i : Fin 4) : ℝ :=
  colorRead b c
    (Fin.cases 0 (sameSDRead g (nativePairRead
      (fun k l => if k = j ∧ l = i then bracket (b d) (b f) else 0))) a)

def forcingColor {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (ξ : PairValues)
    (c : Fin m) (a : Fin 4) : ℝ := colorRead b c (forcingRead ξ a)

def ExpectedActualCoulombColorReadsHaveTheirOriginalEquation : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (v : Fin 4 → X)
    (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ) (ξ : E4 → PairValues),
    physicalCoefficientRows g ρ G n →
    metricDelta ρ G (fun i => (v i).val) =ᵐ[μ] (0 : E4 → V) →
    (∀ᵐ x ∂μ, ∀ p, positiveProjectedPair (g x)
      (nativePairRead (curvatureRow (fun i => (v i).val.1 x) (fun j i => (v i).val.2 j x))) p = ξ x p) →
    ∀ᵐ x ∂μ, ∀ c k,
      (∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal k j i * derivativeColor b v c j i x) =
        forcingColor b (ξ x) c k +
        (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
          principalColor m (g x) c k d j i * derivativeColor b v d j i x) +
        (∑ d : Fin m, ∑ i : Fin 4, lowerColor m ρ G x c k d i * fieldColor b v d i x) -
        (∑ d : Fin m, ∑ j : Fin 4, ∑ f : Fin m, ∑ i : Fin 4,
          quadraticColor b (g x) c k d j f i * fieldColor b v d j x * fieldColor b v f i x)

def ExpectedActualCoulombColorCoefficientsHaveUniformPrincipalAndBracketBounds : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (ε : ℝ), 0 < ε →
    ∃ η Q : ℝ, 0 < η ∧ 0 ≤ Q ∧
      ∀ g : Gram, ‖g - 1‖ < η →
        (∀ c k d j i, ‖principalColor m g c k d j i‖ ≤ ε) ∧
        (∀ c k d j f i, ‖quadraticColor b g c k d j f i‖ ≤ Q)

def ExpectedActualCoulombColorCoefficientsAreContinuousAndHaveTheirLowerBound : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G n →
    (∀ c k d j i, ContinuousOn (fun x => principalColor m (g x) c k d j i) ClosedBall) ∧
    (∀ c k d j f i, ContinuousOn (fun x => quadraticColor b (g x) c k d j f i) ClosedBall) ∧
    (∀ c k d i, ContinuousOn (fun x => lowerColor m ρ G x c k d i) ClosedBall) ∧
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ x ∈ ClosedBall, ∀ c k d i, ‖lowerColor m ρ G x c k d i‖ ≤ Z

def ExpectedActualCoulombColorCoefficientsHaveTheirSupportedLpExtensions : Prop :=
  letI : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V)
    (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ) (Ebound Qbound : ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ ClosedBall, (g x).PosDef) → physicalCoefficientRows g ρ G n →
    0 ≤ Ebound → 0 ≤ Qbound →
    (∀ x ∈ Ball, ∀ c k d j i, ‖principalColor m (g x) c k d j i‖ ≤ Ebound) →
    (∀ x ∈ Ball, ∀ c k d j f i, ‖quadraticColor b (g x) c k d j f i‖ ≤ Qbound) →
    let LInf := Lp ℝ ⊤ (volume : Measure E4)
    ∃ (Zbound : ℝ)
      (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → LInf)
      (Z : Fin m → Fin 4 → Fin m → Fin 4 → LInf)
      (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → LInf),
      0 ≤ Zbound ∧
      (∀ c k d j i, ‖E c k d j i‖ ≤ Ebound ∧
        ((fun x : E4 => E c k d j i x) =ᵐ[μ] fun x => principalColor m (g x) c k d j i) ∧
        ((fun x : E4 => E c k d j i x) =ᵐ[(volume : Measure E4).restrict ClosedBallᶜ] (0 : E4 → ℝ))) ∧
      (∀ c k d i, ‖Z c k d i‖ ≤ Zbound ∧
        ((fun x : E4 => Z c k d i x) =ᵐ[μ] fun x => lowerColor m ρ G x c k d i)) ∧
      (∀ c k d j f i, ‖q c k d j f i‖ ≤ Qbound ∧
        ((fun x : E4 => q c k d j f i x) =ᵐ[μ] fun x => quadraticColor b (g x) c k d j f i))


open OriginalCoulombGaugeHasItsActualFourCoordinateRows
  (firstPairs exteriorEntry curvedPrincipal quadraticRead
    the_same_coulomb_gauge_has_its_actual_weak_four_coordinate_rows
    the_same_coulomb_principal_error_has_its_actual_small_bound)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (the_same_actual_color_reads_preserve_the_original_adjoint_values)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient physicalHodgeCoefficient_exact)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)

private theorem bracket_color_expansion {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (v w : V) :
    bracket v w = ∑ d : Fin m, ∑ f : Fin m,
      (colorRead b d v * colorRead b f w) • bracket (b d) (b f) := by
  have hReassemble := (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1
  calc
    bracket v w =
        ∑ d : Fin m, colorRead b d v • bracket (b d) w := by
      change bracket.flip w v = _
      conv_lhs => rw [← hReassemble v, map_sum]
      simp only [map_smul, ContinuousLinearMap.flip_apply]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      conv_lhs => rw [← hReassemble w, map_sum]
      simp only [map_smul, Finset.smul_sum, smul_smul]

private def quadraticRowLinear {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (g : Gram)
    (c : Fin m) (a : Fin 4) : (Fin 4 → Fin 4 → V) →ₗ[ℝ] ℝ where
  toFun B := colorRead b c (Fin.cases 0 (sameSDRead g (nativePairRead B)) a)
  map_add' B D := by
    refine Fin.cases ?_ (fun r => ?_) a
    · simp
    · simp only [Fin.cases_succ, sameSDRead, nativePairRead, Pi.add_apply, smul_add,
        Finset.sum_add_distrib, map_add]
      abel
  map_smul' t B := by
    refine Fin.cases ?_ (fun r => ?_) a
    · simp
    · simp only [Fin.cases_succ, sameSDRead, nativePairRead, Pi.smul_apply,
        smul_comm (physicalHodgeCoefficient _ _ _) t, RingHom.id_apply]
      rw [← Finset.smul_sum, ← smul_add, map_smul]

private theorem bracket_table_expansion {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (A : Fin 4 → V) :
    (fun k l => bracket (A k) (A l)) = ∑ d : Fin m, ∑ j : Fin 4, ∑ f : Fin m, ∑ i : Fin 4,
      (colorRead b d (A j) * colorRead b f (A i)) •
        (fun k l => if k = j ∧ l = i then bracket (b d) (b f) else 0) := by
  funext k l
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [bracket_color_expansion b]
  apply Finset.sum_congr rfl
  intro d _
  have hLast (j : Fin 4) (f : Fin m) :
      (∑ i : Fin 4, (colorRead b d (A j) * colorRead b f (A i)) •
        (if k = j ∧ l = i then bracket (b d) (b f) else 0)) =
      if j = k then (colorRead b d (A k) * colorRead b f (A l)) • bracket (b d) (b f)
      else 0 := by
    by_cases hj : j = k
    · subst j
      simp [smul_ite, @eq_comm _ l]
    · simp [hj, Ne.symm hj]
  simp_rw [hLast]
  rw [Finset.sum_comm]
  simp

private theorem read_quadratic_colors {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (g : Gram) (A : Fin 4 → V) (c : Fin m) (k : Fin 4) :
    colorRead b c (quadraticRead g A k) =
      ∑ d : Fin m, ∑ j : Fin 4, ∑ f : Fin m, ∑ i : Fin 4,
        quadraticColor b g c k d j f i * colorRead b d (A j) * colorRead b f (A i) := by
  change quadraticRowLinear b g c k (fun j i => bracket (A j) (A i)) = _
  rw [bracket_table_expansion b A]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => ?_
  change _ * _ * quadraticColor b g c k d j f i = _
  ring

private theorem read_principal_colors {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (g : Gram)
    (J : Fin 4 → Fin 4 → V) (c : Fin m) (k : Fin 4) :
    (∑ j : Fin 4, ∑ i : Fin 4, principalError g k j i * colorRead b c (J j i)) =
    ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
      principalColor m g c k d j i * colorRead b d (J j i) := by
  have hRow (d : Fin m) :
      (∑ j : Fin 4, ∑ i : Fin 4, principalColor m g c k d j i * colorRead b d (J j i)) =
      if d = c then ∑ j : Fin 4, ∑ i : Fin 4, principalError g k j i * colorRead b c (J j i)
      else 0 := by
    by_cases h : d = c
    · subst d
      simp [principalColor]
    · simp [principalColor, h, Ne.symm h]
  simp_rw [hRow]
  simp

private theorem read_lower_colors {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (ρ : E4 → ℝ) (G : MetricField) (x : E4) (A : Fin 4 → V) (c : Fin m) (k : Fin 4) :
    (∑ i : Fin 4, lowerCorrection ρ G x k i * colorRead b c (A i)) =
    ∑ d : Fin m, ∑ i : Fin 4, lowerColor m ρ G x c k d i * colorRead b d (A i) := by
  have hRow (d : Fin m) :
      (∑ i : Fin 4, lowerColor m ρ G x c k d i * colorRead b d (A i)) =
      if d = c then ∑ i : Fin 4, lowerCorrection ρ G x k i * colorRead b c (A i)
      else 0 := by
    by_cases h : d = c
    · subst d
      simp [lowerColor]
    · simp [lowerColor, h, Ne.symm h]
  simp_rw [hRow]
  simp

theorem the_same_actual_coulomb_colors_read_the_original_equation :
    ExpectedActualCoulombColorReadsHaveTheirOriginalEquation := by
  intro m b X v g G ρ n ξ hRows hDelta hProjected
  have hActual := the_same_coulomb_gauge_has_its_actual_weak_four_coordinate_rows
    g G ρ n (fun i => (v i).val) ξ hRows hDelta hProjected
  filter_upwards [hActual] with x hx
  intro c k
  have h := congrArg (colorRead b c) (hx k)
  simp only [map_sub, map_add, map_sum, map_smul, smul_eq_mul] at h
  rw [read_principal_colors, read_lower_colors, read_quadratic_colors] at h
  exact h


private theorem finite_nonneg_majorant {ι : Type} [Finite ι] (f : ι → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, f i ≤ C := by
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 0 M, le_max_left _ _, fun i => (hM ⟨i, rfl⟩).trans (le_max_right _ _)⟩

private theorem quadratic_color_continuousWithinAt {α : Type} [TopologicalSpace α]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (g : α → Gram) (s : Set α) (x : α)
    (hHodge : ∀ p q, ContinuousWithinAt (fun y => physicalHodgeCoefficient (g y) p q) s x)
    (c : Fin m) (k : Fin 4) (d : Fin m) (j : Fin 4) (f : Fin m) (i : Fin 4) :
    ContinuousWithinAt (fun y => quadraticColor b (g y) c k d j f i) s x := by
  refine Fin.cases ?_ (fun r => ?_) k
  · simpa only [quadraticColor, Fin.cases_zero, map_zero] using
      (continuousWithinAt_const : ContinuousWithinAt (fun _ : α => (0 : ℝ)) s x)
  · simp only [quadraticColor, Fin.cases_succ, sameSDRead, map_add, map_sum, map_smul, smul_eq_mul]
    apply continuousWithinAt_const.add
    exact tendsto_finsetSum _ fun p _ => (hHodge (firstPairs r) p).mul continuousWithinAt_const

private theorem quadratic_color_continuousAt_one {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V)
    (c : Fin m) (k : Fin 4) (d : Fin m) (j : Fin 4) (f : Fin m) (i : Fin 4) :
    ContinuousAt (fun g : Gram => quadraticColor b g c k d j f i) 1 := by
  apply (continuousWithinAt_univ _ _).mp
  refine quadratic_color_continuousWithinAt b id univ 1 (fun p q => ?_) c k d j f i
  have h : Continuous (fun H : Matrix (Fin 6) (Fin 6) ℝ => H p q) :=
    continuous_id.matrix_elem p q
  exact (h.continuousAt.comp physicalHodgeCoefficient_exact.2.2).continuousWithinAt

theorem the_same_actual_coulomb_colors_have_uniform_principal_and_bracket_bounds :
    ExpectedActualCoulombColorCoefficientsHaveUniformPrincipalAndBracketBounds := by
  intro m b ε hε
  obtain ⟨ηE, hηE, hE⟩ := the_same_coulomb_principal_error_has_its_actual_small_bound.2 ε hε
  let entry (t : Fin m × Fin 4 × Fin m × Fin 4 × Fin m × Fin 4) (g : Gram) : ℝ :=
    match t with | (c, k, d, j, f, i) => quadraticColor b g c k d j f i
  obtain ⟨Q, hQ, hBase⟩ := finite_nonneg_majorant (fun t => ‖entry t 1‖)
  have hNear (t : Fin m × Fin 4 × Fin m × Fin 4 × Fin m × Fin 4) :
      ∀ᶠ g : Gram in 𝓝 1, ‖entry t g‖ ≤ Q + 1 := by
    rcases t with ⟨c, k, d, j, f, i⟩
    have hCont : ContinuousAt (entry (c, k, d, j, f, i)) 1 :=
      quadratic_color_continuousAt_one b c k d j f i
    filter_upwards [Metric.tendsto_nhds.mp hCont 1 zero_lt_one] with g hg
    rw [dist_eq_norm] at hg
    calc
      ‖entry (c, k, d, j, f, i) g‖ =
          ‖(entry (c, k, d, j, f, i) g - entry (c, k, d, j, f, i) 1) +
            entry (c, k, d, j, f, i) 1‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ Q + 1 := by linarith [hBase (c, k, d, j, f, i)]
  obtain ⟨ηQ, hηQ, hIn⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hNear)
  refine ⟨min ηE ηQ, Q + 1, lt_min hηE hηQ, by linarith, ?_⟩
  intro g hg
  constructor
  · intro c k d j i
    by_cases h : c = d
    · simpa only [principalColor, ite_eq_left h, Real.norm_eq_abs] using
        hE g (hg.trans_le (min_le_left _ _)) k j i
    · simpa only [principalColor, ite_eq_right h, norm_zero] using hε.le
  · intro c k d j f i
    have hBall : g ∈ Metric.ball (1 : Gram) ηQ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hg.trans_le (min_le_right _ _)
    exact hIn hBall (c, k, d, j, f, i)

private theorem inverse_matrix_continuousOn (g : MetricField) (hG : Continuous g)
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef) :
    ContinuousOn (fun x => (g x)⁻¹) ClosedBall := by
  intro x hx
  have hReal : ContinuousAt (Ring.inverse : ℝ → ℝ) (g x).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hPos x hx).det_pos.ne'
  exact (continuousAt_matrix_inv (g x) hReal).comp_continuousWithinAt
    hG.continuousAt.continuousWithinAt

private theorem hodge_coefficients_continuousOn (g : MetricField) (hG : Continuous g)
    (hInv : ∀ i j, ContinuousOn (fun x => (g x)⁻¹ i j) ClosedBall) (p q : Fin 6) :
    ContinuousOn (fun x => physicalHodgeCoefficient (g x) p q) ClosedBall := by
  simp_rw [physicalHodgeCoefficient_exact.1]
  apply (Real.continuous_sqrt.comp hG.matrix_det).continuousOn.mul
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact ((hInv _ _).mul (hInv _ _)).mul continuousOn_const

private theorem curved_principal_continuousOn (g : MetricField)
    (hInv : ∀ i j, ContinuousOn (fun x => (g x)⁻¹ i j) ClosedBall)
    (hHodge : ∀ p q, ContinuousOn (fun x => physicalHodgeCoefficient (g x) p q) ClosedBall)
    (k j i : Fin 4) : ContinuousOn (fun x => curvedPrincipal (g x) k j i) ClosedBall := by
  refine Fin.cases ?_ (fun r => ?_) k
  · change ContinuousOn (fun x => -((g x)⁻¹ j i)) ClosedBall
    intro x hx
    exact continuous_neg.continuousAt.comp_continuousWithinAt (hInv j i x hx)
  · simp only [curvedPrincipal, Fin.cases_succ]
    apply continuousOn_const.add
    exact continuousOn_finsetSum _ fun p _ => (hHodge (firstPairs r) p).mul continuousOn_const

private theorem lower_correction_continuousOn (g G : MetricField) (ρ : E4 → ℝ)
    (n : Sphere → Fin 4 → ℝ) (hRows : physicalCoefficientRows g ρ G n) (k i : Fin 4) :
    ContinuousOn (fun x => lowerCorrection ρ G x k i) ClosedBall := by
  refine Fin.cases ?_ (fun r => ?_) k
  · simp only [lowerCorrection, Fin.cases_zero]
    apply (hRows.1.continuous.continuousOn.inv₀ (fun x hx => (hRows.2.2.1 x hx).1.ne')).mul
    apply continuousOn_finsetSum
    intro j _
    exact (((hRows.2.1 j i).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  · simpa only [lowerCorrection, Fin.cases_succ] using
      (continuousOn_const : ContinuousOn (fun _ : E4 => (0 : ℝ)) ClosedBall)

theorem the_same_actual_coulomb_color_coefficients_are_continuous_and_have_lower_bounds :
    ExpectedActualCoulombColorCoefficientsAreContinuousAndHaveTheirLowerBound := by
  intro m b g G ρ n hg hPos hRows
  have hG : Continuous g := continuous_pi fun i => continuous_pi fun j => (hg i j).continuous
  have hInvMatrix := inverse_matrix_continuousOn g hG hPos
  have hInv (i j : Fin 4) : ContinuousOn (fun x => (g x)⁻¹ i j) ClosedBall :=
    (continuous_id.matrix_elem i j).comp_continuousOn' hInvMatrix
  have hHodge := hodge_coefficients_continuousOn g hG hInv
  have hLower (c : Fin m) (k : Fin 4) (d : Fin m) (i : Fin 4) :
      ContinuousOn (fun x => lowerColor m ρ G x c k d i) ClosedBall := by
    by_cases h : c = d
    · simpa only [lowerColor, ite_eq_left h] using lower_correction_continuousOn g G ρ n hRows k i
    · simpa only [lowerColor, ite_eq_right h] using
        (continuousOn_const : ContinuousOn (fun _ : E4 => (0 : ℝ)) ClosedBall)
  refine ⟨?_, ?_, hLower, ?_⟩
  · intro c k d j i
    by_cases h : c = d
    · simp only [principalColor, ite_eq_left h, principalError]
      intro x hx
      exact continuousWithinAt_const.sub (curved_principal_continuousOn g hInv hHodge k j i x hx)
    · simpa only [principalColor, ite_eq_right h] using
        (continuousOn_const : ContinuousOn (fun _ : E4 => (0 : ℝ)) ClosedBall)
  · intro c k d j f i x hx
    exact quadratic_color_continuousWithinAt b g ClosedBall x
      (fun p q => hHodge p q x hx) c k d j f i
  · have hEach (t : Fin m × Fin 4 × Fin m × Fin 4) :
        ∃ C : ℝ, ∀ x ∈ ClosedBall, ‖lowerColor m ρ G x t.1 t.2.1 t.2.2.1 t.2.2.2‖ ≤ C := by
      rcases t with ⟨c, k, d, i⟩
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).bddAbove_image
        (hLower c k d i).norm
      exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
    choose M hM using hEach
    obtain ⟨Z, hZ, hUniform⟩ := finite_nonneg_majorant M
    exact ⟨Z, hZ, fun x hx c k d i => (hM (c, k, d, i) x hx).trans (hUniform _)⟩

private theorem on_ball_aeMeasurable (F : E4 → ℝ) (hF : ContinuousOn F ClosedBall) :
    AEMeasurable F μ := by
  classical
  have hS : MeasurableSet Ball := Metric.isOpen_ball.measurableSet
  refine ⟨Ball.piecewise F (fun _ => 0),
    (hF.mono Metric.ball_subset_closedBall).measurable_piecewise continuousOn_const hS, ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hS] with x hx
  simp [hx]

private theorem supported_coefficient_extension (F : E4 → ℝ) (C : ℝ)
    (hF : ContinuousOn F ClosedBall) (hC : 0 ≤ C) (hBound : ∀ x ∈ Ball, ‖F x‖ ≤ C) :
    ∃ coeff : Lp ℝ ⊤ (volume : Measure E4),
      ‖coeff‖ ≤ C ∧ (fun x : E4 => coeff x) =ᵐ[μ] F ∧
        (fun x : E4 => coeff x) =ᵐ[(volume : Measure E4).restrict ClosedBallᶜ] (0 : E4 → ℝ) := by
  have hS : MeasurableSet Ball := Metric.isOpen_ball.measurableSet
  obtain ⟨a, hNorm, hRead, hSupport⟩ :=
    OriginalPhysicalCoulombHasItsSameLocalW16.the_same_local_coefficient_has_its_supported_linfty_extension
      Ball F C hS (on_ball_aeMeasurable F hF) hC
      ((ae_restrict_mem (μ := (volume : Measure E4)) hS).mono hBound)
  exact ⟨a, hNorm, hRead, ae_mono (Measure.restrict_mono (compl_subset_compl.mpr
    Metric.ball_subset_closedBall) le_rfl) hSupport⟩

theorem the_same_actual_coulomb_colors_have_their_supported_lp_extensions :
    ExpectedActualCoulombColorCoefficientsHaveTheirSupportedLpExtensions := by
  intro m b g G ρ n Ebound Qbound hg hPos hRows hEbound hQbound hE hq
  obtain ⟨hECont, hqCont, hZCont, Zbound, hZbound, hZ⟩ :=
    the_same_actual_coulomb_color_coefficients_are_continuous_and_have_lower_bounds
      m b g G ρ n hg hPos hRows
  have hExtE (c : Fin m) (k : Fin 4) (d : Fin m) (j i : Fin 4) :=
    supported_coefficient_extension _ Ebound (hECont c k d j i) hEbound
      (fun x hx => hE x hx c k d j i)
  have hExtZ (c : Fin m) (k : Fin 4) (d : Fin m) (i : Fin 4) :=
    supported_coefficient_extension _ Zbound (hZCont c k d i) hZbound
      (fun x hx => hZ x (Metric.ball_subset_closedBall hx) c k d i)
  have hExtq (c : Fin m) (k : Fin 4) (d : Fin m) (j : Fin 4) (f : Fin m) (i : Fin 4) :=
    supported_coefficient_extension _ Qbound (hqCont c k d j f i) hQbound
      (fun x hx => hq x hx c k d j f i)
  choose E hE' using hExtE
  choose Z hZ' using hExtZ
  choose q hq' using hExtq
  exact ⟨Zbound, E, Z, q, hZbound, hE',
    fun c k d i => ⟨(hZ' c k d i).1, (hZ' c k d i).2.1⟩,
    fun c k d j f i => ⟨(hq' c k d j f i).1, (hq' c k d j f i).2.1⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalCoulombColorRowsHaveTheirActualLocalCoefficients

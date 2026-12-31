import KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots
import KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3600000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakCurvatureKeepsItsActualWeightedEnergy

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall μ MetricField)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
  (weightedBallVolume originalCurvature originalBallCurvatureEnergy)

def actualWeakBallCurvatureEnergy (g : MetricField) (ρ : E4 → ℝ) (F : Curvature 2) : ℝ≥0∞ :=
  ∫⁻ x : E4, ENNReal.ofReal
    ((Real.sqrt (metricTwoSquare (g x)⁻¹ (fun i j => F i j x))) ^ 2) ∂(weightedBallVolume ρ 1)

def ExpectedActualWeakCurvatureKeepsItsWeightedEnergyLimit : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (g : MetricField) (ρ : E4 → ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → ContDiff ℝ ∞ ρ →
    (∀ x ∈ ClosedBall, (g x).PosDef ∧ 0 < ρ x ∧ ρ x = Real.sqrt (g x).det) →
    (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) →
    ∃ E : Curvature 2 → ℝ, Continuous E ∧
      (∀ F, 0 ≤ E F ∧ ENNReal.ofReal (E F) = actualWeakBallCurvatureEnergy g ρ F) ∧
      (∀ (A : Fin 4 → E4 → V) (F : Curvature 2),
        (∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] originalCurvature A i j) →
        ENNReal.ofReal (E F) = originalBallCurvatureEnergy g ρ A 1) ∧
      ∀ (A : ℕ → Fin 4 → E4 → V) (Fₙ : ℕ → Curvature 2) (F : Curvature 2),
        (∀ m i j, (fun x : E4 => Fₙ m i j x) =ᵐ[μ] originalCurvature (A m) i j) →
        Tendsto Fₙ atTop (nhds F) →
        Tendsto (fun m => originalBallCurvatureEnergy g ρ (A m) 1) atTop
          (nhds (actualWeakBallCurvatureEnergy g ρ F)) ∧
        ∀ ε > (0 : ℝ), actualWeakBallCurvatureEnergy g ρ F < ENNReal.ofReal (ε ^ 2) →
          ∀ᶠ m in atTop, originalBallCurvatureEnergy g ρ (A m) 1 < ENNReal.ofReal (ε ^ 2)

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms
  (coordinateTwoSquare the_actual_inverse_gram_perturbs_its_original_form_fiber_norms)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (curvatureSize)
open OriginalUnitBallDensityPreservesItsActualCriticalLpSlots
  (the_same_unit_ball_density_preserves_its_actual_critical_lp_slots)

open private ae_on_actual_closed_ball inverse_entries_continuous_on_closed_ball from
  KnotHolonomy.ProofExecution20261113.OriginalDilationCurvatureHasItsActualCriticalSlots

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩

private abbrev Slot := Fin 4 × Fin 4
private abbrev L₂ := Lp V 2 μ

private def energyWeight (g : MetricField) (ρ : E4 → ℝ) (s t : Slot) (x : E4) : ℝ :=
  (ρ x * (1 / 2 : ℝ)) * (((g x)⁻¹) s.1 t.1 * ((g x)⁻¹) s.2 t.2)

private theorem inverse_gram_entry_bound {H : Matrix (Fin 4) (Fin 4) ℝ}
    (hClose : ∀ i j : Fin 4, |(H - 1) i j| ≤ (1 / 128 : ℝ)) (i j : Fin 4) :
    |H i j| ≤ 2 := by
  have hi := hClose i j
  change |H i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ (1 / 128 : ℝ) at hi
  have hOne : |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  calc
    |H i j| = |(H i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) +
        (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| := by rw [sub_add_cancel]
    _ ≤ |H i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| + |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j| :=
      abs_add_le _ _
    _ ≤ _ := by linarith only [hi, hOne]

private theorem bounded_energy_weights (g : MetricField) (ρ : E4 → ℝ)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) (hρ : ContDiff ℝ ∞ ρ)
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef) (hDensity : ∀ x ∈ ClosedBall, 0 < ρ x)
    (hClose : ∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((g x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) :
    ∀ s t : Slot, MemLp (energyWeight g ρ s t) ∞ μ := by
  have hInverse := inverse_entries_continuous_on_closed_ball g hG hPos
  have hEntry (i j : Fin 4) : ContinuousOn (fun x => ((g x)⁻¹) i j) ClosedBall :=
    (continuous_id.matrix_elem i j).comp_continuousOn' hInverse
  obtain ⟨m, M, hm, hM, hBounds, _⟩ :=
    the_same_unit_ball_density_preserves_its_actual_critical_lp_slots.{0} ρ hρ hDensity
  intro s t
  have hCont : ContinuousOn (energyWeight g ρ s t) ClosedBall :=
    (hρ.continuous.continuousOn.mul continuousOn_const).mul ((hEntry s.1 t.1).mul (hEntry s.2 t.2))
  have hMeas : AEMeasurable (energyWeight g ρ s t) μ :=
    (hCont.mono Metric.ball_subset_closedBall).aemeasurable Metric.isOpen_ball.measurableSet
  apply memLp_top_of_bound hMeas.aestronglyMeasurable (2 * M)
  filter_upwards [ae_on_actual_closed_ball] with x hx
  have hρBound : |ρ x| ≤ M := by
    rw [abs_of_nonneg (hm.le.trans (hBounds x hx).1)]
    exact (hBounds x hx).2
  have hA := inverse_gram_entry_bound (hClose x hx) s.1 t.1
  have hB := inverse_gram_entry_bound (hClose x hx) s.2 t.2
  simp only [energyWeight, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (M * (1 / 2 : ℝ)) * (2 * 2) := by gcongr
    _ = _ := by ring

private abbrev scalarAction : ℝ →L[ℝ] V →L[ℝ] V :=
  ContinuousLinearMap.lsmul ℝ ℝ

private abbrev weightedMultiplier (c : Lp ℝ ∞ μ) : L₂ →L[ℝ] L₂ :=
  scalarAction.holderL μ ∞ 2 2 c

private theorem weighted_inner_read {w : E4 → ℝ} (hw : MemLp w ∞ μ) (a b : L₂) :
    let c := hw.toLp w
    (fun x : E4 => inner ℝ (a x) (weightedMultiplier c b x)) =ᵐ[μ]
      fun x => w x * inner ℝ (a x) (b x) := by
  let c := hw.toLp w
  have hMul : (fun x : E4 => weightedMultiplier c b x) =ᵐ[μ] fun x => c x • b x :=
    scalarAction.coeFn_holder c b
  filter_upwards [hMul, hw.coeFn_toLp] with x hx hc
  change weightedMultiplier c b x = c x • b x at hx
  change c x = w x at hc
  change inner ℝ (a x) (weightedMultiplier c b x) = w x * inner ℝ (a x) (b x)
  rw [hx, hc, real_inner_smul_right]

private theorem fiber_square_nonnegative (H : Matrix (Fin 4) (Fin 4) ℝ)
    (hClose : ∀ i j : Fin 4, |(H - 1) i j| ≤ (1 / 128 : ℝ)) (F : Fin 4 → Fin 4 → V) :
    0 ≤ metricTwoSquare H F := by
  have hDifference :=
    (the_actual_inverse_gram_perturbs_its_original_form_fiber_norms H (1 / 128) (by norm_num) hClose).2 F
  have hCoord : 0 ≤ coordinateTwoSquare F := by unfold coordinateTwoSquare; positivity
  have hLower := (abs_le.mp hDifference).1
  linarith only [hCoord, hLower]

private theorem same_curvature_read_energy (g : MetricField) (ρ : E4 → ℝ)
    (A : Fin 4 → E4 → V) (F : Curvature 2)
    (hRead : ∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] originalCurvature A i j) :
    actualWeakBallCurvatureEnergy g ρ F = originalBallCurvatureEnergy g ρ A 1 := by
  have hAC : weightedBallVolume ρ 1 ≪ μ := withDensity_absolutelyContinuous _ _
  have hAll : ∀ᵐ x ∂μ, ∀ i j, F i j x = originalCurvature A i j x :=
    eventually_all.2 fun i => eventually_all.2 fun j => hRead i j
  unfold actualWeakBallCurvatureEnergy originalBallCurvatureEnergy curvatureSize
  apply lintegral_congr_ae
  filter_upwards [hAC.ae_le hAll] with x hx
  rw [show (fun i j => F i j x) = (fun i j => originalCurvature A i j x) from
    funext fun i => funext fun j => hx i j]

theorem the_same_weak_curvature_keeps_its_actual_weighted_energy_limit :
    ExpectedActualWeakCurvatureKeepsItsWeightedEnergyLimit := by
  intro g ρ hG hρ hGeometry hClose
  have hWeights := bounded_energy_weights g ρ hG hρ (fun x hx => (hGeometry x hx).1)
    (fun x hx => (hGeometry x hx).2.1) hClose
  let c (s t : Slot) := (hWeights s t).toLp (energyWeight g ρ s t)
  let term (F : Curvature 2) (s t : Slot) (x : E4) : ℝ :=
    energyWeight g ρ s t x * inner ℝ (F s.1 s.2 x) (F t.1 t.2 x)
  let E (F : Curvature 2) : ℝ :=
    ∑ s : Slot, ∑ t : Slot, inner ℝ (F s.1 s.2) (weightedMultiplier (c s t) (F t.1 t.2))
  have hSlot (s : Slot) : Continuous (fun F : Curvature 2 => F s.1 s.2) :=
    (continuous_apply s.2).comp (continuous_apply s.1)
  have hE : Continuous E := continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
    (hSlot s).inner ((weightedMultiplier (c s t)).continuous.comp (hSlot t))
  have hTermRead (F : Curvature 2) (s t : Slot) :
      (fun x : E4 => inner ℝ (F s.1 s.2 x) (weightedMultiplier (c s t) (F t.1 t.2) x))
        =ᵐ[μ] term F s t :=
    weighted_inner_read (hWeights s t) (F s.1 s.2) (F t.1 t.2)
  have hTermInt (F : Curvature 2) (s t : Slot) : Integrable (term F s t) μ :=
    (L2.integrable_inner (𝕜 := ℝ) (F s.1 s.2) (weightedMultiplier (c s t) (F t.1 t.2))).congr
      (hTermRead F s t)
  let squareAt (F : Curvature 2) (x : E4) : ℝ := metricTwoSquare (g x)⁻¹ (fun i j => F i j x)
  have hTermSum (F : Curvature 2) (x : E4) :
      (∑ s : Slot, ∑ t : Slot, term F s t x) = ρ x * squareAt F x := by
    simp only [term, energyWeight, squareAt, metricTwoSquare, Fintype.sum_prod_type,
      Finset.mul_sum, mul_assoc]
  have hInt (F : Curvature 2) : Integrable (fun x => ρ x * squareAt F x) μ := by
    have hSum : Integrable (fun x : E4 => ∑ s : Slot, ∑ t : Slot, term F s t x) μ :=
      integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => hTermInt F s t
    exact hSum.congr (Eventually.of_forall (hTermSum F))
  have hEnergyIntegral (F : Curvature 2) : E F = ∫ x : E4, ρ x * squareAt F x ∂μ := by
    calc
      E F = ∑ s : Slot, ∑ t : Slot, ∫ x : E4, term F s t x ∂μ := by
        unfold E
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        rw [L2.inner_def]
        exact integral_congr_ae (hTermRead F s t)
      _ = ∫ x : E4, ∑ s : Slot, ∑ t : Slot, term F s t x ∂μ := by
        rw [integral_finsetSum Finset.univ
          (f := fun s x => ∑ t : Slot, term F s t x)
          (fun s _ => integrable_finsetSum _ fun t _ => hTermInt F s t)]
        exact Finset.sum_congr rfl (fun s _ =>
          (integral_finsetSum Finset.univ (f := fun t => term F s t) (fun t _ => hTermInt F s t)).symm)
      _ = _ := integral_congr_ae (Eventually.of_forall (hTermSum F))
  have hNonnegative (F : Curvature 2) (x : E4) (hx : x ∈ ClosedBall) : 0 ≤ squareAt F x :=
    fiber_square_nonnegative (g x)⁻¹ (hClose x hx) (fun i j => F i j x)
  have hRepresentation (F : Curvature 2) : 0 ≤ E F ∧
      ENNReal.ofReal (E F) = actualWeakBallCurvatureEnergy g ρ F := by
    have hPos : 0 ≤ᵐ[μ] fun x => ρ x * squareAt F x :=
      ae_on_actual_closed_ball.mono fun x hx => mul_nonneg (hGeometry x hx).2.1.le (hNonnegative F x hx)
    refine ⟨by rw [hEnergyIntegral]; exact integral_nonneg_of_ae hPos, ?_⟩
    rw [hEnergyIntegral, ofReal_integral_eq_lintegral_ofReal (hInt F) hPos]
    change (∫⁻ x : E4, ENNReal.ofReal (ρ x * squareAt F x) ∂μ) =
      ∫⁻ x : E4, ENNReal.ofReal ((Real.sqrt (squareAt F x)) ^ 2)
        ∂(μ.withDensity fun x => ENNReal.ofReal (ρ x))
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable μ
      (hρ.continuous.measurable.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply lintegral_congr_ae
    filter_upwards [ae_on_actual_closed_ball] with x hx
    change ENNReal.ofReal (ρ x * squareAt F x) =
      ENNReal.ofReal (ρ x) * ENNReal.ofReal ((Real.sqrt (squareAt F x)) ^ 2)
    rw [Real.sq_sqrt (hNonnegative F x hx), ENNReal.ofReal_mul (hGeometry x hx).2.1.le]
  have hOriginal (A : Fin 4 → E4 → V) (F : Curvature 2)
      (hRead : ∀ i j, (fun x : E4 => F i j x) =ᵐ[μ] originalCurvature A i j) :
      ENNReal.ofReal (E F) = originalBallCurvatureEnergy g ρ A 1 :=
    (hRepresentation F).2.trans (same_curvature_read_energy g ρ A F hRead)
  refine ⟨E, hE, hRepresentation, hOriginal, ?_⟩
  intro A Fₙ F hRead hLimit
  have hECont : Continuous (fun F : Curvature 2 => ENNReal.ofReal (E F)) :=
    ENNReal.continuous_ofReal.comp hE
  have h := (hECont.tendsto F).comp hLimit
  have hOriginalLimit : Tendsto (fun m => originalBallCurvatureEnergy g ρ (A m) 1) atTop
      (𝓝 (actualWeakBallCurvatureEnergy g ρ F)) := by
    rw [← (hRepresentation F).2]
    exact h.congr fun m => hOriginal (A m) (Fₙ m) (hRead m)
  exact ⟨hOriginalLimit, fun _ _ hStrict => hOriginalLimit.eventually_lt tendsto_const_nhds hStrict⟩


end KnotHolonomy.ProofExecution20261113.OriginalWeakCurvatureKeepsItsActualWeightedEnergy

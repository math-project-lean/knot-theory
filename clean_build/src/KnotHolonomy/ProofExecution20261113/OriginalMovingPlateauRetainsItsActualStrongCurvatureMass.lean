import KnotHolonomy.ProofExecution20261113.OriginalGoodBallStrongCurvatureKeepsItsActualEnergy

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalMovingPlateauRetainsItsActualStrongCurvatureMass

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalGoodBallStrongCurvatureKeepsItsActualEnergy (actualPhysicalCurvatureDensity)

def ExpectedActualMovingClosedBallEventuallyAgreesOffItsBoundary : Prop :=
  ∀ (u : ℕ → E4) (uLim : E4) (r : ℝ) (K : Set E4),
    Tendsto u atTop (𝓝 uLim) →
    ∀ᵐ x ∂(volume : Measure E4).restrict K,
      ∀ᶠ n in atTop, x ∈ Metric.closedBall (u n) r ↔ x ∈ Metric.closedBall uLim r

def ExpectedActualStrongNativeCurvatureControlsItsAbsolutePhysicalEnergyError : Prop :=
  ∀ (K : Set E4), IsCompact K →
  ∀ (F : ℕ → E4 → Fin 4 → Fin 4 → V) (L : E4 → Fin 4 → Fin 4 → V)
    (H : ℕ → MetricField) (d : ℕ → E4 → ℝ),
    let ν : Measure E4 := volume.restrict K
    let f := fun n x => actualPhysicalCurvatureDensity (d n x) (H n x) (F n x)
    let ℓ := fun x => coordinateTwoSquare (L x)
    (∀ n, AEStronglyMeasurable (d n) ν) →
    (∀ n i j, AEStronglyMeasurable (fun x => H n x i j) ν) →
    (∀ n, ∀ᵐ x ∂ν, 0 ≤ d n x ∧ d n x ≤ 2 ∧ ∀ i j, |H n x i j| ≤ 2) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K,
      |d n x - 1| ≤ ε ∧ ∀ i j, |H n x i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ ε) →
    (∀ n i j, MemLp (fun x => F n x i j) 2 ν) →
    (∀ i j, MemLp (fun x => L x i j) 2 ν) →
    (∀ i j, Tendsto (fun n => eLpNorm (fun x => F n x i j - L x i j) 2 ν) atTop (𝓝 0)) →
    (∀ n, Integrable (f n) ν) ∧ Integrable ℓ ν ∧
    Tendsto (fun n => ∫ x, ‖f n x - ℓ x‖ ∂ν) atTop (𝓝 0)

def ExpectedActualMovingPlateauKeepsItsSamePositiveNativeMass : Prop :=
  ∀ (K : Set E4) (u : ℕ → E4) (uLim : E4) (r α : ℝ)
    (F : ℕ → E4 → Fin 4 → Fin 4 → V) (L : E4 → Fin 4 → Fin 4 → V)
    (H : ℕ → MetricField) (d : ℕ → E4 → ℝ),
    let ν : Measure E4 := volume.restrict K
    let P := fun n => Metric.closedBall (u n) r
    let PLim := Metric.closedBall uLim r
    let f := fun n x => actualPhysicalCurvatureDensity (d n x) (H n x) (F n x)
    let ℓ := fun x => coordinateTwoSquare (L x)
    IsCompact K → 0 < α → Tendsto u atTop (𝓝 uLim) →
    (∀ n, P n ⊆ K) → PLim ⊆ K →
    (∀ n, Integrable (f n) ν) → Integrable ℓ ν →
    Tendsto (fun n => ∫ x, ‖f n x - ℓ x‖ ∂ν) atTop (𝓝 0) →
    (∀ᶠ n in atTop, (∫ x in P n, f n x) = α) →
    Tendsto (fun n => ∫ x in P n, f n x) atTop (𝓝 (∫ x in PLim, ℓ x)) ∧
    (∫ x in PLim, ℓ x) = α ∧
    ¬ (∀ᵐ x ∂(volume : Measure E4).restrict PLim, ∀ i j, L x i j = 0)

set_option Elab.async false
set_option maxRecDepth 4096

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

-- The actual B1939 first object supplies these private estimates and integral identities.
local macro "b1939%" helper:ident : term => do
  let parent : Lean.Name := `KnotHolonomy.ProofExecution20261113.OriginalGoodBallStrongCurvatureKeepsItsActualEnergy
  return Lean.mkIdent (Lean.mkPrivateNameCore parent (parent ++ helper.getId))

theorem the_actual_moving_closed_ball_eventually_agrees_off_its_boundary :
    ExpectedActualMovingClosedBallEventuallyAgreesOffItsBoundary := by
  intro u uLim r K hu
  let ν : Measure E4 := volume.restrict K
  have hSphere : ν (Metric.sphere uLim r) = 0 :=
    le_antisymm
      ((Measure.restrict_le_self (μ := (volume : Measure E4)) (s := K) _).trans_eq
        (Measure.addHaar_sphere (volume : Measure E4) uLim r))
      bot_le
  have hOff : ∀ᵐ x ∂ν, dist x uLim ≠ r := ae_iff.mpr (by
    simpa only [not_not, ← Metric.mem_sphere, Set.ofPred_mem_eq] using hSphere)
  filter_upwards [hOff] with x hx
  have hDist : Tendsto (fun n => dist x (u n)) atTop (𝓝 (dist x uLim)) :=
    ((continuous_const.dist continuous_id : Continuous (fun y : E4 => dist x y)).tendsto uLim).comp hu
  rcases lt_or_gt_of_ne hx with hi | ho
  · filter_upwards [hDist.eventually_lt_const hi] with n hn
    simp only [Metric.mem_closedBall, hn.le, hi.le]
  · filter_upwards [hDist.eventually_const_lt ho] with n hn
    simp only [Metric.mem_closedBall, not_le_of_gt hn, not_le_of_gt ho]

private theorem squared_norm_difference_le (a b : V) :
    ‖‖a‖ ^ 2 - ‖b‖ ^ 2‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  rw [Real.norm_eq_abs, show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)

private theorem l2_norm_product_bound {ν : Measure E4} (u v : E4 → V)
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    (∫ x, ‖u x‖ * ‖v x‖ ∂ν) ≤ ‖hu.toLp u‖ * ‖hv.toLp v‖ := by
  have hu' : MemLp u (ENNReal.ofReal (2 : ℝ)) ν := by simpa using hu
  have hv' : MemLp v (ENNReal.ofReal (2 : ℝ)) ν := by simpa using hv
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hu' hv'
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hAbsU : |‖hu.toLp u‖| = ‖hu.toLp u‖ := by
    simp only [Lp.norm_toLp, abs_of_nonneg ENNReal.toReal_nonneg]
  have hAbsV : |‖hv.toLp v‖| = ‖hv.toLp v‖ := by
    simp only [Lp.norm_toLp, abs_of_nonneg ENNReal.toReal_nonneg]
  simpa only [(b1939% integral_slot_square) u hu, (b1939% integral_slot_square) v hv,
    Real.sqrt_sq_eq_abs, hAbsU, hAbsV] using h

private theorem slot_square_error_integrable {ν : Measure E4} (u v : E4 → V)
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    Integrable (fun x => ‖‖u x‖ ^ 2 - ‖v x‖ ^ 2‖) ν :=
  ((hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).sub
    (hv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))).norm

private theorem strong_l2_slot_absolute_square_error {ν : Measure E4}
    (u : ℕ → E4 → V) (v : E4 → V)
    (hu : ∀ n, MemLp (u n) 2 ν) (hv : MemLp v 2 ν)
    (hStrong : Tendsto (fun n => eLpNorm (fun x => u n x - v x) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖‖u n x‖ ^ 2 - ‖v x‖ ^ 2‖ ∂ν) atTop (𝓝 0) := by
  let a (n : ℕ) : Lp V 2 ν := (hu n).toLp (u n)
  let b : Lp V 2 ν := hv.toLp v
  have hab : Tendsto a atTop (𝓝 b) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).2 hStrong
  have hDist : Tendsto (fun n => ‖a n - b‖) atTop (𝓝 0) := by
    have h := hab.dist (tendsto_const_nhds (x := b))
    rw [dist_self] at h
    simpa only [dist_eq_norm] using h
  have hProd : Tendsto (fun n => ‖a n - b‖ * (‖a n‖ + ‖b‖)) atTop (𝓝 0) := by
    have hNorm : Tendsto (fun n => ‖a n‖) atTop (𝓝 ‖b‖) :=
      ((continuous_norm (E := Lp V 2 ν)).tendsto b).comp hab
    simpa only [zero_mul] using hDist.mul (hNorm.add (tendsto_const_nhds (x := ‖b‖)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hProd
    (fun n => integral_nonneg (fun _ => norm_nonneg _)) fun n => ?_
  have hDiff : MemLp (fun x => u n x - v x) 2 ν := (hu n).sub hv
  have hIntU : Integrable (fun x => ‖u n x - v x‖ * ‖u n x‖) ν :=
    hDiff.norm.integrable_mul (hu n).norm
  have hIntV : Integrable (fun x => ‖u n x - v x‖ * ‖v x‖) ν :=
    hDiff.norm.integrable_mul hv.norm
  have hUNorm := l2_norm_product_bound (fun x => u n x - v x) (u n) hDiff (hu n)
  have hVNorm := l2_norm_product_bound (fun x => u n x - v x) v hDiff hv
  have hDiffRep : hDiff.toLp (fun x => u n x - v x) = a n - b := (hu n).toLp_sub hv
  calc
    _ ≤ ∫ x, (‖u n x - v x‖ * ‖u n x‖ + ‖u n x - v x‖ * ‖v x‖) ∂ν :=
      integral_mono (slot_square_error_integrable (u n) v (hu n) hv) (hIntU.add hIntV)
        (fun x => (squared_norm_difference_le (u n x) (v x)).trans_eq (mul_add _ _ _))
    _ = (∫ x, ‖u n x - v x‖ * ‖u n x‖ ∂ν) + (∫ x, ‖u n x - v x‖ * ‖v x‖ ∂ν) :=
      integral_add hIntU hIntV
    _ ≤ ‖a n - b‖ * ‖a n‖ + ‖a n - b‖ * ‖b‖ := by
      rw [hDiffRep] at hUNorm hVNorm
      exact add_le_add hUNorm hVNorm
    _ = _ := (mul_add _ _ _).symm

private theorem strong_l2_coordinate_absolute_square_error {ν : Measure E4}
    (F : ℕ → E4 → Fin 4 → Fin 4 → V) (L : E4 → Fin 4 → Fin 4 → V)
    (hF : ∀ n i j, MemLp (fun x => F n x i j) 2 ν) (hL : ∀ i j, MemLp (fun x => L x i j) 2 ν)
    (hStrong : ∀ i j, Tendsto (fun n => eLpNorm (fun x => F n x i j - L x i j) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖coordinateTwoSquare (F n x) - coordinateTwoSquare (L x)‖ ∂ν)
      atTop (𝓝 0) := by
  let err (n : ℕ) (i j : Fin 4) (x : E4) := ‖‖F n x i j‖ ^ 2 - ‖L x i j‖ ^ 2‖
  have hRow (i j : Fin 4) : Tendsto (fun n => ∫ x, err n i j x ∂ν) atTop (𝓝 0) :=
    strong_l2_slot_absolute_square_error (fun n x => F n x i j) (fun x => L x i j)
      (fun n => hF n i j) (hL i j) (hStrong i j)
  have hSum : Tendsto (fun n => (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, err n i j x ∂ν)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, mul_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => hRow i j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun n => integral_nonneg (fun _ => norm_nonneg _)) fun n => ?_
  have hErr (i j : Fin 4) : Integrable (err n i j) ν :=
    slot_square_error_integrable (fun x => F n x i j) (fun x => L x i j) (hF n i j) (hL i j)
  have hSumJ (i : Fin 4) : Integrable (fun x => ∑ j : Fin 4, err n i j x) ν :=
    integrable_finsetSum _ fun j _ => hErr i j
  have hDiff : Integrable (fun x => coordinateTwoSquare (F n x) - coordinateTwoSquare (L x)) ν :=
    ((b1939% coordinate_square_integrable) (F n) (hF n)).sub
      ((b1939% coordinate_square_integrable) L hL)
  calc
    _ ≤ ∫ x, (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, err n i j x ∂ν := by
      refine integral_mono hDiff.norm
        ((integrable_finsetSum Finset.univ fun i _ => hSumJ i).const_mul _) fun x => ?_
      simp only [coordinateTwoSquare, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), ← Finset.sum_sub_distrib]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ?_
      exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ Finset.univ
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hSumJ i)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ (fun j _ => hErr i j)

private theorem relative_density_absolute_error_tendsto {ν : Measure E4}
    (f g : ℕ → E4 → ℝ) (m : ℝ)
    (hf : ∀ n, Integrable (f n) ν) (hg : ∀ n, Integrable (g n) ν)
    (hFlat : Tendsto (fun n => ∫ x, g n x ∂ν) atTop (𝓝 m))
    (hRelative : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n in atTop,
      ∀ᵐ x ∂ν, ‖f n x - g n x‖ ≤ (97 * η) * g n x) :
    Tendsto (fun n => ∫ x, ‖f n x - g n x‖ ∂ν) atTop (𝓝 0) := by
  let B := |m| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hMassLt : m < B := by dsimp [B]; linarith [le_abs_self m]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := min 1 (ε / (194 * B))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hSmall : (97 * η) * B ≤ ε / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 194 * B)).mp (min_le_right 1 (ε / (194 * B)))
    calc
      (97 * η) * B = (η * (194 * B)) / 2 := by ring
      _ ≤ ε / 2 := div_le_div_of_nonneg_right h (by norm_num)
  filter_upwards [hRelative η hη hη₁, (tendsto_order.mp hFlat).2 B hMassLt] with n hn hBn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫ x, (97 * η) * g n x ∂ν :=
      integral_mono_ae ((hf n).sub (hg n)).norm ((hg n).const_mul _) hn
    _ = (97 * η) * (∫ x, g n x ∂ν) := integral_const_mul _ _
    _ ≤ (97 * η) * B := mul_le_mul_of_nonneg_left hBn.le (by positivity)
    _ < ε := hSmall.trans_lt (half_lt_self hε)

theorem the_actual_strong_native_curvature_controls_its_absolute_physical_energy_error :
    ExpectedActualStrongNativeCurvatureControlsItsAbsolutePhysicalEnergyError := by
  intro K hK F L H d ν f ℓ hd hH hBound hClose hF hL hStrong
  let g (n : ℕ) (x : E4) := coordinateTwoSquare (F n x)
  have hf : ∀ n, Integrable (f n) ν := fun n =>
    (b1939% physical_density_integrable) (d n) (H n) (F n) (hd n) (hH n) (hF n) (hBound n)
  have hg : ∀ n, Integrable (g n) ν := fun n => (b1939% coordinate_square_integrable) (F n) (hF n)
  have hℓ : Integrable ℓ ν := (b1939% coordinate_square_integrable) L hL
  refine ⟨hf, hℓ, ?_⟩
  have hRelative (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) : ∀ᶠ n in atTop,
      ∀ᵐ x ∂ν, ‖f n x - g n x‖ ≤ (97 * η) * g n x := by
    filter_upwards [hClose η hη] with n hn
    filter_upwards [hBound n, ae_restrict_mem (μ := (volume : Measure E4)) hK.measurableSet] with x hx hxK
    simpa only [Real.norm_eq_abs, f, g] using
      (b1939% physical_coordinate_error) (d n x) (H n x) (F n x) η hx.1 hx.2.1 hη.le hη₁
        (hn x hxK).1 (hn x hxK).2
  have hPhys := relative_density_absolute_error_tendsto f g (∫ x, ℓ x ∂ν) hf hg
    ((b1939% coordinate_squares_tendsto) F L hF hL hStrong) hRelative
  have hFlat := strong_l2_coordinate_absolute_square_error F L hF hL hStrong
  have hBoth : Tendsto
      (fun n => (∫ x, ‖f n x - g n x‖ ∂ν) + (∫ x, ‖g n x - ℓ x‖ ∂ν)) atTop (𝓝 0) := by
    simpa only [add_zero] using hPhys.add hFlat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBoth
    (fun n => integral_nonneg (fun _ => norm_nonneg _)) fun n => ?_
  have h₁ : Integrable (fun x => ‖f n x - g n x‖) ν := ((hf n).sub (hg n)).norm
  have h₂ : Integrable (fun x => ‖g n x - ℓ x‖) ν := ((hg n).sub hℓ).norm
  rw [← integral_add h₁ h₂]
  apply integral_mono ((hf n).sub hℓ).norm (h₁.add h₂)
  intro x
  change ‖f n x - ℓ x‖ ≤ ‖f n x - g n x‖ + ‖g n x - ℓ x‖
  rw [← sub_add_sub_cancel (f n x) (g n x) (ℓ x)]
  exact norm_add_le _ _

private theorem moving_set_integral_tendsto {ν : Measure E4} (P : ℕ → Set E4)
    (PLim : Set E4) (hP : ∀ n, MeasurableSet (P n)) (hPLim : MeasurableSet PLim)
    (ℓ : E4 → ℝ) (hℓ : Integrable ℓ ν)
    (hAgree : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, x ∈ P n ↔ x ∈ PLim) :
    Tendsto (fun n => ∫ x in P n, ℓ x ∂ν) atTop (𝓝 (∫ x in PLim, ℓ x ∂ν)) := by
  have hDCT : Tendsto (fun n => ∫ x, (P n).indicator ℓ x ∂ν) atTop
      (𝓝 (∫ x, PLim.indicator ℓ x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ℓ x‖)
      (fun n => (hℓ.indicator (hP n)).aestronglyMeasurable) hℓ.norm
      (fun n => Eventually.of_forall fun x => norm_indicator_le_norm_self ℓ x) ?_
    filter_upwards [hAgree] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    by_cases h : x ∈ PLim
    · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hn.mpr h)]
    · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hp => h (hn.mp hp))]
  rw [integral_indicator hPLim] at hDCT
  exact hDCT.congr' (Eventually.of_forall fun n => integral_indicator (hP n))

theorem the_same_actual_moving_plateau_keeps_its_positive_native_mass :
    ExpectedActualMovingPlateauKeepsItsSamePositiveNativeMass := by
  intro K u uLim r α F L H d ν P PLim f ℓ _hK hα hu hP hPLim hf hℓ hAbs hMass
  have hAgree : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, x ∈ P n ↔ x ∈ PLim :=
    the_actual_moving_closed_ball_eventually_agrees_off_its_boundary u uLim r K hu
  have hMoving : Tendsto (fun n => ∫ x in P n, ℓ x ∂ν) atTop (𝓝 (∫ x in PLim, ℓ x ∂ν)) :=
    moving_set_integral_tendsto P PLim (fun _ => Metric.isClosed_closedBall.measurableSet)
      Metric.isClosed_closedBall.measurableSet ℓ hℓ hAgree
  have hMovingError : Tendsto
      (fun n => ‖(∫ x in P n, f n x ∂ν) - (∫ x in P n, ℓ x ∂ν)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAbs
      (fun n => norm_nonneg _) fun n => ?_
    rw [← integral_sub (hf n).restrict hℓ.restrict]
    calc
      _ ≤ ∫ x in P n, ‖f n x - ℓ x‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖f n x - ℓ x‖ ∂ν :=
        integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun _ => norm_nonneg _) ((hf n).sub hℓ).norm
  have hSigned : Tendsto (fun n => (∫ x in P n, f n x ∂ν) - (∫ x in P n, ℓ x ∂ν))
      atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hMovingError)
  have hCombined := hSigned.add hMoving
  rw [zero_add, Measure.restrict_restrict_of_subset hPLim] at hCombined
  have hLimit : Tendsto (fun n => ∫ x in P n, f n x) atTop (𝓝 (∫ x in PLim, ℓ x)) := by
    refine hCombined.congr' (Eventually.of_forall fun n => ?_)
    rw [sub_add_cancel, Measure.restrict_restrict_of_subset (hP n)]
  have hConstant : Tendsto (fun n => ∫ x in P n, f n x) atTop (𝓝 α) :=
    tendsto_const_nhds.congr' (hMass.mono fun _ hn => hn.symm)
  have hEq := tendsto_nhds_unique hLimit hConstant
  refine ⟨hLimit, hEq, ?_⟩
  intro hZero
  have hZeroMass : (∫ x in PLim, ℓ x) = 0 := by
    calc
      _ = ∫ _ : E4 in PLim, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hZero] with x hx
        simp only [ℓ, coordinateTwoSquare, hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
          Finset.sum_const_zero, mul_zero]
      _ = 0 := integral_zero E4 ℝ

  exact hα.ne' (hEq.symm.trans hZeroMass)

end KnotHolonomy.ProofExecution20261113.OriginalMovingPlateauRetainsItsActualStrongCurvatureMass

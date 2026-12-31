import KnotHolonomy.ProofExecution20261113.OriginalGoodBallHolderGivesItsActualStrongCurvature
import KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingHasItsActualPhysicalStageMargins

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5200000

namespace KnotHolonomy.ProofExecution20261113.OriginalGoodBallStrongCurvatureKeepsItsActualEnergy

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare coordinateTwoSquare)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead)

def ActualAlternatingCurvature (F : Fin 4 → Fin 4 → V) : Prop :=
  ∀ i j, F j i = -F i j

def actualPhysicalCurvatureDensity (d : ℝ) (H : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 4 → Fin 4 → V) : ℝ :=
  d * (Real.sqrt (metricTwoSquare H F)) ^ 2

def ExpectedActualSixStrongCurvatureRowsGiveTheirNativeL2Limit : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (P : Set E4), IsCompact P →
  ∀ (F : ℕ → E4 → Fin 4 → Fin 4 → V) (L : E4 → Fin 4 → Fin 4 → V),
    let ν : Measure E4 := volume.restrict P
    let f := fun n c p x => colorRead b c (nativePairRead (F n x) p)
    let l := fun c p x => colorRead b c (nativePairRead (L x) p)
    (∀ n, ∀ᵐ x ∂ν, ActualAlternatingCurvature (F n x)) →
    (∀ᵐ x ∂ν, ActualAlternatingCurvature (L x)) →
    (∀ n c p, MemLp (f n c p) 6 ν) →
    (∀ c p, MemLp (l c p) 6 ν) →
    (∀ c p, Tendsto (fun n => eLpNorm (fun x => f n c p x - l c p x) 6 ν)
      atTop (𝓝 0)) →
    ∀ i j, (∀ n, MemLp (fun x => F n x i j) 2 ν) ∧
      MemLp (fun x => L x i j) 2 ν ∧
      Tendsto (fun n => eLpNorm (fun x => F n x i j - L x i j) 2 ν) atTop (𝓝 0)

def ExpectedActualNativeL2CurvatureKeepsItsPhysicalEnergyLimit : Prop :=
  ∀ (P : Set E4), IsCompact P →
  ∀ (F : ℕ → E4 → Fin 4 → Fin 4 → V) (L : E4 → Fin 4 → Fin 4 → V)
    (H : ℕ → MetricField) (d : ℕ → E4 → ℝ),
    let ν : Measure E4 := volume.restrict P
    (∀ n, AEStronglyMeasurable (d n) ν) →
    (∀ n i j, AEStronglyMeasurable (fun x => H n x i j) ν) →
    (∀ n, ∀ᵐ x ∂ν, 0 ≤ d n x ∧ d n x ≤ 2 ∧ ∀ i j, |H n x i j| ≤ 2) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ P,
      |d n x - 1| ≤ ε ∧ ∀ i j, |H n x i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ ε) →
    (∀ n i j, MemLp (fun x => F n x i j) 2 ν) →
    (∀ i j, MemLp (fun x => L x i j) 2 ν) →
    (∀ i j, Tendsto (fun n => eLpNorm (fun x => F n x i j - L x i j) 2 ν) atTop (𝓝 0)) →
    (∀ n, Integrable (fun x => actualPhysicalCurvatureDensity (d n x) (H n x) (F n x)) ν) ∧
    Integrable (fun x => coordinateTwoSquare (L x)) ν ∧
    Tendsto (fun n => ∫ x, actualPhysicalCurvatureDensity (d n x) (H n x) (F n x) ∂ν)
      atTop (𝓝 (∫ x, coordinateTwoSquare (L x) ∂ν))

def ExpectedActualProtectedSixRowsRetainPositiveMassInTheSameLimit : Prop :=
  ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (P : Set E4), IsCompact P →
  ∀ (F : ℕ → E4 → Fin 4 → Fin 4 → V) (L : E4 → Fin 4 → Fin 4 → V)
    (H : ℕ → MetricField) (d : ℕ → E4 → ℝ) (α : ℝ),
    let ν : Measure E4 := volume.restrict P
    let f := fun n c p x => colorRead b c (nativePairRead (F n x) p)
    let l := fun c p x => colorRead b c (nativePairRead (L x) p)
    0 < α →
    (∀ n, ∀ᵐ x ∂ν, ActualAlternatingCurvature (F n x)) →
    (∀ᵐ x ∂ν, ActualAlternatingCurvature (L x)) →
    (∀ n c p, MemLp (f n c p) 6 ν) →
    (∀ c p, MemLp (l c p) 6 ν) →
    (∀ c p, Tendsto (fun n => eLpNorm (fun x => f n c p x - l c p x) 6 ν)
      atTop (𝓝 0)) →
    (∀ n, AEStronglyMeasurable (d n) ν) →
    (∀ n i j, AEStronglyMeasurable (fun x => H n x i j) ν) →
    (∀ n, ∀ᵐ x ∂ν, 0 ≤ d n x ∧ d n x ≤ 2 ∧ ∀ i j, |H n x i j| ≤ 2) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ P,
      |d n x - 1| ≤ ε ∧ ∀ i j, |H n x i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ ε) →
    (∀ᶠ n in atTop, (∫ x, actualPhysicalCurvatureDensity (d n x) (H n x) (F n x) ∂ν) = α) →
    (∫ x, coordinateTwoSquare (L x) ∂ν) = α ∧
    ¬ (∀ᵐ x ∂ν, ∀ i j, L x i j = 0)

set_option Elab.async false
set_option maxRecDepth 4096

open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (the_same_actual_color_reads_preserve_the_original_adjoint_values)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms
  (Gram the_actual_inverse_gram_perturbs_its_original_form_fiber_norms)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def StrongL2Rows (ν : Measure E4) (u : ℕ → E4 → V) (v : E4 → V) : Prop :=
  (∀ n, MemLp (u n) 2 ν) ∧ MemLp v 2 ν ∧
    Tendsto (fun n => eLpNorm (fun x => u n x - v x) 2 ν) atTop (𝓝 0)

private theorem strong_l2_congr {ν : Measure E4} {u w : ℕ → E4 → V} {v z : E4 → V}
    (h : StrongL2Rows ν u v) (hSeq : ∀ n, u n =ᵐ[ν] w n) (hLim : v =ᵐ[ν] z) :
    StrongL2Rows ν w z := by
  refine ⟨fun n => (h.1 n).ae_eq (hSeq n), h.2.1.ae_eq hLim, ?_⟩
  exact h.2.2.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae ((hSeq n).sub hLim))

private theorem strong_l2_neg {ν : Measure E4} {u : ℕ → E4 → V} {v : E4 → V}
    (h : StrongL2Rows ν u v) : StrongL2Rows ν (fun n x => -u n x) (fun x => -v x) := by
  refine ⟨fun n => (h.1 n).neg, h.2.1.neg, ?_⟩
  refine h.2.2.congr' (Eventually.of_forall fun n => ?_)
  change eLpNorm (fun x => u n x - v x) 2 ν = eLpNorm (fun x => -u n x - -v x) 2 ν
  rw [show (fun x => -u n x - -v x) = -(fun x => u n x - v x) by
    funext x
    simp only [Pi.neg_apply]
    abel, eLpNorm_neg]

private theorem scalar_strong_l2_of_strong_l6 {ν : Measure E4} [IsFiniteMeasure ν]
    (u : ℕ → E4 → ℝ) (v : E4 → ℝ) (hu : ∀ n, MemLp (u n) 6 ν) (hv : MemLp v 6 ν)
    (h : Tendsto (fun n => eLpNorm (fun x => u n x - v x) 6 ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => u n x - v x) 2 ν) atTop (𝓝 0) := by
  let C := ν Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)
  have hC : C ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h' : Tendsto (fun n => eLpNorm (fun x => u n x - v x) 6 ν * C) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using ((ENNReal.continuous_mul_const hC).tendsto 0).comp h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => bot_le)
    (fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) ((hu n).sub hv).aestronglyMeasurable)

private def basisInsert {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (c : Fin m) : ℝ →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (b c)

private theorem basis_l2_reads {ν : Measure E4} {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (v : E4 → V)
    (hv : ∀ c, MemLp (fun x => colorRead b c (v x)) 2 ν) :
    (fun x : E4 => (∑ c, (basisInsert b c).compLpL 2 ν ((hv c).toLp (fun x => colorRead b c (v x))) :
      Lp V 2 ν) x) =ᵐ[ν] v := by
  let a (c : Fin m) : Lp ℝ 2 ν := (hv c).toLp (fun x => colorRead b c (v x))
  let w (c : Fin m) : Lp V 2 ν := (basisInsert b c).compLpL 2 ν (a c)
  have hSlots (c : Fin m) : (fun x : E4 => w c x) =ᵐ[ν] fun x => colorRead b c (v x) • b c := by
    filter_upwards [(basisInsert b c).coeFn_compLpL (a c), (hv c).coeFn_toLp] with x hx hRead
    change w c x = basisInsert b c (a c x) at hx
    change a c x = colorRead b c (v x) at hRead
    rw [hx, hRead]
    rfl
  change (fun x : E4 => (∑ c, w c) x) =ᵐ[ν] v
  filter_upwards [Lp.coeFn_finsetSum Finset.univ w, ae_all_iff.mpr hSlots] with x hx hRead
  have hBasis := (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1
  calc
    (∑ c, w c) x = ∑ c, w c x := by simpa only [Finset.sum_apply] using hx
    _ = ∑ c, colorRead b c (v x) • b c := Finset.sum_congr rfl fun c _ => hRead c
    _ = v x := hBasis (v x)

private theorem strong_native_row_of_colors {ν : Measure E4} [IsFiniteMeasure ν] {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ V) (u : ℕ → E4 → V) (v : E4 → V)
    (hu : ∀ n c, MemLp (fun x => colorRead b c (u n x)) 6 ν)
    (hv : ∀ c, MemLp (fun x => colorRead b c (v x)) 6 ν)
    (h : ∀ c, Tendsto (fun n => eLpNorm (fun x => colorRead b c (u n x) - colorRead b c (v x)) 6 ν)
      atTop (𝓝 0)) : StrongL2Rows ν u v := by
  let hu₂ (n : ℕ) (c : Fin m) := (hu n c).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 6)
  let hv₂ (c : Fin m) := (hv c).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 6)
  let A (n : ℕ) : Lp V 2 ν :=
    ∑ c, (basisInsert b c).compLpL 2 ν ((hu₂ n c).toLp (fun x => colorRead b c (u n x)))
  let B : Lp V 2 ν :=
    ∑ c, (basisInsert b c).compLpL 2 ν ((hv₂ c).toLp (fun x => colorRead b c (v x)))
  have hAR (n : ℕ) : (fun x : E4 => A n x) =ᵐ[ν] u n := basis_l2_reads b (u n) (hu₂ n)
  have hBR : (fun x : E4 => B x) =ᵐ[ν] v := basis_l2_reads b v hv₂
  have huMem (n : ℕ) : MemLp (u n) 2 ν := (Lp.memLp (A n)).ae_eq (hAR n)
  have hvMem : MemLp v 2 ν := (Lp.memLp B).ae_eq hBR
  have hA (n : ℕ) : (huMem n).toLp (u n) = A n :=
    Lp.ext ((huMem n).coeFn_toLp.trans (hAR n).symm)
  have hB : hvMem.toLp v = B := Lp.ext (hvMem.coeFn_toLp.trans hBR.symm)
  have hAB : Tendsto A atTop (𝓝 B) := by
    refine tendsto_finsetSum _ fun c _ => ?_
    have hScalar := scalar_strong_l2_of_strong_l6
      (fun n x => colorRead b c (u n x)) (fun x => colorRead b c (v x))
      (fun n => hu n c) (hv c) (h c)
    have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n x => colorRead b c (u n x)) (fun n => hu₂ n c)
      (fun x => colorRead b c (v x)) (hv₂ c)).2 hScalar
    exact ((basisInsert b c).compLpL 2 ν).continuous.continuousAt.tendsto.comp hLp
  refine ⟨huMem, hvMem, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u huMem v hvMem).1 ?_⟩
  simpa only [hA, hB] using hAB

private theorem pair_indices_cover (i j : Fin 4) :
    i = j ∨ (∃ p, pairFirst p = i ∧ pairSecond p = j) ∨ (∃ p, pairFirst p = j ∧ pairSecond p = i) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem alternating_diagonal (F : Fin 4 → Fin 4 → V) (h : ActualAlternatingCurvature F)
    (i : Fin 4) : F i i = 0 := by
  have hTwo : (2 : ℝ) • F i i = 0 := by
    rw [two_smul]
    nth_rw 1 [h i i]
    simp
  exact (smul_eq_zero.mp hTwo).resolve_left (by norm_num)

theorem the_actual_six_strong_curvature_rows_give_their_native_l2_limit :
    ExpectedActualSixStrongCurvatureRowsGiveTheirNativeL2Limit := by
  intro m b P hP F L ν f l hAltF hAltL hf hl hStrong i j
  let _ : IsFiniteMeasure ν := ⟨by
    change ((volume : Measure E4).restrict P) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hP.measure_lt_top⟩
  have hRow (p : Fin 6) : StrongL2Rows ν
      (fun n x => nativePairRead (F n x) p) (fun x => nativePairRead (L x) p) :=
    strong_native_row_of_colors b (fun n x => nativePairRead (F n x) p)
      (fun x => nativePairRead (L x) p) (fun n c => hf n c p) (fun c => hl c p) (fun c => hStrong c p)
  change StrongL2Rows ν (fun n x => F n x i j) (fun x => L x i j)
  rcases pair_indices_cover i j with rfl | ⟨p, hp, hq⟩ | ⟨p, hp, hq⟩
  · have hZero : StrongL2Rows ν (fun _ _ => 0) (fun _ => 0) := by
      refine ⟨fun _ => MemLp.zero, MemLp.zero, ?_⟩
      have hz : eLpNorm (fun _ : E4 => (0 : V)) 2 ν = 0 := eLpNorm_zero
      simpa only [sub_self, hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    exact strong_l2_congr hZero
      (fun n => (hAltF n).mono fun x hx => (alternating_diagonal (F n x) hx i).symm)
      (hAltL.mono fun x hx => (alternating_diagonal (L x) hx i).symm)
  · simpa only [nativePairRead, hp, hq] using hRow p
  · have hForward : StrongL2Rows ν (fun n x => F n x j i) (fun x => L x j i) := by
      simpa only [nativePairRead, hp, hq] using hRow p
    exact strong_l2_congr (strong_l2_neg hForward)
      (fun n => (hAltF n).mono fun _ hx => (hx j i).symm)
      (hAltL.mono fun _ hx => (hx j i).symm)


private theorem coordinate_square_nonnegative (F : Fin 4 → Fin 4 → V) :
    0 ≤ coordinateTwoSquare F := by
  unfold coordinateTwoSquare
  positivity

private theorem coordinate_square_integrable {ν : Measure E4} (F : E4 → Fin 4 → Fin 4 → V)
    (hF : ∀ i j, MemLp (fun x => F x i j) 2 ν) :
    Integrable (fun x => coordinateTwoSquare (F x)) ν := by
  exact (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    (hF i j).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul (1 / 2 : ℝ)

private theorem integral_slot_square {ν : Measure E4} (f : E4 → V) (hf : MemLp f 2 ν) :
    (∫ x, ‖f x‖ ^ 2 ∂ν) = ‖hf.toLp f‖ ^ 2 := by
  let a : Lp V 2 ν := hf.toLp f
  calc
    _ = ∫ x, inner ℝ (a x) (a x) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      change a x = f x at hx
      rw [hx]
      exact (real_inner_self_eq_norm_sq (f x)).symm
    _ = inner ℝ a a := (L2.inner_def a a).symm
    _ = _ := real_inner_self_eq_norm_sq a

private theorem integral_coordinate_square {ν : Measure E4} (F : E4 → Fin 4 → Fin 4 → V)
    (hF : ∀ i j, MemLp (fun x => F x i j) 2 ν) :
    (∫ x, coordinateTwoSquare (F x) ∂ν) =
      (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖(hF i j).toLp (fun x => F x i j)‖ ^ 2 := by
  have hSq (i j : Fin 4) : Integrable (fun x => ‖F x i j‖ ^ 2) ν :=
    (hF i j).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  simp only [coordinateTwoSquare, integral_const_mul]
  congr 1
  rw [integral_finsetSum Finset.univ
    (f := fun i x => ∑ j : Fin 4, ‖F x i j‖ ^ 2)
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hSq i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (f := fun j x => ‖F x i j‖ ^ 2) (fun j _ => hSq i j)]
  exact Finset.sum_congr rfl fun j _ => integral_slot_square (fun x => F x i j) (hF i j)

private theorem metric_square_root_error (H : Gram) (F : Fin 4 → Fin 4 → V) (η : ℝ)
    (hη : 0 ≤ η) (hClose : ∀ i j, |H i j - (1 : Gram) i j| ≤ η) :
    |(Real.sqrt (metricTwoSquare H F)) ^ 2 - coordinateTwoSquare F| ≤
      16 * η * (2 + η) * coordinateTwoSquare F := by
  have hCoord := coordinate_square_nonnegative F
  have hMetric := (the_actual_inverse_gram_perturbs_its_original_form_fiber_norms H η hη
    (fun i j => hClose i j)).2 F
  calc
    _ = |max (metricTwoSquare H F) 0 - max (coordinateTwoSquare F) 0| := by
      rw [Real.sq_sqrt', max_eq_left hCoord]
    _ ≤ |metricTwoSquare H F - coordinateTwoSquare F| := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := hMetric

private theorem physical_density_dominated (d : ℝ) (H : Gram) (F : Fin 4 → Fin 4 → V)
    (hd : 0 ≤ d) (hd₂ : d ≤ 2) (hH : ∀ i j, |H i j| ≤ 2) :
    ‖actualPhysicalCurvatureDensity d H F‖ ≤ 482 * coordinateTwoSquare F := by
  have hIdentity (i j : Fin 4) : |(1 : Gram) i j| ≤ 1 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hClose (i j : Fin 4) : |H i j - (1 : Gram) i j| ≤ 3 := by
    calc
      _ ≤ |H i j| + |(1 : Gram) i j| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (H i j) (-(1 : Gram) i j)
      _ ≤ 3 := by linarith only [hH i j, hIdentity i j]
  have hDiff := metric_square_root_error H F 3 (by norm_num) hClose
  have hSquare : (Real.sqrt (metricTwoSquare H F)) ^ 2 ≤ 241 * coordinateTwoSquare F := by
    have hLower := (le_abs_self _).trans hDiff
    linarith only [hLower]
  rw [actualPhysicalCurvatureDensity, Real.norm_of_nonneg (mul_nonneg hd (sq_nonneg _))]
  exact (mul_le_mul hd₂ hSquare (sq_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem physical_density_integrable {ν : Measure E4}
    (d : E4 → ℝ) (H : MetricField) (F : E4 → Fin 4 → Fin 4 → V)
    (hd : AEStronglyMeasurable d ν) (hH : ∀ i j, AEStronglyMeasurable (fun x => H x i j) ν)
    (hF : ∀ i j, MemLp (fun x => F x i j) 2 ν)
    (hBound : ∀ᵐ x ∂ν, 0 ≤ d x ∧ d x ≤ 2 ∧ ∀ i j, |H x i j| ≤ 2) :
    Integrable (fun x => actualPhysicalCurvatureDensity (d x) (H x) (F x)) ν := by
  have hSqMeas : AEStronglyMeasurable (fun x => metricTwoSquare (H x) (F x)) ν := by
    unfold metricTwoSquare
    refine aestronglyMeasurable_const.mul (Finset.univ.aestronglyMeasurable_fun_sum fun i _ => ?_)
    refine Finset.univ.aestronglyMeasurable_fun_sum fun j _ => ?_
    refine Finset.univ.aestronglyMeasurable_fun_sum fun k _ => ?_
    refine Finset.univ.aestronglyMeasurable_fun_sum fun l _ => ?_
    exact ((hH i k).mul (hH j l)).mul ((hF i j).aestronglyMeasurable.inner (hF k l).aestronglyMeasurable)
  have hMeas : AEStronglyMeasurable
      (fun x => actualPhysicalCurvatureDensity (d x) (H x) (F x)) ν :=
    hd.mul ((Real.continuous_sqrt.comp_aestronglyMeasurable hSqMeas).pow 2)
  refine ((coordinate_square_integrable F hF).const_mul (482 : ℝ)).mono' hMeas ?_
  filter_upwards [hBound] with x hx
  exact physical_density_dominated (d x) (H x) (F x) hx.1 hx.2.1 hx.2.2

private theorem physical_coordinate_error (d : ℝ) (H : Gram) (F : Fin 4 → Fin 4 → V) (η : ℝ)
    (hd : 0 ≤ d) (hd₂ : d ≤ 2) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hdClose : |d - 1| ≤ η)
    (hHClose : ∀ i j, |H i j - (1 : Gram) i j| ≤ η) :
    |actualPhysicalCurvatureDensity d H F - coordinateTwoSquare F| ≤ 97 * η * coordinateTwoSquare F := by
  let S := coordinateTwoSquare F
  let T := (Real.sqrt (metricTwoSquare H F)) ^ 2
  have hS : 0 ≤ S := coordinate_square_nonnegative F
  have hDiff : |T - S| ≤ 48 * η * S := by
    refine (metric_square_root_error H F η hη hHClose).trans ?_
    have h : 16 * η * (2 + η) ≤ 48 * η := by
      calc
        _ ≤ 16 * η * 3 := mul_le_mul_of_nonneg_left (by linarith only [hη₁]) (by positivity)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right h hS
  change |d * T - S| ≤ 97 * η * S
  calc
    _ = |d * (T - S) + (d - 1) * S| := by ring_nf
    _ ≤ |d * (T - S)| + |(d - 1) * S| := abs_add_le _ _
    _ = d * |T - S| + |d - 1| * S := by rw [abs_mul, abs_mul, abs_of_nonneg hd, abs_of_nonneg hS]
    _ ≤ 2 * (48 * η * S) + η * S :=
      add_le_add (mul_le_mul hd₂ hDiff (abs_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_right hdClose hS)
    _ = _ := by ring

private theorem coordinate_squares_tendsto {ν : Measure E4}
    (F : ℕ → E4 → Fin 4 → Fin 4 → V) (L : E4 → Fin 4 → Fin 4 → V)
    (hF : ∀ n i j, MemLp (fun x => F n x i j) 2 ν) (hL : ∀ i j, MemLp (fun x => L x i j) 2 ν)
    (hStrong : ∀ i j, Tendsto (fun n => eLpNorm (fun x => F n x i j - L x i j) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, coordinateTwoSquare (F n x) ∂ν)
      atTop (𝓝 (∫ x, coordinateTwoSquare (L x) ∂ν)) := by
  let a (n : ℕ) (i j : Fin 4) : Lp V 2 ν := (hF n i j).toLp (fun x => F n x i j)
  let b (i j : Fin 4) : Lp V 2 ν := (hL i j).toLp (fun x => L x i j)
  have hSlot (i j : Fin 4) : Tendsto (fun n => a n i j) atTop (𝓝 (b i j)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n x => F n x i j) (fun n => hF n i j)
      (fun x => L x i j) (hL i j)).2 (hStrong i j)
  have hPower : Continuous (fun z : ℝ => z ^ (2 : ℕ)) := continuous_pow 2
  have hNorm : Continuous (fun z : Lp V 2 ν => ‖z‖) := continuous_norm (E := Lp V 2 ν)
  have hContinuous : Continuous (fun z : Lp V 2 ν => ‖z‖ ^ (2 : ℕ)) :=
    hPower.comp hNorm
  have hSlotSq (i j : Fin 4) :
      Tendsto (fun n => ‖a n i j‖ ^ 2) atTop (𝓝 (‖b i j‖ ^ 2)) :=
    (hContinuous.tendsto (b i j)).comp (hSlot i j)
  have hSum : Tendsto (fun n => ∑ i : Fin 4, ∑ j : Fin 4, ‖a n i j‖ ^ 2)
      atTop (𝓝 (∑ i : Fin 4, ∑ j : Fin 4, ‖b i j‖ ^ 2)) :=
    tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => hSlotSq i j
  have hWeighted : Tendsto (fun n => (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖a n i j‖ ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖b i j‖ ^ 2)) :=
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hSum
  have hIntegralL : (1 / 2 : ℝ) * ∑ i : Fin 4, ∑ j : Fin 4, ‖b i j‖ ^ 2 =
      ∫ x, coordinateTwoSquare (L x) ∂ν := (integral_coordinate_square L hL).symm
  rw [hIntegralL] at hWeighted
  exact hWeighted.congr' (Eventually.of_forall fun n => (integral_coordinate_square (F n) (hF n)).symm)

private theorem integrated_relative_error_tendsto {ν : Measure E4}
    (physical euclidean : ℕ → E4 → ℝ) (mass : ℝ)
    (hPhysical : ∀ n, Integrable (physical n) ν) (hEuclidean : ∀ n, Integrable (euclidean n) ν)
    (hFlat : Tendsto (fun n => ∫ x, euclidean n x ∂ν) atTop (𝓝 mass))
    (hRelative : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ n in atTop,
      ∀ᵐ x ∂ν, ‖physical n x - euclidean n x‖ ≤ (97 * η) * euclidean n x) :
    Tendsto (fun n => (∫ x, physical n x ∂ν) - (∫ x, euclidean n x ∂ν)) atTop (𝓝 0) := by
  let B := |mass| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hMassLt : mass < B := by dsimp [B]; linarith [le_abs_self mass]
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
  rw [dist_eq_norm, sub_zero, ← integral_sub (hPhysical n) (hEuclidean n)]
  calc
    _ ≤ ∫ x, ‖physical n x - euclidean n x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (97 * η) * euclidean n x ∂ν :=
      integral_mono_ae ((hPhysical n).sub (hEuclidean n)).norm
        ((hEuclidean n).const_mul _) hn
    _ = (97 * η) * (∫ x, euclidean n x ∂ν) := integral_const_mul _ _
    _ ≤ (97 * η) * B := mul_le_mul_of_nonneg_left hBn.le (by positivity)
    _ < ε := hSmall.trans_lt (half_lt_self hε)

theorem the_actual_native_l2_curvature_keeps_its_physical_energy_limit :
    ExpectedActualNativeL2CurvatureKeepsItsPhysicalEnergyLimit := by
  intro P hP F L H d ν hd hH hBound hClose hF hL hStrong
  let euclidean (n : ℕ) (x : E4) := coordinateTwoSquare (F n x)
  let physical (n : ℕ) (x : E4) := actualPhysicalCurvatureDensity (d n x) (H n x) (F n x)
  let mass := ∫ x, coordinateTwoSquare (L x) ∂ν
  have hEuclidean (n : ℕ) : Integrable (euclidean n) ν := coordinate_square_integrable (F n) (hF n)
  have hPhysical (n : ℕ) : Integrable (physical n) ν :=
    physical_density_integrable (d n) (H n) (F n) (hd n) (hH n) (hF n) (hBound n)
  refine ⟨hPhysical, coordinate_square_integrable L hL, ?_⟩
  have hFlat : Tendsto (fun n => ∫ x, euclidean n x ∂ν) atTop (𝓝 mass) :=
    coordinate_squares_tendsto F L hF hL hStrong
  have hRelative (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) : ∀ᶠ n in atTop,
      ∀ᵐ x ∂ν, ‖physical n x - euclidean n x‖ ≤ (97 * η) * euclidean n x := by
    filter_upwards [hClose η hη] with n hn
    filter_upwards [hBound n, ae_restrict_mem (μ := (volume : Measure E4)) hP.measurableSet] with x hx hxP
    simpa only [Real.norm_eq_abs, physical, euclidean] using
      physical_coordinate_error (d n x) (H n x) (F n x) η hx.1 hx.2.1 hη.le hη₁
        (hn x hxP).1 (hn x hxP).2
  have hError := integrated_relative_error_tendsto physical euclidean mass
    hPhysical hEuclidean hFlat hRelative
  have hResult := hError.add hFlat
  rw [zero_add] at hResult
  change Tendsto (fun n => ∫ x, physical n x ∂ν) atTop (𝓝 mass)
  exact hResult.congr' (Eventually.of_forall fun n => sub_add_cancel _ _)


theorem the_same_actual_protected_six_rows_retain_positive_mass_in_the_limit :
    ExpectedActualProtectedSixRowsRetainPositiveMassInTheSameLimit := by
  intro m b P hP F L H d α ν f l hα hAltF hAltL hf hl hColor hd hH hBound hClose hMass
  have hRows := the_actual_six_strong_curvature_rows_give_their_native_l2_limit
    m b P hP F L hAltF hAltL hf hl hColor
  have hEnergy := (the_actual_native_l2_curvature_keeps_its_physical_energy_limit
    P hP F L H d hd hH hBound hClose (fun n i j => (hRows i j).1 n)
    (fun i j => (hRows i j).2.1) (fun i j => (hRows i j).2.2)).2.2
  have hConstant : Tendsto (fun n => ∫ x, actualPhysicalCurvatureDensity (d n x) (H n x) (F n x) ∂ν)
      atTop (𝓝 α) :=
    tendsto_const_nhds.congr' (hMass.mono fun _ hn => hn.symm)
  have hEq := tendsto_nhds_unique hEnergy hConstant
  refine ⟨hEq, ?_⟩
  intro hZero
  have hZeroEnergy : (∫ x, coordinateTwoSquare (L x) ∂ν) = 0 := by
    calc
      _ = ∫ _ : E4, (0 : ℝ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hZero] with x hx
        simp only [coordinateTwoSquare, hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
          Finset.sum_const_zero, mul_zero]
      _ = 0 := integral_zero E4 ℝ
  exact hα.ne' (hEq.symm.trans hZeroEnergy)


end KnotHolonomy.ProofExecution20261113.OriginalGoodBallStrongCurvatureKeepsItsActualEnergy

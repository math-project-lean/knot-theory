import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallBoundedFirstJetsHaveTheirActualL4Limits

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ weak)
open KnotHolonomy.FullContracts20261013

abbrev V := ASDAdjoint.AdjointModel

def ExpectedActualBoundedFirstJetsHaveStrongCriticalLimits : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (u : ℕ → Lp V 3 μ) (D : ℕ → Fin 4 → Lp V 3 μ) (M : ℝ),
    (∀ n i, weak (u n) (D n i) i) →
    (∀ n, ‖u n‖ + ∑ i : Fin 4, ‖D n i‖ ≤ M) →
    ∃ (u₄ : ℕ → Lp V 4 μ) (v₃ : Lp V 3 μ) (v₄ : Lp V 4 μ) (s : ℕ → ℕ),
      StrictMono s ∧
      (∀ n, (fun x : E4 => u₄ n x) =ᵐ[μ] fun x => u n x) ∧
      (fun x : E4 => v₃ x) =ᵐ[μ] (fun x => v₄ x) ∧
      Tendsto (fun n => u (s n)) atTop (𝓝 v₃) ∧
      Tendsto (fun n => u₄ (s n)) atTop (𝓝 v₄)


open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (Ball)
open OriginalCompactAdjointSobolevCoulombProduct
open scoped BigOperators NNReal Convolution
set_option maxHeartbeats 600000

private instance : IsFiniteMeasure μ := by
  simpa only [μ] using (MeasureTheory.isFiniteMeasure_restrict.2
    (measure_ball_lt_top (μ := (volume : Measure E4))).ne :
      IsFiniteMeasure ((volume : Measure E4).restrict Ball))

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private def lower {p q : ℝ≥0∞} (hpq : p ≤ q) (f : Lp V q μ) : Lp V p μ :=
  ((Lp.memLp f).mono_exponent hpq).toLp f

private lemma lower_ae {p q : ℝ≥0∞} (hpq : p ≤ q) (f : Lp V q μ) :
    (fun x => lower hpq f x) =ᵐ[μ] fun x => f x :=
  MemLp.coeFn_toLp _

private lemma lower_dist_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (f g : Lp V q μ) :
    dist (lower hpq f) (lower hpq g) ≤
      (μ univ ^ (1 / p.toReal - 1 / q.toReal)).toReal * dist f g := by
  rw [Lp.dist_def, Lp.dist_def]
  have he := eLpNorm_congr_ae (p := p) ((lower_ae hpq f).sub (lower_ae hpq g))
  change (eLpNorm (⇑(lower hpq f) - ⇑(lower hpq g)) p μ) =
    eLpNorm (⇑f - ⇑g) p μ at he
  rw [he, mul_comm, ← ENNReal.toReal_mul]
  have hfin := ((Lp.memLp f).sub (Lp.memLp g)).eLpNorm_ne_top
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
    ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable g))
  have hμ₀ : μ univ ≠ 0 := by
    simpa only [μ, Measure.restrict_apply_univ] using
      (Metric.isOpen_ball.measure_pos (volume : Measure E4)
        ⟨0, Metric.mem_ball_self (ε := 1) zero_lt_one⟩).ne'
  have hμ : μ univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero hμ₀ (measure_ne_top μ _)
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hfin hμ) h

private lemma continuous_lower {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Continuous (lower hpq) := by
  refine (LipschitzWith.of_dist_le_mul (K := (μ univ ^ (1 / p.toReal - 1 / q.toReal)).toNNReal)
    (fun f g => ?_)).continuous
  exact lower_dist_le hpq f g

private lemma lp1_distance {f g : E4 → V} (hf : MemLp f 1 μ) (hg : MemLp g 1 μ) :
    dist (hf.toLp f) (hg.toLp g) = ∫ x, ‖f x - g x‖ ∂μ := by
  rw [Lp.dist_def, eLpNorm_congr_ae (hf.coeFn_toLp.sub hg.coeFn_toLp), toReal_eLpNorm,
    lpNorm_one_eq_integral_norm (hf.sub hg).aestronglyMeasurable]
  rfl

private lemma interpolate_one_four_twelve {f : E4 → V} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 4 μ ≤ (eLpNorm f 1 μ) ^ (2 / 11 : ℝ) *
      (eLpNorm f 12 μ) ^ (9 / 11 : ℝ) := by
  let w : E4 → ℝ≥0∞ := fun x => ‖f x‖ₑ
  have hw : AEMeasurable w μ := hf.enorm
  have hpq : (11 / 8 : ℝ).HolderConjugate (11 / 3 : ℝ) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun x => w x ^ (8 / 11 : ℝ)) (g := fun x => w x ^ (36 / 11 : ℝ))
    (hw.pow_const _) (hw.pow_const _)
  have hmul (x : E4) : w x ^ (8 / 11 : ℝ) * w x ^ (36 / 11 : ℝ) = w x ^ (4 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hleft (x : E4) : (w x ^ (8 / 11 : ℝ)) ^ (11 / 8 : ℝ) = w x ^ (1 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hright (x : E4) : (w x ^ (36 / 11 : ℝ)) ^ (11 / 3 : ℝ) = w x ^ (12 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, hmul, hleft, hright] at hH
  have hr := ENNReal.rpow_le_rpow hH (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal one_ne_zero ENNReal.one_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  dsimp only [w] at hr
  norm_num at hr ⊢
  exact hr

private lemma strong_limits_from_l1
    (u : ℕ → Lp V 3 μ) (h12 : ∀ n, MemLp (fun x => u n x) 12 μ)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hbd : ∀ n, eLpNorm (fun x => u n x) 12 μ ≤ A)
    (s : ℕ → ℕ) (hS : CauchySeq (fun n => lower (by norm_num : (1 : ℝ≥0∞) ≤ 3) (u (s n)))) :
    ∃ (u₄ : ℕ → Lp V 4 μ) (v₃ : Lp V 3 μ) (v₄ : Lp V 4 μ),
      (∀ n, (fun x : E4 => u₄ n x) =ᵐ[μ] fun x => u n x) ∧
      (fun x : E4 => v₃ x) =ᵐ[μ] (fun x => v₄ x) ∧
      Tendsto (fun n => u (s n)) atTop (𝓝 v₃) ∧
      Tendsto (fun n => u₄ (s n)) atTop (𝓝 v₄) := by
  let u₄ (n : ℕ) : Lp V 4 μ := ((h12 n).mono_exponent (by norm_num)).toLp (u n)
  let u₁ (n : ℕ) : Lp V 1 μ := lower (by norm_num : (1 : ℝ≥0∞) ≤ 3) (u n)
  have h4 (n : ℕ) : (fun x => u₄ n x) =ᵐ[μ] fun x => u n x := MemLp.coeFn_toLp _
  have h1 (n : ℕ) : (fun x => u₁ n x) =ᵐ[μ] fun x => u n x := lower_ae _ _
  have hbound (m n : ℕ) : dist (u₄ m) (u₄ n) ≤
      dist (u₁ m) (u₁ n) ^ (2 / 11 : ℝ) * (A + A).toReal ^ (9 / 11 : ℝ) := by
    let f : E4 → V := ⇑(u m) - ⇑(u n)
    have hf : MemLp f 12 μ := (h12 m).sub (h12 n)
    have hexp : eLpNorm f 12 μ ≤ A + A :=
      (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 12)).trans (add_le_add (hbd m) (hbd n))
    have hh : eLpNorm f 4 μ ≤ eLpNorm f 1 μ ^ (2 / 11 : ℝ) * (A + A) ^ (9 / 11 : ℝ) :=
      (interpolate_one_four_twelve hf.aestronglyMeasurable).trans
        (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hexp (by norm_num)) zero_le)
    have hfin : eLpNorm f 1 μ ≠ ⊤ := (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 12)).eLpNorm_ne_top
    have hh' := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.mpr ⟨hA, hA⟩))) hh
    rw [Lp.dist_def, Lp.dist_def, eLpNorm_congr_ae ((h4 m).sub (h4 n)),
      eLpNorm_congr_ae ((h1 m).sub (h1 n))]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, f] using hh'
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hS
  have ht : Tendsto (fun k : ℕ × ℕ => dist (u₁ (s k.1)) (u₁ (s k.2)) ^ (2 / 11 : ℝ) *
      (A + A).toReal ^ (9 / 11 : ℝ)) atTop (𝓝 0) := by
    have h := (hS.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 11))).mul_const
      ((A + A).toReal ^ (9 / 11 : ℝ))
    simpa only [Real.zero_rpow (by norm_num : (2 / 11 : ℝ) ≠ 0), zero_mul] using h
  have hc : CauchySeq (fun n => u₄ (s n)) :=
    cauchySeq_iff_tendsto_dist_atTop_0.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ht (fun _ => dist_nonneg) (fun k => hbound (s k.1) (s k.2)))
  obtain ⟨v₄, hv₄⟩ := cauchySeq_tendsto_of_complete hc
  let hp : (3 : ℝ≥0∞) ≤ 4 := by norm_num
  have hco (n : ℕ) : lower hp (u₄ n) = u n :=
    Lp.ext ((lower_ae hp (u₄ n)).trans (h4 n))
  have hv := ((continuous_lower hp).tendsto v₄).comp hv₄
  change Tendsto (fun n => lower hp (u₄ (s n))) atTop _ at hv
  simp only [hco] at hv
  exact ⟨u₄, lower hp v₄, v₄, h4, lower_ae hp v₄, hv, hv₄⟩


private abbrev deriv (F : E4 → V) (i : Fin 4) (x : E4) : V :=
  fderiv ℝ F x (S4StereographicMetric.basis i)

private lemma dimension : Module.finrank ℝ E4 = 4 := by
  simp [E4, S4StereographicMetric.E4]

private lemma derivative_norm_le (D : E4 →L[ℝ] V) :
    ‖D‖ ≤ ∑ i : Fin 4, ‖D (S4StereographicMetric.basis i)‖ := by
  let b := S4StereographicMetric.basis
  apply ContinuousLinearMap.opNorm_le_bound D (Finset.sum_nonneg fun i _ => norm_nonneg (D (b i)))
  intro z
  have hz : z = ∑ i : Fin 4, z i • b i := by
    ext j
    simp [b, S4StereographicMetric.basis, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  calc
    _ ≤ ∑ i : Fin 4, ‖D (z i • b i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, ‖z i‖ * ‖D (b i)‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, norm_smul]
    _ ≤ ∑ i : Fin 4, ‖z‖ * ‖D (b i)‖ := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

private abbrev ClosedBall := Metric.closedBall (0 : E4) 1
private abbrev time := Set.Ioc (0 : ℝ) 1
private abbrev timeVolume : Measure ℝ := volume.restrict time

private lemma cont_integrable_ball {W : Type*} [NormedAddCommGroup W] {F : E4 → W}
    (h : Continuous F) : Integrable F μ :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E4) 1)).mono_set
    Metric.ball_subset_closedBall

private lemma norm_ball {x : E4} (h : x ∈ Ball) : ‖x‖ < 1 := by
  simpa [Ball] using h

private lemma norm_closedBall {x : E4} (h : x ∈ ClosedBall) : ‖x‖ ≤ 1 := by
  simpa [ClosedBall] using h

private lemma affine_integral_le {f : E4 → ℝ} (hf : Integrable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha : 3 / 4 ≤ a) (b : E4) (hball : MapsTo (fun z => b + a • z) Ball Ball) :
    (∫ z, f (b + a • z) ∂μ) ≤ 4 * ∫ z, f z ∂μ := by
  have ha₀ : 0 < a := by linarith
  let D : E4 →L[ℝ] E4 := a • ContinuousLinearMap.id ℝ E4
  have hderiv (z : E4) : HasFDerivAt (fun x => b + a • x) D z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul a).const_add b
  have hinj : Function.Injective (fun z : E4 => b + a • z) := by
    intro u v huv
    have h : a • u = a • v := add_left_cancel huv
    simpa [smul_smul, ha₀.ne'] using congrArg (fun z : E4 => a⁻¹ • z) h
  have hdet : |D.det| = a ^ 4 := by
    change |(a • LinearMap.id (R := ℝ) (M := E4)).det| = _
    rw [LinearMap.det_smul, LinearMap.det_id, dimension, mul_one, abs_of_nonneg (by positivity)]
  have hsub := integral_image_eq_integral_abs_det_fderiv_smul (s := Ball) (volume : Measure E4)
    Metric.isOpen_ball.measurableSet (fun z _ => (hderiv z).hasFDerivWithinAt) hinj.injOn f
  simp_rw [hdet, smul_eq_mul, integral_const_mul] at hsub
  have hbound := setIntegral_mono_set hf (Filter.Eventually.of_forall hf₀)
    (Filter.Eventually.of_forall hball.image_subset)
  rw [hsub, mul_comm] at hbound
  have hle := (le_div_iff₀ (pow_pos ha₀ 4)).mpr hbound
  have ha4 : (1 / 4 : ℝ) ≤ a ^ 4 := by
    refine le_trans (show (1 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ (4 : ℕ) by norm_num) ?_
    exact pow_le_pow_left₀ (by norm_num) ha _
  rw [div_eq_inv_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right
    (by simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) ha4)
    (integral_nonneg hf₀))

private def movingPoint (r t : ℝ) (y x : E4) : E4 := x + t • (r • (x - y) - x)

private lemma line_shift_estimate {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {F : E4 → W} (hF : ContDiff ℝ ∞ F)
    {ε r : ℝ} (hr : 3 / 4 ≤ r) (hr₁ : r < 1) (hε : 0 < ε) (hfit : r * (1 + ε) < 1)
    {y : E4} (hy : y ∈ Metric.ball 0 ε) :
    (∫ x, ‖F (r • (x - y)) - F x‖ ∂μ) ≤
      4 * (1 - r + ε) * ∫ z, ‖fderiv ℝ F z‖ ∂μ := by
  have hr₀ : 0 ≤ r := by linarith
  have hy' : ‖y‖ < ε := by simpa using hy
  let D := fderiv ℝ F
  let k := fun (x : E4) (t : ℝ) => ‖D (movingPoint r t y x)‖
  have hD : Continuous D := hF.continuous_fderiv (by norm_num)
  have hDn : Continuous (fun z => ‖D z‖) := hD.norm
  have hk : Continuous (Function.uncurry k) := by
    have hh : Continuous (fun p : E4 × ℝ => movingPoint r p.2 y p.1) := by
      unfold movingPoint
      fun_prop
    exact hDn.comp hh
  have hprod : Integrable (Function.uncurry k) (μ.prod timeVolume) := by
    rw [μ, timeVolume, Measure.prod_restrict]
    exact (hk.continuousOn.integrableOn_compact ((isCompact_closedBall (0 : E4) 1).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Ioc_subset_Icc_self)
  have hinner : Integrable (fun t => ∫ x, k x t ∂μ) timeVolume :=
    hprod.integral_prod_right
  have htime : timeVolume.real univ = 1 := by
    simp [timeVolume, measureReal_def, Real.volume_Ioc]
  have hL : 0 ≤ 1 - r + ε := by linarith
  have hdx (x : E4) (hx : x ∈ Ball) : ‖r • (x - y) - x‖ ≤ 1 - r + ε := by
    have he : r • (x - y) - x = (r - 1) • x - r • y := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [he]
    have hh₁ : (1 - r) * ‖x‖ ≤ 1 - r :=
      mul_le_of_le_one_right (by linarith) (norm_ball hx).le
    have hh₂ : r * ‖y‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left hy'.le hr₀).trans (mul_le_of_le_one_left hε.le hr₁.le)
    calc
      _ ≤ ‖(r - 1) • x‖ + ‖r • y‖ := norm_sub_le _ _
      _ = (1 - r) * ‖x‖ + r * ‖y‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr₁.le),
          abs_of_nonneg hr₀, neg_sub]
      _ ≤ _ := add_le_add hh₁ hh₂
  have hpt (x : E4) (hx : x ∈ Ball) :
      ‖F (r • (x - y)) - F x‖ ≤ (1 - r + ε) * ∫ t, k x t ∂timeVolume := by
    let v := r • (x - y) - x
    have hpath (t : ℝ) : HasDerivAt (fun s => movingPoint r s y x) v t := by
      simpa [movingPoint, v] using HasDerivAt.const_add x ((hasDerivAt_id t).smul_const v)
    have hdF (t : ℝ) : HasDerivAt (fun s => F (movingPoint r s y x)) (D (movingPoint r t y x) v) t :=
      (hF.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hpath t)
    have hc : Continuous (fun t => D (movingPoint r t y x) v) := by
      unfold movingPoint
      fun_prop
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdF t)
      (hc.intervalIntegrable (μ := volume) 0 1)
    have hFTC' : (∫ t, D (movingPoint r t y x) v ∂timeVolume) = F (r • (x - y)) - F x := by
      simpa [timeVolume, intervalIntegral.integral_of_le zero_le_one, movingPoint, v] using hFTC
    rw [← hFTC']
    calc
      _ ≤ ∫ t, ‖D (movingPoint r t y x) v‖ ∂timeVolume := norm_integral_le_integral_norm _
      _ ≤ ∫ t, (1 - r + ε) * k x t ∂timeVolume := by
        refine setIntegral_mono_on (hc.norm.intervalIntegrable 0 1).1 ?_ measurableSet_Ioc (fun t _ => ?_)
        · have hh : Continuous (fun t => movingPoint r t y x) := by
            unfold movingPoint
            fun_prop
          have hkx : Continuous (k x) := hDn.comp hh
          exact ((continuous_const.mul hkx).intervalIntegrable 0 1).1
        · refine ((D (movingPoint r t y x)).le_opNorm v).trans ?_
          change ‖D (movingPoint r t y x)‖ * ‖v‖ ≤ (1 - r + ε) * ‖D (movingPoint r t y x)‖
          rw [mul_comm (1 - r + ε)]
          exact mul_le_mul_of_nonneg_left (hdx x hx) (norm_nonneg (D (movingPoint r t y x)))
      _ = _ := integral_const_mul _ _
  have hbound (t : ℝ) (ht : t ∈ time) :
      (∫ x, k x t ∂μ) ≤ 4 * ∫ z, ‖D z‖ ∂μ := by
    let a := 1 - t + t * r
    let b := -(t * r) • y
    have ha : 3 / 4 ≤ a := by
      dsimp [a]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hr₁.le)]
    have he (x : E4) : movingPoint r t y x = b + a • x := by
      simp only [movingPoint, a, b, smul_sub, sub_smul, add_smul, one_smul, mul_smul,
        neg_smul]; abel
    have hmap : MapsTo (fun z => b + a • z) Ball Ball := by
      intro x hx
      change b + a • x ∈ Ball
      rw [← he]
      have hstart : ‖x‖ < 1 := norm_ball hx
      have hend : ‖r • (x - y)‖ < 1 := by
        rw [norm_smul_of_nonneg hr₀]
        exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr₀).trans_lt
          ((mul_le_mul_of_nonneg_left (add_le_add hstart.le hy'.le) hr₀).trans_lt hfit)
      have hlin : movingPoint r t y x = (1 - t) • x + t • (r • (x - y)) := by
        simp only [movingPoint, smul_sub, sub_smul, one_smul]; abel
      rw [Metric.mem_ball, dist_zero_right, hlin]
      calc
        _ ≤ ‖(1 - t) • x‖ + ‖t • (r • (x - y))‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * ‖r • (x - y)‖ := by
          rw [norm_smul_of_nonneg (sub_nonneg.mpr ht.2), norm_smul_of_nonneg ht.1.le]
        _ < (1 - t) * 1 + t * 1 := add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left hstart.le (sub_nonneg.mpr ht.2)) (mul_lt_mul_of_pos_left hend ht.1)
        _ = 1 := by ring
    simp only [k, he]
    exact affine_integral_le (cont_integrable_ball hDn) (fun z => norm_nonneg (D z)) ha b hmap
  calc
    _ ≤ ∫ x, (1 - r + ε) * ∫ t, k x t ∂timeVolume ∂μ := by
      refine setIntegral_mono_on (cont_integrable_ball (by fun_prop))
        (hprod.integral_prod_left.const_mul _) Metric.isOpen_ball.measurableSet hpt
    _ = (1 - r + ε) * ∫ t, ∫ x, k x t ∂μ ∂timeVolume := by
      rw [integral_const_mul, integral_integral_swap hprod]
    _ ≤ (1 - r + ε) * ∫ _, (4 * ∫ z, ‖D z‖ ∂μ) ∂timeVolume :=
      mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hinner (integrable_const _) measurableSet_Ioc hbound) hL
    _ = _ := by
      rw [integral_const, htime, one_smul]
      ring


private def bump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : E4) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

private abbrev kernel {ε : ℝ} (hε : 0 < ε) : E4 → ℝ :=
  (bump ε hε).normed volume

private lemma kernel_zero {ε : ℝ} (hε : 0 < ε) {y : E4} (hy : y ∉ Metric.ball 0 ε) :
    kernel hε y = 0 := by
  by_contra h
  have hs : y ∈ Function.support (kernel hε) := h
  rw [(bump ε hε).support_normed_eq (μ := volume)] at hs
  exact hy hs

private def smoothAverage {ε : ℝ} (hε : 0 < ε) (r : ℝ) (F : E4 → V) (x : E4) : V :=
  ∫ y, kernel hε y • F (r • (x - y))

private lemma integral_kernel {ε : ℝ} (hε : 0 < ε) :
    (∫ y in Metric.ball (0 : E4) ε, kernel hε y) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => kernel_zero hε)]
  exact (bump ε hε).integral_normed

private lemma average_error {F : E4 → V} (hF : ContDiff ℝ ∞ F)
    {ε r : ℝ} (hr : 3 / 4 ≤ r) (hr₁ : r < 1) (hε : 0 < ε) (hfit : r * (1 + ε) < 1)
    (havg : Continuous (smoothAverage hε r F)) :
    (∫ x, ‖smoothAverage hε r F x - F x‖ ∂μ) ≤
      4 * (1 - r + ε) * ∫ z, ‖fderiv ℝ F z‖ ∂μ := by
  let U := Metric.ball (0 : E4) ε
  let ν : Measure E4 := volume.restrict U
  let k := fun (x y : E4) => kernel hε y * ‖F (r • (x - y)) - F x‖
  have hρ : Continuous (kernel hε) := (bump ε hε).continuous_normed
  have hc : Continuous (Function.uncurry k) := by
    unfold Function.uncurry k
    have := hF.continuous
    fun_prop
  have hprod : Integrable (Function.uncurry k) (μ.prod ν) := by
    change Integrable (Function.uncurry k) (((volume : Measure E4).restrict Ball).prod
      ((volume : Measure E4).restrict U))
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact ((isCompact_closedBall (0 : E4) 1).prod
      (isCompact_closedBall (0 : E4) ε))).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hpoint (x : E4) : ‖smoothAverage hε r F x - F x‖ ≤ ∫ y, k x y ∂ν := by
    have hsub : smoothAverage hε r F x - F x =
        ∫ y, kernel hε y • (F (r • (x - y)) - F x) ∂ν := by
      have h₁ : (∫ y, kernel hε y • F (r • (x - y)) ∂ν) = smoothAverage hε r F x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
          rw [kernel_zero hε hy, zero_smul])
      have h₂ : (∫ y, kernel hε y • F x ∂ν) = F x := by
        rw [integral_smul_const, integral_kernel hε, one_smul]
      have h₁i : Integrable (fun y => kernel hε y • F (r • (x - y))) ν := by
        have hh : Continuous (fun y => kernel hε y • F (r • (x - y))) := by
          have := hF.continuous
          fun_prop
        exact (hh.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E4) ε)).mono_set
          Metric.ball_subset_closedBall
      have h₂i := ((bump ε hε).integrable_normed (μ := volume)).restrict (s := U)
      have h₂i' : Integrable (fun y => kernel hε y • F x) ν := h₂i.smul_const _
      rw [show (fun y => kernel hε y • (F (r • (x - y)) - F x)) =
          (fun y => kernel hε y • F (r • (x - y)) - kernel hε y • F x) from
        funext fun y => smul_sub _ _ _, integral_sub h₁i h₂i', h₁, h₂]
    rw [hsub]
    calc
      _ ≤ ∫ y, ‖kernel hε y • (F (r • (x - y)) - F x)‖ ∂ν := norm_integral_le_integral_norm _
      _ = _ := by
        simp only [k, norm_smul, Real.norm_of_nonneg ((bump ε hε).nonneg_normed (μ := volume) _)]
  let D : ℝ := 4 * (1 - r + ε) * ∫ z, ‖fderiv ℝ F z‖ ∂μ
  have hρint : Integrable (fun y => kernel hε y * D) ν :=
    ((bump ε hε).integrable_normed (μ := volume)).restrict.mul_const _
  calc
    _ ≤ ∫ x, ∫ y, k x y ∂ν ∂μ :=
      integral_mono (cont_integrable_ball (havg.sub hF.continuous).norm)
        hprod.integral_prod_left hpoint
    _ = ∫ y, ∫ x, k x y ∂μ ∂ν := integral_integral_swap hprod
    _ ≤ ∫ y, kernel hε y * D ∂ν := by
      apply setIntegral_mono_on hprod.integral_prod_right hρint Metric.isOpen_ball.measurableSet
      intro y hy
      change (∫ x, kernel hε y * ‖F (r • (x - y)) - F x‖ ∂μ) ≤ kernel hε y * D
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (line_shift_estimate hF hr hr₁ hε hfit hy)
        ((bump ε hε).nonneg_normed (μ := volume) y)
    _ = _ := by rw [integral_mul_const, integral_kernel hε, one_mul]

private lemma smoothAverage_continuous {F : E4 → V} (hF : ContDiff ℝ ∞ F)
    (hK : HasCompactSupport F) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    Continuous (smoothAverage hε r F) := by
  let G : E4 → V := fun y => F (r • y)
  have hGi : Integrable G volume :=
    (hF.continuous.integrable_of_hasCompactSupport hK).comp_smul hr.ne'
  have hsmooth := (bump ε hε).hasCompactSupport_normed.contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hGi.locallyIntegrable
    ((bump ε hε).contDiff_normed (μ := volume) (n := ⊤))
  have he (x : E4) : smoothAverage hε r F x =
      (G ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] kernel hε) x := by
    unfold smoothAverage
    change (∫ y : E4, kernel hε y • F (r • (x - y))) =
      ∫ y : E4, kernel hε (x - y) • F (r • y)
    simpa using (integral_sub_left_eq_self (fun y : E4 => kernel hε (x - y) • F (r • y))
      (volume : Measure E4) x)
  rw [show smoothAverage hε r F = _ from funext he]
  exact hsmooth.continuous

private lemma average_slice {F : E4 → V} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hfit : r * (1 + ε) < 1) {x : E4} (hx : x ∈ ClosedBall) :
    smoothAverage hε r F x = (r ^ 4)⁻¹ • ∫ y, kernel hε (x - r⁻¹ • y) • F y ∂μ := by
  let G : E4 → V := fun y => kernel hε (x - r⁻¹ • y) • F y
  have hcomp (y : E4) : G (r • y) = kernel hε (x - y) • F (r • y) := by
    simp [G, smul_smul, inv_mul_cancel₀ hr.ne']
  calc
    _ = ∫ y : E4, kernel hε (x - y) • F (r • y) := by
      unfold smoothAverage
      simpa using (integral_sub_left_eq_self (fun y : E4 => kernel hε (x - y) • F (r • y))
        (volume : Measure E4) x)
    _ = ∫ y : E4, G (r • y) := by simp_rw [hcomp]
    _ = (r ^ 4)⁻¹ • ∫ y : E4, G y := by
      rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hr.le), dimension]
    _ = _ := by
      congr 1
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      change G y = 0
      have hn : x - r⁻¹ • y ∉ Metric.ball (0 : E4) ε := by
        intro hz
        have hnorm : ‖x - r⁻¹ • y‖ < ε := by simpa using hz
        have he : y = r • (x - (x - r⁻¹ • y)) := by simp [smul_smul, mul_inv_cancel₀ hr.ne']
        apply hy
        rw [Metric.mem_ball, dist_zero_right, he, norm_smul_of_nonneg hr.le]
        exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr.le).trans_lt
          ((mul_le_mul_of_nonneg_left (add_le_add (norm_closedBall hx) hnorm.le) hr.le).trans_lt hfit)
      simp [G, kernel_zero hε hn]


private lemma continuous_compact_bound {W : Type*} [NormedAddCommGroup W] {g : E4 → W}
    (hg : Continuous g) (hK : HasCompactSupport g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖g x‖ ≤ A := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hC x hx).trans (le_max_right _ _)
  · have he : g x = 0 := by
      by_contra h
      exact hx (subset_tsupport g h)
    rw [he, norm_zero]
    exact le_max_left _ _

private lemma kernel_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∃ L : ℝ≥0, 0 ≤ A ∧ (∀ x, ‖kernel hε x‖ ≤ A) ∧
      LipschitzWith L (kernel hε) := by
  have hK := (bump ε hε).hasCompactSupport_normed (μ := volume)
  have hρ : ContDiff ℝ ∞ (kernel hε) := (bump ε hε).contDiff_normed
  obtain ⟨A, hA, hbd⟩ := continuous_compact_bound hρ.continuous hK
  obtain ⟨D, hD, hdb⟩ := continuous_compact_bound (hρ.continuous_fderiv (by norm_num))
    (hK.fderiv ℝ)
  refine ⟨A, D.toNNReal, hA, hbd, lipschitzWith_of_nnnorm_fderiv_le
    (hρ.differentiable (by norm_num)) (fun x => ?_)⟩
  exact_mod_cast (show ‖fderiv ℝ (kernel hε) x‖ ≤ ↑D.toNNReal from
    (Real.coe_toNNReal D hD).symm ▸ hdb x)

private lemma norm_integral_smul_le {F : E4 → V} {g : E4 → ℝ} (hF : Continuous F)
    (hg : Continuous g) {A : ℝ} (hA : ∀ y, ‖g y‖ ≤ A) :
    ‖∫ y, g y • F y ∂μ‖ ≤ A * ∫ y, ‖F y‖ ∂μ := by
  calc
    _ ≤ ∫ y, ‖g y • F y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, A * ‖F y‖ ∂μ := by
      apply integral_mono (cont_integrable_ball (hg.smul hF).norm)
        ((cont_integrable_ball hF.norm).const_mul A)
      intro y
      change ‖g y • F y‖ ≤ A * ‖F y‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hA y) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

private lemma totallyBounded_of_dist_control {ι X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : ι → X) (g : ι → Y) {C : ℝ} (hC : 0 < C)
    (h : ∀ i j, dist (g i) (g j) ≤ C * dist (f i) (f j))
    (hf : TotallyBounded (Set.range f)) : TotallyBounded (Set.range g) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro δ hδ
  obtain ⟨S, hS, hfin, hcov⟩ := Metric.finite_approx_of_totallyBounded hf (δ / C) (div_pos hδ hC)
  let pick (x : S) : ι := (hS x.2).choose
  refine ⟨Set.range (fun x : S => g (pick x)), ?_, ?_⟩
  · let := hfin.fintype
    exact Set.finite_range _
  · rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc, hic⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_range_self i))
    let j := pick ⟨c, hc⟩
    have hj : f j = c := (hS hc).choose_spec
    refine Set.mem_iUnion₂.mpr ⟨g j, ⟨⟨c, hc⟩, rfl⟩, ?_⟩
    have hlt : dist (f i) (f j) < δ / C := by simpa [hj, Metric.mem_ball] using hic
    exact (h i j).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hlt)

private lemma average_family_totallyBounded {F : ℕ → E4 → V}
    (hF : ∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hfit : r * (1 + ε) < 1)
    {M : ℝ} (hbd : ∀ n, ∫ x, ‖F n x‖ ∂μ ≤ M) :
    let S := fun n => smoothAverage hε r (F n)
    let hS := fun n => memLp_one_iff_integrable.mpr (cont_integrable_ball
      (smoothAverage_continuous (hF n).1 (hF n).2 hε hr))
    TotallyBounded (Set.range (fun n => (hS n).toLp (S n))) := by
  dsimp only
  let S := fun n => smoothAverage hε r (F n)
  have hS (n : ℕ) : Continuous (S n) := smoothAverage_continuous (hF n).1 (hF n).2 hε hr
  have hLp (n : ℕ) : MemLp (S n) 1 μ := memLp_one_iff_integrable.mpr (cont_integrable_ball (hS n))
  let aLp (n : ℕ) : Lp V 1 μ := (hLp n).toLp (S n)
  obtain ⟨A, L, hA, hb, hL⟩ := kernel_bounds hε
  let R := (r ^ 4)⁻¹
  have hR : 0 ≤ R := by positivity
  have hnorm (n : ℕ) (x : E4) (hx : x ∈ ClosedBall) : ‖S n x‖ ≤ R * A * M := by
    rw [show S n x = _ from average_slice hε hr hfit hx, norm_smul, Real.norm_of_nonneg hR]
    have hib := norm_integral_smul_le (hF n).1.continuous
      ((bump ε hε).continuous_normed.comp (by fun_prop : Continuous (fun y : E4 => x - r⁻¹ • y)))
      (fun y => hb (x - r⁻¹ • y))
    change R * ‖_‖ ≤ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hib.trans (mul_le_mul_of_nonneg_left (hbd n) hA)) hR
  have hLip (n : ℕ) (x y : E4) (hx : x ∈ ClosedBall) (hy : y ∈ ClosedBall) :
      dist (S n x) (S n y) ≤ (R * L * M) * dist x y := by
    let kx : E4 → ℝ := fun z => kernel hε (x - r⁻¹ • z)
    let ky : E4 → ℝ := fun z => kernel hε (y - r⁻¹ • z)
    have hk : Continuous (kernel hε) := (bump ε hε).continuous_normed
    have hcx : Continuous kx := hk.comp (by fun_prop : Continuous (fun z : E4 => x - r⁻¹ • z))
    have hcy : Continuous ky := hk.comp (by fun_prop : Continuous (fun z : E4 => y - r⁻¹ • z))
    have hib := norm_integral_smul_le (hF n).1.continuous (hcx.sub hcy)
      (fun z => show ‖kx z - ky z‖ ≤ (L : ℝ) * dist x y from by
        simpa only [kx, ky, ← dist_eq_norm, dist_sub_right] using
          hL.dist_le_mul (x - r⁻¹ • z) (y - r⁻¹ • z))
    rw [dist_eq_norm, show S n x = _ from average_slice hε hr hfit hx,
      show S n y = _ from average_slice hε hr hfit hy, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hR]
    change R * ‖(∫ z, kx z • F n z ∂μ) - (∫ z, ky z • F n z ∂μ)‖ ≤ _
    have hxI : Integrable (fun z => kx z • F n z) μ := cont_integrable_ball
      (hcx.smul (hF n).1.continuous)
    have hyI : Integrable (fun z => ky z • F n z) μ := cont_integrable_ball
      (hcy.smul (hF n).1.continuous)
    rw [← integral_sub hxI hyI]
    simp_rw [← sub_smul]
    exact (mul_le_mul_of_nonneg_left
      (hib.trans (mul_le_mul_of_nonneg_left (hbd n) (by positivity))) hR).trans_eq (by ring)
  have hCB : IsCompact ClosedBall := isCompact_closedBall _ _
  let : CompactSpace ClosedBall := isCompact_iff_compactSpace.mp hCB
  let B (n : ℕ) : BoundedContinuousFunction ClosedBall V :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => S n x, (hS n).comp continuous_subtype_val⟩
  have hEq' : Equicontinuous (fun f : Set.range B => ((f : BoundedContinuousFunction ClosedBall V) : ClosedBall → V)) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun δ => (R * L * M) * δ)
    · have hh : Continuous (fun δ : ℝ => (R * L * M) * δ) := by fun_prop
      simpa only [mul_zero] using hh.tendsto 0
    · rintro x y ⟨f, n, rfl⟩
      exact hLip n x y x.2 y.2
  have hCompact : IsCompact (closure (Set.range B)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : V) (R * A * M))
      (isCompact_closedBall _ _) _ (fun _ x ⟨n, hn⟩ => by
        rw [← hn, Metric.mem_closedBall, dist_zero_right]
        exact hnorm n x x.2) hEq'
  change TotallyBounded (Set.range aLp)
  apply totallyBounded_of_dist_control B aLp (C := μ.real univ + 1) (by
    have h : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
    linarith) _ (totallyBounded_closure.mp hCompact.totallyBounded)
  intro m n
  rw [show aLp m = _ from rfl, show aLp n = _ from rfl, lp1_distance]
  have hh : (∫ x, ‖S m x - S n x‖ ∂μ) ≤ ∫ _ : E4, dist (B m) (B n) ∂μ := by
    refine setIntegral_mono_on (cont_integrable_ball ((hS m).sub (hS n)).norm)
      (integrable_const _) Metric.isOpen_ball.measurableSet (fun x hx => ?_)
    have hh := BoundedContinuousFunction.dist_coe_le_dist (f := B m) (g := B n)
      ⟨x, Metric.ball_subset_closedBall hx⟩
    change dist (S m x) (S n x) ≤ dist (B m) (B n) at hh
    exact (dist_eq_norm (S m x) (S n x)) ▸ hh
  rw [integral_const, smul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)


private def toL1 (F : E4 → V) (hF : Continuous F) : Lp V 1 μ :=
  (memLp_one_iff_integrable.mpr (cont_integrable_ball hF)).toLp F

private lemma continuous_memLp {F : E4 → V} (hF : Continuous F) (p : ℝ≥0∞) :
    MemLp F p μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn
    hF.continuousOn
  refine MemLp.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem
    (Metric.isOpen_ball.measurableSet : MeasurableSet Ball)] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

private abbrev volumeFactor : ℝ := (μ univ ^ (2 / 3 : ℝ)).toReal

private lemma integral_norm_le_lp3 {F : E4 → V} (hF : MemLp F 3 μ) :
    (∫ x, ‖F x‖ ∂μ) ≤ volumeFactor * ‖hF.toLp F‖ := by
  rw [← lpNorm_one_eq_integral_norm hF.aestronglyMeasurable, ← toReal_eLpNorm, Lp.norm_toLp]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 3)
    hF.aestronglyMeasurable
  have hV : μ univ ^ (2 / 3 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  have he : (1 / (1 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal : ℝ) = 2 / 3 := by norm_num
  rw [he] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hV) h
  simpa only [ENNReal.toReal_mul, mul_comm, volumeFactor] using h'

private lemma tendsto_lp3 {F : ℕ → E4 → V} {u : Lp V 3 μ} (hF : ∀ k, MemLp (F k) 3 μ)
    (h : Tendsto (fun k => eLpNorm (fun x => F k x - u x) 3 μ) atTop (𝓝 0)) :
    Tendsto (fun k => (hF k).toLp (F k)) atTop (𝓝 u) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hd (k : ℕ) : dist ((hF k).toLp (F k)) u =
      (eLpNorm (fun x => F k x - u x) 3 μ).toReal := by
    rw [Lp.dist_def]
    congr 1
    exact eLpNorm_congr_ae ((hF k).coeFn_toLp.sub (Filter.EventuallyEq.rfl (f := ⇑u)))
  simpa only [hd, Function.comp_def, ENNReal.toReal_zero] using h'

private lemma continuous_fderiv_norm {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : E4 → W} (hF : ContDiff ℝ ∞ F) :
    Continuous (fun x => ‖fderiv ℝ F x‖) := (hF.continuous_fderiv (by norm_num)).norm

private lemma approx_bounds {u : Lp V 3 μ} {g : Fin 4 → Lp V 3 μ} {M : ℝ}
    (hbd : ‖u‖ + ∑ i : Fin 4, ‖g i‖ ≤ M)
    (hs : ∃ F : ℕ → E4 → V,
      (∀ k, ContDiff ℝ ∞ (F k) ∧ HasCompactSupport (F k)) ∧
      Tendsto (fun k => eLpNorm (fun x => F k x - u x) 3 μ) atTop (𝓝 0) ∧
      ∀ i : Fin 4, Tendsto (fun k => eLpNorm (fun x => deriv (F k) i x - g i x) 3 μ) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ (F : E4 → V) (hF : ContDiff ℝ ∞ F), HasCompactSupport F ∧
      (∫ x, ‖F x‖ ∂μ) ≤ volumeFactor * (M + 5) ∧
      (∫ x, ‖fderiv ℝ F x‖ ∂μ) ≤ volumeFactor * (M + 5) ∧
      dist (lower (by norm_num : (1 : ℝ≥0∞) ≤ 3) u) (toL1 F hF.continuous) < η := by
  obtain ⟨F, hF, hv, hg⟩ := hs
  let F₃ (k : ℕ) := (continuous_memLp (hF k).1.continuous 3).toLp (F k)
  have hc (k : ℕ) : Continuous (fderiv ℝ (F k)) := (hF k).1.continuous_fderiv (by norm_num)
  have hdc (i : Fin 4) (k : ℕ) : Continuous (deriv (F k) i) :=
    (hc k).clm_apply continuous_const
  let D₃ (i : Fin 4) (k : ℕ) := (continuous_memLp (hdc i k) 3).toLp (deriv (F k) i)
  have hFV : Tendsto F₃ atTop (𝓝 u) := tendsto_lp3 _ hv
  have hFD (i : Fin 4) : Tendsto (D₃ i) atTop (𝓝 (g i)) := tendsto_lp3 _ (hg i)
  let hp : (1 : ℝ≥0∞) ≤ 3 := by norm_num
  have hvlower (k : ℕ) : lower hp (F₃ k) = toL1 (F k) (hF k).1.continuous :=
    Lp.ext ((lower_ae hp (F₃ k)).trans ((MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _).symm))
  have h1lim : Tendsto (fun k => toL1 (F k) (hF k).1.continuous) atTop (𝓝 (lower hp u)) := by
    simpa only [Function.comp_def, hvlower] using
      ((continuous_lower hp).tendsto u).comp hFV
  have h1ev : ∀ᶠ k in atTop, dist (lower hp u) (toL1 (F k) (hF k).1.continuous) < η := by
    filter_upwards [((tendsto_order.mp (tendsto_iff_dist_tendsto_zero.mp h1lim)).2 η hη)]
      with k hk using (dist_comm _ _).trans_lt hk
  have hFev : ∀ᶠ k in atTop, dist (F₃ k) u < 1 :=
    (tendsto_order.mp (tendsto_iff_dist_tendsto_zero.mp hFV)).2 _ zero_lt_one
  have hDev : ∀ᶠ k in atTop, ∀ i : Fin 4, dist (D₃ i k) (g i) < 1 := by
    rw [Filter.eventually_all]
    intro i
    exact (tendsto_order.mp (tendsto_iff_dist_tendsto_zero.mp (hFD i))).2 _ zero_lt_one
  obtain ⟨k, hk, hvk, hdk⟩ := (h1ev.and (hFev.and hDev)).exists
  have hJ : 0 ≤ volumeFactor := ENNReal.toReal_nonneg
  have hFu : ‖F₃ k‖ ≤ ‖u‖ + 1 := by
    have hh := norm_sub_norm_le (F₃ k) u
    have he : -F₃ k + u = -(F₃ k - u) := by abel
    rw [Lp.dist_eq_norm, he, Lp.norm_neg] at hvk
    linarith
  have hDg (i : Fin 4) : ‖D₃ i k‖ ≤ ‖g i‖ + 1 := by
    have hh := norm_sub_norm_le (D₃ i k) (g i)
    have hi := hdk i
    have he : -D₃ i k + g i = -(D₃ i k - g i) := by abel
    rw [Lp.dist_eq_norm, he, Lp.norm_neg] at hi
    linarith
  have hu : ‖u‖ ≤ M := (le_add_of_nonneg_right
    (Finset.sum_nonneg (fun i _ => norm_nonneg (g i)))).trans hbd
  have hsum : (∑ i : Fin 4, ‖g i‖) ≤ M := (le_add_of_nonneg_left (norm_nonneg u)).trans hbd
  refine ⟨F k, (hF k).1, (hF k).2, ?_, ?_, hk⟩
  · exact (integral_norm_le_lp3 _).trans
      (mul_le_mul_of_nonneg_left (hFu.trans (by linarith)) hJ)
  · calc
      (∫ x, ‖fderiv ℝ (F k) x‖ ∂μ) ≤ ∫ x, ∑ i : Fin 4, ‖deriv (F k) i x‖ ∂μ :=
        integral_mono (cont_integrable_ball (continuous_fderiv_norm (hF k).1))
          (integrable_finsetSum _ (fun i _ => cont_integrable_ball (hdc i k).norm))
          (fun x => derivative_norm_le (fderiv ℝ (F k) x))
      _ = ∑ i : Fin 4, ∫ x, ‖deriv (F k) i x‖ ∂μ :=
        integral_finsetSum _ (fun i _ => cont_integrable_ball (hdc i k).norm)
      _ ≤ ∑ i : Fin 4, volumeFactor * (‖g i‖ + 1) :=
        Finset.sum_le_sum fun i _ => (integral_norm_le_lp3 _).trans
          (mul_le_mul_of_nonneg_left (hDg i) hJ)
      _ = volumeFactor * ((∑ i : Fin 4, ‖g i‖) + 4) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        norm_num
      _ ≤ volumeFactor * (M + 5) := mul_le_mul_of_nonneg_left (by linarith) hJ

private lemma uniform_l1_approx_totallyBounded {u : ℕ → Lp V 1 μ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ η > 0, ∀ n, ∃ (F : E4 → V) (hF : ContDiff ℝ ∞ F), HasCompactSupport F ∧
      (∫ x, ‖F x‖ ∂μ) ≤ K ∧ (∫ x, ‖fderiv ℝ F x‖ ∂μ) ≤ K ∧
      dist (u n) (toL1 F hF.continuous) < η) :
    TotallyBounded (Set.range u) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro η hη
  choose F hF hSupp hNorm hDiff hclose using h (η / 3) (by positivity)
  let ε := min (1 / 32 : ℝ) (η / (100 * (K + 1)))
  let r := 1 - 4 * ε
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have he1 : ε ≤ 1 / 32 := min_le_left _ _
  have he2 : ε ≤ η / (100 * (K + 1)) := min_le_right _ _
  have hr : 3 / 4 ≤ r := by dsimp [r]; linarith
  have hr₀ : 0 < r := by linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hfit : r * (1 + ε) < 1 := by dsimp [r]; nlinarith [sq_nonneg ε]
  have hw : 4 * (1 - r + ε) * K ≤ η / 3 := by
    have he := (le_div_iff₀ (by positivity : 0 < 100 * (K + 1))).mp he2
    have hnon := mul_nonneg hε.le hK
    dsimp [r]
    nlinarith
  let S (n : ℕ) : E4 → V := smoothAverage hε r (F n)
  have hS (n : ℕ) := smoothAverage_continuous (hF n) (hSupp n) hε hr₀
  let v (n : ℕ) : Lp V 1 μ := toL1 (S n) (hS n)
  have hTB : TotallyBounded (Set.range v) :=
    average_family_totallyBounded (fun n => ⟨hF n, hSupp n⟩) hε hr₀ hfit hNorm
  have hv (n : ℕ) : dist (v n) (toL1 (F n) (hF n).continuous) ≤ η / 3 := by
    change dist ((memLp_one_iff_integrable.mpr (cont_integrable_ball (hS n))).toLp (S n))
      ((memLp_one_iff_integrable.mpr (cont_integrable_ball (hF n).continuous)).toLp (F n)) ≤ _
    rw [lp1_distance]
    exact (average_error (hF n) hr hr₁ hε hfit (hS n)).trans
      ((mul_le_mul_of_nonneg_left (hDiff n) (by linarith)).trans hw)
  obtain ⟨A, hAfin, hAcover⟩ := Metric.totallyBounded_iff.mp hTB (η / 3) (by positivity)
  refine ⟨A, hAfin, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨c, hc, hvn⟩ := Set.mem_iUnion₂.mp (hAcover (Set.mem_range_self n))
  refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
  rw [Metric.mem_ball] at hvn ⊢
  have ht := dist_triangle (u n) (v n) c
  have ht' := dist_triangle (u n) (toL1 (F n) (hF n).continuous) (v n)
  have he := hclose n
  have hf := hv n
  rw [dist_comm (v n)] at hf
  linarith

set_option maxHeartbeats 1200000 in
theorem the_same_bounded_unit_ball_first_jets_have_their_actual_l4_limits :
    ExpectedActualBoundedFirstJetsHaveStrongCriticalLimits := by
  intro u D M hWeak hbd
  have hM : 0 ≤ M := by
    refine le_trans ?_ (hbd 0)
    apply add_nonneg
    · rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
    · exact Finset.sum_nonneg fun i _ => by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  have hSupply := original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound
    (3 : ℝ) (by norm_num) (by norm_num)
  dsimp only at hSupply
  rw [show ENNReal.ofReal (3 : ℝ) = 3 by norm_num,
    show ENNReal.ofReal (4 * 3 / (4 - 3) : ℝ) = 12 by norm_num] at hSupply
  obtain ⟨C, hC, hcore⟩ := hSupply
  have hc (n : ℕ) := hcore (u n) (D n) (fun ψ hψ hK hB i => hWeak n i ψ hψ hK hB)
  have h12 (n : ℕ) : MemLp (fun x => u n x) 12 μ := (hc n).1
  have hL12 (n : ℕ) : eLpNorm (fun x => u n x) 12 μ ≤ ENNReal.ofReal (C * M) := by
    rw [← ENNReal.ofReal_toReal (h12 n).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal
      ((hc n).2.1.trans (mul_le_mul_of_nonneg_left (hbd n) hC.le))
  let u₁ (n : ℕ) : Lp V 1 μ := lower (by norm_num : (1 : ℝ≥0∞) ≤ 3) (u n)
  have hTB : TotallyBounded (Set.range u₁) := by
    apply uniform_l1_approx_totallyBounded (K := volumeFactor * (M + 5))
      (mul_nonneg ENNReal.toReal_nonneg (by linarith))
    intro η hη n
    exact approx_bounds (hbd n) (hc n).2.2 hη
  have hComp : IsCompact (closure (Set.range u₁)) :=
    (totallyBounded_closure.mpr hTB).isCompact_of_isClosed isClosed_closure
  obtain ⟨v₁, _, s, hs, hv₁⟩ := hComp.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  obtain ⟨u₄, v₃, v₄, hu₄, hv, hv₃, hv₄⟩ := strong_limits_from_l1 u h12
    ENNReal.ofReal_ne_top hL12 s hv₁.cauchySeq
  exact ⟨u₄, v₃, v₄, s, hs, hu₄, hv, hv₃, hv₄⟩

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallBoundedFirstJetsHaveTheirActualL4Limits

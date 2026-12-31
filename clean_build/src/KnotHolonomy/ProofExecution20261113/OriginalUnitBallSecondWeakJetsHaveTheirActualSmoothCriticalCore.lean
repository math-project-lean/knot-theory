import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore

universe u

abbrev E4 := S4StereographicMetric.E4
abbrev Ball := Metric.ball (0 : E4) 1
abbrev μ : Measure E4 := (volume : Measure E4).restrict Ball

abbrev D {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E4 → W) (i : Fin 4) (x : E4) :=
  fderiv ℝ f x (S4StereographicMetric.basis i)

def weak {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f d : Lp W 3 μ) (i : Fin 4) : Prop :=
  ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
    (∫ x : E4, ψ x • d x ∂μ) = -(∫ x : E4, D ψ i x • f x ∂μ)

def ExpectedActualSecondWeakSmoothCore : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (f : Lp W 3 μ) (g : Fin 4 → Lp W 3 μ) (h : Fin 4 → Fin 4 → Lp W 3 μ),
    (∀ i, weak f (g i) i) → (∀ i j, weak (g i) (h i j) j) →
    ∃ F : ℕ → E4 → W,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      Tendsto (fun n => eLpNorm (fun x => F n x - f x) 3 μ) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n => eLpNorm (fun x => D (F n) i x - g i x) 3 μ) atTop (𝓝 0)) ∧
      ∀ i j,
        Tendsto (fun n => eLpNorm (fun x => D (D (F n) i) j x - h i j x) 3 μ)
          atTop (𝓝 0)

def ExpectedActualSecondWeakCriticalCore : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W],
    ∃ C : ℝ, 0 < C ∧
    ∀ (f : Lp W 3 μ) (g : Fin 4 → Lp W 3 μ) (h : Fin 4 → Fin 4 → Lp W 3 μ),
      (∀ i, weak f (g i) i) → (∀ i j, weak (g i) (h i j) j) →
      MemLp (fun x => f x) 12 μ ∧
      (eLpNorm (fun x => f x) 12 μ).toReal ≤ C * (‖f‖ + ∑ i, ‖g i‖) ∧
      (∀ i, MemLp (fun x => g i x) 12 μ ∧
        (eLpNorm (fun x => g i x) 12 μ).toReal ≤ C * (‖g i‖ + ∑ j, ‖h i j‖)) ∧
      ∃ F : ℕ → E4 → W,
        (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
        Tendsto (fun n => eLpNorm (fun x => F n x - f x) 3 μ) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => F n x - f x) 12 μ) atTop (𝓝 0) ∧
        (∀ i,
          Tendsto (fun n => eLpNorm (fun x => D (F n) i x - g i x) 3 μ) atTop (𝓝 0) ∧
          Tendsto (fun n => eLpNorm (fun x => D (F n) i x - g i x) 12 μ) atTop (𝓝 0)) ∧
        ∀ i j,
          Tendsto (fun n => eLpNorm (fun x => D (D (F n) i) j x - h i j x) 3 μ)
            atTop (𝓝 0)

open scoped Convolution
open private dilRadius dilRadius_bounds tendsto_dilRadius mollBump
  tendsto_mollify_dilate_eLpNorm weak_ball_mollifier_deriv smooth_unit_ball_sobolev_bound
  eLpNorm_add_le_real from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

local instance {W : Type u} [TopologicalSpace W] : SecondCountableTopologyEither E4 W :=
  secondCountableTopologyEither_of_left E4 W

private lemma directional_smooth {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E4 → W} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (D f i) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private def mollifyBall {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : E4 → W) (n : ℕ) : E4 → W :=
  (fun y => Ball.indicator v (dilRadius n • y))
    ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((mollBump n).normed volume)

private lemma mollifyBall_derivative {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (v : Lp W 3 μ) (w : Fin 4 → Lp W 3 μ)
    (hw : ∀ i, weak v (w i) i) (n : ℕ) :
    ContDiff ℝ ∞ (mollifyBall v n) ∧ HasCompactSupport (mollifyBall v n) ∧
      ∀ x ∈ Ball, ∀ i, D (mollifyBall v n) i x = dilRadius n • mollifyBall (w i) n x := by
  let P (p : ℝ≥0∞) : Prop :=
    ∀ (a : Lp W p μ) (b : Fin 4 → Lp W p μ),
        (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ball →
          ∀ i, (∫ x : E4, ψ x • b i x ∂μ) = -(∫ x : E4, D ψ i x • a x ∂μ)) →
        ContDiff ℝ ∞ (mollifyBall a n) ∧ HasCompactSupport (mollifyBall a n) ∧
          ∀ x ∈ Ball, ∀ i, D (mollifyBall a n) i x =
            ((fun y => dilRadius n • Ball.indicator (b i) (dilRadius n • y))
              ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((mollBump n).normed volume)) x
  have hparent : P (ENNReal.ofReal 3) :=
    fun a b hb => weak_ball_mollifier_deriv (by norm_num : 1 ≤ (3 : ℝ)) a b hb n
  rw [show ENNReal.ofReal (3 : ℝ) = 3 by norm_num] at hparent
  have hparent' := hparent v w (fun ψ hψ i => hw i ψ hψ.1 hψ.2.1 hψ.2.2)
  refine ⟨hparent'.1, hparent'.2.1, fun x hx i => ?_⟩
  rw [hparent'.2.2 x hx i]
  let ρ := (mollBump n).normed (volume : Measure E4)
  change (∫ y, ρ (x - y) • (dilRadius n • Ball.indicator (w i) (dilRadius n • y)) ∂volume) =
    dilRadius n • ∫ y, ρ (x - y) • Ball.indicator (w i) (dilRadius n • y) ∂volume
  simp_rw [smul_comm (ρ _) (dilRadius n)]
  exact integral_smul (dilRadius n) _

private lemma mollifyBall_scaled_tendsto {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (v : Lp W 3 μ) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => a n • mollifyBall v n x - v x) 3 μ)
      atTop (𝓝 0) := by
  let v₀ : E4 → W := Ball.indicator v
  have hv₀ : MemLp v₀ 3 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr (Lp.memLp v)
  have hp3 : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
  have hv₀' : MemLp v₀ (ENNReal.ofReal (3 : ℝ)) volume := hp3 ▸ hv₀
  have hGlobal :
      Tendsto (fun n => eLpNorm (fun x => mollifyBall v n x - v₀ x) 3 volume)
        atTop (𝓝 0) := by
    simpa only [hp3, mollifyBall, v₀] using tendsto_mollify_dilate_eLpNorm (by norm_num : 1 < (3 : ℝ)) hv₀'
  have hScale : Tendsto (fun n => ‖a n‖ₑ) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_enorm.continuousAt.tendsto.comp ha
  have hShift : Tendsto (fun n => ‖a n - 1‖ₑ) atTop (𝓝 0) := by
    have h := ha.sub_const 1
    simpa [Function.comp_def] using continuous_enorm.continuousAt.tendsto.comp h
  have hMajor : Tendsto
      (fun n => ‖a n‖ₑ * eLpNorm (fun x => mollifyBall v n x - v₀ x) 3 volume +
        ‖a n - 1‖ₑ * eLpNorm v₀ 3 volume) atTop (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.mul hScale
      (Or.inl one_ne_zero) hGlobal (Or.inr ENNReal.one_ne_top)
    have h₂ := ENNReal.Tendsto.mul_const hShift (Or.inr hv₀.eLpNorm_lt_top.ne)
    simpa using h₁.add h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMajor
    (fun _ => bot_le) fun n => ?_
  have hr : dilRadius n ≠ 0 := by
    have h := (dilRadius_bounds n).1
    positivity
  have hMoll : AEStronglyMeasurable (mollifyBall v n) volume :=
    (hv₀.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hr)).convolution _
      (mollBump n).continuous_normed.aestronglyMeasurable
  have hAE : (fun x => a n • mollifyBall v n x - v x) =ᵐ[μ]
      (fun x => a n • (mollifyBall v n x - v₀ x) + (a n - 1) • v₀ x) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hv : v₀ x = v x := Set.indicator_of_mem hx _
    rw [hv]
    first | module
  rw [eLpNorm_congr_ae hAE]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  refine (eLpNorm_add_le_real (by norm_num : 1 ≤ (3 : ℝ≥0∞))
    ((hMoll.sub hv₀.aestronglyMeasurable).const_smul (a n))
    (hv₀.aestronglyMeasurable.const_smul (a n - 1))).trans_eq ?_
  exact congrArg₂ (· + ·) (eLpNorm_const_smul (a n) _ _ _)
    (eLpNorm_const_smul (a n - 1) _ _ _)

theorem the_same_unit_ball_second_weak_jets_have_their_actual_smooth_core :
    ExpectedActualSecondWeakSmoothCore.{u} := by
  intro W _ _ _ f g h hfg hgh
  let F : ℕ → E4 → W := mollifyBall f
  have hw := fun n => mollifyBall_derivative f g hfg n
  have hw₂ := fun i n => mollifyBall_derivative (g i) (h i) (hgh i) n
  have hD : ∀ n i x, x ∈ Ball → D (F n) i x = dilRadius n • mollifyBall (g i) n x :=
    fun n i x hx => (hw n).2.2 x hx i
  have hD₂ : ∀ n i j x, x ∈ Ball →
      D (D (F n) i) j x = dilRadius n ^ 2 • mollifyBall (h i j) n x := by
    intro n i j x hx
    have hloc : D (F n) i =ᶠ[𝓝 x] dilRadius n • mollifyBall (g i) n := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact hD n i y hy
    change fderiv ℝ (D (F n) i) x (S4StereographicMetric.basis j) = _
    rw [hloc.fderiv_eq, fderiv_const_smul_field]
    change dilRadius n • D (mollifyBall (g i) n) j x = _
    rw [(hw₂ i n).2.2 x hx j, smul_smul, pow_two]
  refine ⟨F, fun n => ⟨(hw n).1, (hw n).2.1⟩, ?_, ?_, ?_⟩
  · simpa only [F, one_smul] using
      mollifyBall_scaled_tendsto f (fun _ => 1) tendsto_const_nhds
  · intro i
    refine (mollifyBall_scaled_tendsto (g i) dilRadius tendsto_dilRadius).congr (fun n => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [hD n i x hx]
  · intro i j
    have ha : Tendsto (fun n => dilRadius n ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_dilRadius.pow 2
    refine (mollifyBall_scaled_tendsto (h i j) (fun n => dilRadius n ^ 2) ha).congr (fun n => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [hD₂ n i j x hx]



/-- A finite collection of supporting functionals gives a smooth scalar approximation to
the norm on a compact set. Its Lipschitz bound is independent of the collection. -/
private lemma smooth_norm_probe {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set W} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : W → ℝ, ContDiff ℝ ∞ p ∧ LipschitzWith 1 p ∧ p 0 = 0 ∧
      ∀ w ∈ K, ‖w‖ - ε ≤ p w := by
  classical
  let I := {ℓ : W →L[ℝ] ℝ // ‖ℓ‖ ≤ 1}
  let U (i : I) : Set W := {w | ‖w‖ - ε / 2 < i.val w}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U
    (fun i => isOpen_lt (continuous_norm.sub continuous_const) i.val.continuous) (by
      intro w _
      obtain ⟨ℓ, hℓ, heq⟩ := exists_dual_vector'' ℝ w
      exact mem_iUnion.mpr ⟨⟨ℓ, hℓ⟩, by change ‖w‖ - ε / 2 < ℓ w; rw [heq]; exact sub_lt_self _ (by positivity)⟩)
  let zeroProbe : I := ⟨0, by simp⟩
  let t := insert zeroProbe s
  have ht : t.Nonempty := ⟨zeroProbe, Finset.mem_insert_self _ _⟩
  let m : ℝ := t.card
  have hm : 1 ≤ m := by
    change (1 : ℝ) ≤ (t.card : ℝ)
    exact_mod_cast (show 1 ≤ t.card from ht.card_pos)
  let a := (Real.log m + 1) / (ε / 2)
  have ha : 0 < a := div_pos (by linarith [Real.log_nonneg hm]) (by positivity)
  have hlog : Real.log m ≤ a * (ε / 2) := by
    dsimp only [a]
    rw [div_mul_cancel₀ _ (by positivity : ε / 2 ≠ 0)]
    linarith
  let Q (w : W) : ℝ := ∑ i ∈ t, Real.exp (a * i.val w)
  have hQ (w : W) : 0 < Q w :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ht
  let p (w : W) : ℝ := (Real.log (Q w) - Real.log m) / a
  have hSmoothQ : ContDiff ℝ ∞ Q := by
    unfold Q
    exact ContDiff.sum fun i _ => (contDiff_const.mul i.val.contDiff).exp
  have hSmooth : ContDiff ℝ ∞ p :=
    ((hSmoothQ.log fun w => (hQ w).ne').sub contDiff_const).div_const a
  have h0 : p 0 = 0 := by simp [p, Q, m]
  have hdiff (z w : W) : p z - p w ≤ ‖z - w‖ := by
    have hQ_le : Q z ≤ Real.exp (a * ‖z - w‖) * Q w := by
      unfold Q
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlinear : i.val z - i.val w ≤ ‖z - w‖ := by
        rw [← map_sub]
        calc
          i.val (z - w) ≤ ‖i.val (z - w)‖ := le_abs_self _
          _ ≤ ‖i.val‖ * ‖z - w‖ := i.val.le_opNorm _
          _ ≤ ‖z - w‖ := mul_le_of_le_one_left (norm_nonneg _) i.property
      linarith [mul_le_mul_of_nonneg_left hlinear ha.le]
    have hlog_le := Real.log_le_log (hQ z) hQ_le
    rw [Real.log_mul (Real.exp_pos _).ne' (hQ w).ne', Real.log_exp] at hlog_le
    dsimp only [p]
    rw [← sub_div, div_le_iff₀ ha]
    linarith
  have hLip : LipschitzWith 1 p := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    exact ⟨hdiff z w, by simpa [norm_sub_rev] using hdiff w z⟩
  refine ⟨p, hSmooth, hLip, h0, fun w hw => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hw)
  obtain ⟨hi_mem, hiU⟩ := mem_iUnion.mp hi
  have hi₁ : i ∈ t := Finset.mem_insert_of_mem hi_mem
  have hi₂ : ‖w‖ - ε / 2 < i.val w := hiU
  have hQ_ge : Real.exp (a * i.val w) ≤ Q w :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos (a * j.val w)).le) hi₁
  have hlog_ge := Real.log_le_log (Real.exp_pos _) hQ_ge
  rw [Real.log_exp] at hlog_ge
  dsimp only [p]
  rw [le_div_iff₀ ha]
  linarith [mul_le_mul_of_nonneg_left hi₂.le ha.le]

private def SmoothBallBound (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : ℝ) : Prop :=
  ∀ (f : E4 → W), ContDiff ℝ ∞ f →
    eLpNorm f 12 μ ≤ ENNReal.ofReal C *
      (eLpNorm f 3 μ + ∑ i : Fin 4, eLpNorm (D f i) 3 μ)

private lemma smooth_ball_bound_for_banach :
    ∃ C > (0 : ℝ), ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W],
      SmoothBallBound W C := by
  have hscalar :
      ∃ C > (0 : ℝ), SmoothBallBound ℝ C := by
    simpa only [SmoothBallBound, show ENNReal.ofReal (3 : ℝ) = 3 by norm_num,
      show ENNReal.ofReal (4 * 3 / (4 - 3) : ℝ) = 12 by norm_num] using
      smooth_unit_ball_sobolev_bound ℝ 3 (by norm_num) (by norm_num)
  obtain ⟨C, hC, hScalar⟩ := hscalar
  refine ⟨C, hC, fun W _ _ f hf => ?_⟩
  let K := f '' Metric.closedBall (0 : E4) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image hf.continuous
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp hLip h0 hApprox using fun n => smooth_norm_probe hK (hε n)
  have hNorm (n : ℕ) (w : W) : ‖p n w‖ ≤ ‖w‖ := by
    simpa [h0 n, dist_eq_norm] using (hLip n).dist_le_mul w 0
  have hD (n : ℕ) (i : Fin 4) (x : E4) : ‖D (p n ∘ f) i x‖ ≤ ‖D f i x‖ := by
    change ‖fderiv ℝ (p n ∘ f) x (S4StereographicMetric.basis i)‖ ≤ _
    rw [fderiv_comp x ((hp n).differentiable (by simp) _) (hf.differentiable (by simp) x),
      ContinuousLinearMap.comp_apply]
    calc
      ‖fderiv ℝ (p n) (f x) (D f i x)‖ ≤ ‖fderiv ℝ (p n) (f x)‖ * ‖D f i x‖ :=
        (fderiv ℝ (p n) (f x)).le_opNorm _
      _ ≤ ‖D f i x‖ := mul_le_of_le_one_left (norm_nonneg _) (by
        simpa using (norm_fderiv_le_of_lipschitz ℝ (x₀ := f x) (hLip n)))
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (p n ∘ f) := (hp n).comp hf
  have hBound (n : ℕ) : eLpNorm (p n ∘ f) 12 μ ≤
      ENNReal.ofReal C * (eLpNorm f 3 μ + ∑ i : Fin 4, eLpNorm (D f i) 3 μ) := by
    refine (hScalar (p n ∘ f) (hSmooth n)).trans ?_
    gcongr
    · exact eLpNorm_mono_ae (hSmooth n).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => hNorm n (f x))
    · exact eLpNorm_mono_ae (directional_smooth (hSmooth n) _).continuous.aestronglyMeasurable
        (Eventually.of_forall (hD n _))
  have hAE : ∀ᵐ x ∂μ, Tendsto (fun n => p n (f x)) atTop (𝓝 ‖f x‖) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hxK : f x ∈ K := mem_image_of_mem _ (Metric.ball_subset_closedBall hx)
    have hlo : Tendsto (fun n => ‖f x‖ - ε n) atTop (𝓝 ‖f x‖) := by
      simpa using tendsto_const_nhds.sub hεlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun n => hApprox n (f x) hxK) fun n => ?_
    exact (le_abs_self _).trans (hNorm n (f x))
  rw [← eLpNorm_norm f hf.continuous.aestronglyMeasurable]
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hBound)
    (fun n => (hSmooth n).continuous.aestronglyMeasurable)
    hf.continuous.norm.aestronglyMeasurable hAE



private lemma eLpNorm_three_le_add_error {W : Type u} [NormedAddCommGroup W]
    (a b : E4 → W) :
    eLpNorm a 3 μ ≤ eLpNorm b 3 μ + eLpNorm (a - b) 3 μ := by
  calc
    eLpNorm a 3 μ = eLpNorm (b + (a - b)) 3 μ := by rw [add_sub_cancel]
    _ ≤ _ := eLpNorm_add_le (by norm_num : 1 ≤ (3 : ℝ≥0∞))

/-- Transfer the smooth bound along one simultaneous strong sequence. -/
private lemma bound_at_strong_three_limit {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {C : ℝ} (hC : SmoothBallBound W C)
    {F : ℕ → E4 → W} (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (v : E4 → W) (g : Fin 4 → E4 → W) (hv : AEStronglyMeasurable v μ)
    (h₀ : Tendsto (fun n => eLpNorm (F n - v) 3 μ) atTop (𝓝 0))
    (h₁ : ∀ i, Tendsto (fun n => eLpNorm (D (F n) i - g i) 3 μ) atTop (𝓝 0)) :
    eLpNorm v 12 μ ≤ ENNReal.ofReal C *
      (eLpNorm v 3 μ + ∑ i : Fin 4, eLpNorm (g i) 3 μ) := by
  obtain ⟨ns, hns, hAE⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (3 : ℝ≥0∞) ≠ 0) h₀).exists_seq_tendsto_ae
  let bound : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal C * ((eLpNorm v 3 μ + eLpNorm (F n - v) 3 μ) +
      ∑ i : Fin 4, (eLpNorm (g i) 3 μ + eLpNorm (D (F n) i - g i) 3 μ))
  have hleft :
      Tendsto (fun n => eLpNorm v 3 μ + eLpNorm (F n - v) 3 μ) atTop
        (𝓝 (eLpNorm v 3 μ)) := by
    simpa using (tendsto_const_nhds (x := eLpNorm v 3 μ)).add h₀
  have hright : Tendsto (fun n => ∑ i : Fin 4,
      (eLpNorm (g i) 3 μ + eLpNorm (D (F n) i - g i) 3 μ)) atTop
        (𝓝 (∑ i : Fin 4, eLpNorm (g i) 3 μ)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa using (tendsto_const_nhds (x := eLpNorm (g i) 3 μ)).add (h₁ i)
  have hbound : Tendsto bound atTop (𝓝 (ENNReal.ofReal C *
      (eLpNorm v 3 μ + ∑ i : Fin 4, eLpNorm (g i) 3 μ))) :=
    ENNReal.Tendsto.const_mul (hleft.add hright) (Or.inr ENNReal.ofReal_ne_top)
  calc
    eLpNorm v 12 μ ≤ liminf (fun k => eLpNorm (F (ns k)) 12 μ) atTop :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun k => (hF (ns k)).continuous.aestronglyMeasurable) v hv hAE
    _ ≤ liminf (fun k => bound (ns k)) atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
        (by isBoundedDefault) (by isBoundedDefault)
      refine (hC (F (ns k)) (hF (ns k))).trans
        (mul_le_mul_of_nonneg_left (add_le_add (eLpNorm_three_le_add_error _ _) ?_) bot_le)
      exact Finset.sum_le_sum fun i _ => eLpNorm_three_le_add_error _ _
    _ = _ := (hbound.comp hns.tendsto_atTop).liminf_eq

/-- Apply the bound to the difference of a fixed smooth member and the approximating
sequence. This controls the L¹² error by the actual L³ errors of the same member. -/
private lemma strong_twelve_of_strong_three_jets {W : Type u}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {C : ℝ} (hC : SmoothBallBound W C)
    {F : ℕ → E4 → W} (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (v : E4 → W) (g : Fin 4 → E4 → W) (hv : AEStronglyMeasurable v μ)
    (h₀ : Tendsto (fun n => eLpNorm (F n - v) 3 μ) atTop (𝓝 0))
    (h₁ : ∀ i, Tendsto (fun n => eLpNorm (D (F n) i - g i) 3 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n - v) 12 μ) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ i : Fin 4, eLpNorm (D (F n) i - g i) 3 μ)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun i _ => h₁ i
  have hlim : Tendsto (fun n => ENNReal.ofReal C *
      (eLpNorm (F n - v) 3 μ + ∑ i : Fin 4, eLpNorm (D (F n) i - g i) 3 μ))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (h₀.add hsum) (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => ?_
  have h₀' : Tendsto (fun m => eLpNorm ((F n - F m) - (F n - v)) 3 μ)
      atTop (𝓝 0) := h₀.congr fun m => by
    rw [show (F n - F m) - (F n - v) = v - F m by abel, eLpNorm_sub_comm]
  have h₁' (i : Fin 4) : Tendsto
      (fun m => eLpNorm (D (F n - F m) i - (D (F n) i - g i)) 3 μ)
      atTop (𝓝 0) := (h₁ i).congr fun m => by
    have hD : D (F n - F m) i = D (F n) i - D (F m) i := by
      funext x
      change fderiv ℝ (F n - F m) x (S4StereographicMetric.basis i) = _
      rw [fderiv_sub ((hF n).differentiable (by simp) x) ((hF m).differentiable (by simp) x)]
      rfl
    rw [hD, show (D (F n) i - D (F m) i) - (D (F n) i - g i) = g i - D (F m) i by abel,
      eLpNorm_sub_comm]
  exact bound_at_strong_three_limit hC (fun m => (hF n).sub (hF m)) (F n - v)
    (fun i => D (F n) i - g i) ((hF n).continuous.aestronglyMeasurable.sub hv) h₀' h₁'

private lemma critical_bound_for_lp_jet {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Fact (1 ≤ (3 : ℝ≥0∞))] {C : ℝ} (hCpos : 0 < C) (hC : SmoothBallBound W C)
    {F : ℕ → E4 → W} (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (v : Lp W 3 μ) (g : Fin 4 → Lp W 3 μ)
    (h₀ : Tendsto (fun n => eLpNorm (F n - (v : E4 → W)) 3 μ) atTop (𝓝 0))
    (h₁ : ∀ i, Tendsto (fun n => eLpNorm (D (F n) i - (g i : E4 → W)) 3 μ) atTop (𝓝 0)) :
    MemLp (fun x => v x) 12 μ ∧
      (eLpNorm (fun x => v x) 12 μ).toReal ≤ C * (‖v‖ + ∑ i, ‖g i‖) ∧
      Tendsto (fun n => eLpNorm (F n - (v : E4 → W)) 12 μ) atTop (𝓝 0) := by
  have hv := Lp.aestronglyMeasurable v
  have hbound :=
    bound_at_strong_three_limit hC hF v (fun i => g i) hv h₀ h₁
  have hV := Lp.eLpNorm_ne_top v
  have hG (i : Fin 4) : eLpNorm (fun x => g i x) 3 μ ≠ (∞ : ℝ≥0∞) := Lp.eLpNorm_ne_top (g i)
  have hSum : (∑ i : Fin 4, eLpNorm (fun x => g i x) 3 μ) ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.sum_lt_top.mpr fun i _ => (hG i).lt_top).ne
  have hFinite := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) (ENNReal.add_ne_top.mpr ⟨hV, hSum⟩)
  refine ⟨hbound.trans_lt hFinite.lt_top, ?_,
    strong_twelve_of_strong_three_jets hC hF v (fun i => g i) hv h₀ h₁⟩
  have hReal := ENNReal.toReal_mono hFinite hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCpos.le, ENNReal.toReal_add hV hSum,
    ENNReal.toReal_sum (fun i _ => hG i)] at hReal
  simpa only [← Lp.norm_def] using hReal

theorem the_same_unit_ball_second_weak_jets_have_their_actual_critical_core :
    ExpectedActualSecondWeakCriticalCore.{u} := by
  intro W instNormed instSpace instComplete
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C, hCpos, hC⟩ := smooth_ball_bound_for_banach.{u}
  refine ⟨C, hCpos, fun f g h hfg hgh => ?_⟩
  obtain ⟨F, hF, h₀, h₁, h₂⟩ :=
    the_same_unit_ball_second_weak_jets_have_their_actual_smooth_core W f g h hfg hgh
  obtain ⟨hf₁₂, hfBound, h₀₁₂⟩ :=
    critical_bound_for_lp_jet hCpos (hC W) (fun n => (hF n).1) f g h₀ h₁
  have hRows (i : Fin 4) :=
    critical_bound_for_lp_jet hCpos (hC W) (fun n => directional_smooth (hF n).1 i)
      (g i) (h i) (h₁ i) (h₂ i)
  exact ⟨hf₁₂, hfBound, fun i => ⟨(hRows i).1, (hRows i).2.1⟩,
    F, hF, h₀, h₀₁₂, fun i => ⟨h₁ i, (hRows i).2.2⟩, h₂⟩


end KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore

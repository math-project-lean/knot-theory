import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation

universe u

open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball μ D)

def weakSixDirection {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E4 → E) (i : Fin 4) : Prop :=
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ball →
    (∫ x, φ x • g x ∂μ) = -(∫ x, D φ i x • f x ∂μ)

def IsStrongSixApproximation {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → E4 → E) (g : E4 → E) : Prop :=
  (∀ n, MemLp (f n) 6 μ) ∧ MemLp g 6 μ ∧
    Tendsto (fun n => eLpNorm (fun x => f n x - g x) 6 μ) atTop (𝓝 0)

def ExpectedActualWeakSixJetHasItsOneSmoothInteriorApproximation : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E4 → E) (g : Fin 4 → E4 → E) (h : Fin 4 → Fin 4 → E4 → E),
    MemLp f 6 μ → (∀ i, MemLp (g i) 6 μ ∧ weakSixDirection f (g i) i) →
    (∀ j i, MemLp (h j i) 6 μ ∧ weakSixDirection (g i) (h j i) j) →
    ∃ F : ℕ → E4 → E,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      IsStrongSixApproximation F f ∧
      (∀ i, IsStrongSixApproximation (fun n => D (F n) i) (g i)) ∧
      (∀ j i, IsStrongSixApproximation (fun n => D (D (F n) i) j) (h j i)) ∧
      (ContinuousOn f Ball → (∀ i, ContinuousOn (g i) Ball) →
        ∀ K : Set E4, IsCompact K → K ⊆ Ball →
          TendstoUniformlyOn F f atTop K ∧
          (∀ i, TendstoUniformlyOn (fun n => D (F n) i) (g i) atTop K) ∧
          ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K → ∀ i, ‖D (F n) i x‖ ≤ M ∧ ‖g i x‖ ≤ M)

open scoped Convolution
open private dilRadius dilRadius_bounds tendsto_dilRadius mollEps tendsto_mollEps mollBump
  tendsto_mollify_dilate_eLpNorm weak_ball_mollifier_deriv eLpNorm_add_le_real from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct

local instance {E : Type u} [TopologicalSpace E] : SecondCountableTopologyEither E4 E :=
  secondCountableTopologyEither_of_left E4 E

local instance : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma directional_smooth {f : E4 → E} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (D f i) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

omit [NormedSpace ℝ E] in
private lemma continuous_memLp_restrict (f : E4 → E) (hf : Continuous f) : MemLp f 6 μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

private def dilatedZeroExtension (v : E4 → E) (n : ℕ) (y : E4) : E :=
  Ball.indicator v (dilRadius n • y)

private def mollifyBall (v : E4 → E) (n : ℕ) : E4 → E :=
  dilatedZeroExtension v n
    ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((mollBump n).normed volume)

private lemma dilRadius_pos (n : ℕ) : 0 < dilRadius n :=
  lt_of_lt_of_le (by norm_num) (dilRadius_bounds n).1

private lemma mollifyBall_congr_ae {v w : E4 → E} (heq : v =ᵐ[μ] w) (n : ℕ) :
    mollifyBall v n = mollifyBall w n := by
  have h₀ := (ae_eq_restrict_iff_indicator_ae_eq Metric.isOpen_ball.measurableSet).mp heq
  exact convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ).flip
    (h₀.comp_tendsto (Measure.quasiMeasurePreserving_smul volume (dilRadius_pos n).ne').tendsto_ae)
    EventuallyEq.rfl

omit [NormedSpace ℝ E] in
private lemma dilatedZeroExtension_aestronglyMeasurable {v : E4 → E}
    (hv : MemLp v 6 μ) (n : ℕ) :
    AEStronglyMeasurable (dilatedZeroExtension v n) volume :=
  let hv₀ := (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr hv
  hv₀.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume (dilRadius_pos n).ne')

variable [CompleteSpace E]

private lemma mollifyBall_derivative (v : E4 → E) (w : Fin 4 → E4 → E)
    (hv : MemLp v 6 μ) (hw : ∀ i, MemLp (w i) 6 μ ∧ weakSixDirection v (w i) i) (n : ℕ) :
    ContDiff ℝ ∞ (mollifyBall v n) ∧ HasCompactSupport (mollifyBall v n) ∧
      ∀ x ∈ Ball, ∀ i, D (mollifyBall v n) i x = dilRadius n • mollifyBall (w i) n x := by
  let P (p : ℝ≥0∞) : Prop :=
    ∀ (a : Lp E p μ) (b : Fin 4 → Lp E p μ),
      (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ball →
        ∀ i, (∫ x : E4, ψ x • b i x ∂μ) = -(∫ x : E4, D ψ i x • a x ∂μ)) →
      ContDiff ℝ ∞ (mollifyBall a n) ∧ HasCompactSupport (mollifyBall a n) ∧
        ∀ x ∈ Ball, ∀ i, D (mollifyBall a n) i x =
          ((fun y => dilRadius n • Ball.indicator (b i) (dilRadius n • y))
            ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((mollBump n).normed volume)) x
  have hparent : P (ENNReal.ofReal 6) :=
    fun a b hb => weak_ball_mollifier_deriv (by norm_num : 1 ≤ (6 : ℝ)) a b hb n
  rw [show ENNReal.ofReal (6 : ℝ) = 6 by norm_num] at hparent
  let a := hv.toLp v
  let b (i : Fin 4) := (hw i).1.toLp (w i)
  have ha : (a : E4 → E) =ᵐ[μ] v := hv.coeFn_toLp
  have hb (i : Fin 4) : (b i : E4 → E) =ᵐ[μ] w i := (hw i).1.coeFn_toLp
  have hrows := hparent a b fun ψ hψ i => by
    have hleft : (∫ x : E4, ψ x • b i x ∂μ) = ∫ x : E4, ψ x • w i x ∂μ :=
      integral_congr_ae ((hb i).mono fun x hx => congrArg (ψ x • ·) hx)
    have hright : (∫ x : E4, D ψ i x • a x ∂μ) = ∫ x : E4, D ψ i x • v x ∂μ :=
      integral_congr_ae (ha.mono fun x hx => congrArg (D ψ i x • ·) hx)
    rw [hleft, hright]
    exact (hw i).2 ψ hψ.1 hψ.2.1 hψ.2.2
  rw [← mollifyBall_congr_ae ha n]
  refine ⟨hrows.1, hrows.2.1, fun x hx i => ?_⟩
  rw [hrows.2.2 x hx i, ← mollifyBall_congr_ae (hb i) n]
  let ρ := (mollBump n).normed (volume : Measure E4)
  change (∫ y, ρ (x - y) • (dilRadius n • Ball.indicator (b i) (dilRadius n • y)) ∂volume) =
    dilRadius n • ∫ y, ρ (x - y) • Ball.indicator (b i) (dilRadius n • y) ∂volume
  simp_rw [smul_comm (ρ _) (dilRadius n)]
  exact integral_smul (dilRadius n) _

private lemma mollifyBall_scaled_tendsto (v : E4 → E) (hv : MemLp v 6 μ)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => a n • mollifyBall v n x - v x) 6 μ)
      atTop (𝓝 0) := by
  let v₀ : E4 → E := Ball.indicator v
  have hv₀ : MemLp v₀ 6 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr hv
  have hp6 : ENNReal.ofReal (6 : ℝ) = 6 := by norm_num
  have hv₀' : MemLp v₀ (ENNReal.ofReal (6 : ℝ)) volume := hp6 ▸ hv₀
  have hGlobal :
      Tendsto (fun n => eLpNorm (fun x => mollifyBall v n x - v₀ x) 6 volume)
        atTop (𝓝 0) := by
    have h := tendsto_mollify_dilate_eLpNorm (by norm_num : 1 < (6 : ℝ)) hv₀'
    rw [hp6] at h
    exact h
  have hScale : Tendsto (fun n => ‖a n‖ₑ) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_enorm.continuousAt.tendsto.comp ha
  have hShift : Tendsto (fun n => ‖a n - 1‖ₑ) atTop (𝓝 0) := by
    have h := ha.sub_const 1
    simpa [Function.comp_def] using continuous_enorm.continuousAt.tendsto.comp h
  have hMajor : Tendsto
      (fun n => ‖a n‖ₑ * eLpNorm (fun x => mollifyBall v n x - v₀ x) 6 volume +
        ‖a n - 1‖ₑ * eLpNorm v₀ 6 volume) atTop (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.mul hScale
      (Or.inl one_ne_zero) hGlobal (Or.inr ENNReal.one_ne_top)
    have h₂ := ENNReal.Tendsto.mul_const hShift (Or.inr hv₀.eLpNorm_lt_top.ne)
    simpa using h₁.add h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMajor
    (fun _ => bot_le) fun n => ?_
  have hMoll : AEStronglyMeasurable (mollifyBall v n) volume :=
    (dilatedZeroExtension_aestronglyMeasurable hv n).convolution _
      (mollBump n).continuous_normed.aestronglyMeasurable
  have hAE : (fun x => a n • mollifyBall v n x - v x) =ᵐ[μ]
      (fun x => a n • (mollifyBall v n x - v₀ x) + (a n - 1) • v₀ x) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hvx : v₀ x = v x := Set.indicator_of_mem hx _
    rw [hvx]
    first | module
  rw [eLpNorm_congr_ae hAE]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  refine (eLpNorm_add_le_real (by norm_num : 1 ≤ (6 : ℝ≥0∞))
    ((hMoll.sub hv₀.aestronglyMeasurable).const_smul (a n))
    (hv₀.aestronglyMeasurable.const_smul (a n - 1))).trans_eq ?_
  exact congrArg₂ (· + ·) (eLpNorm_const_smul (a n) _ _ _)
    (eLpNorm_const_smul (a n - 1) _ _ _)

/-- A closed ball strictly inside the original ball buffers all the compact's mollifier samples. -/
private lemma compact_ball_buffer {K : Set E4} (hK : IsCompact K) (hKB : K ⊆ Ball) :
    ∃ R : ℝ, 1 / 4 ≤ R ∧ R < 1 ∧ K ⊆ Metric.closedBall (0 : E4) R := by
  have hL : IsCompact (insert (0 : E4) K) := hK.insert _
  obtain ⟨x, hx, hmax⟩ :=
    hL.exists_isMaxOn (Set.insert_nonempty _ _) continuous_norm.continuousOn
  have hxB : x ∈ Ball := by
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Metric.mem_ball_self (by norm_num)
    · exact hKB hx
  have hxlt : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hxB
  refine ⟨max (1 / 4) ‖x‖, le_max_left _ _, max_lt (by norm_num) hxlt, fun y hy => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hmax (Set.mem_insert_of_mem _ hy)).trans (le_max_right _ _)

private lemma dilated_mollifier_sample {R : ℝ} (hR : 1 / 4 ≤ R) (hR₁ : R < 1)
    (n : ℕ) {x y : E4} (hx : x ∈ Metric.closedBall (0 : E4) R)
    (hy : y ∈ Metric.ball x (mollEps n)) :
    dilRadius n • y ∈ Metric.closedBall (0 : E4) R ∧
      dist (dilRadius n • y) x ≤ mollEps n + (1 - dilRadius n) := by
  let r := dilRadius n
  have hr₀ : 0 ≤ r := (dilRadius_pos n).le
  have hr₁ : r ≤ 1 := (dilRadius_bounds n).2.1.le
  have he₀ : 0 ≤ mollEps n := (dilRadius_bounds n).2.2.1.le
  have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hxy : ‖y - x‖ ≤ mollEps n := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hy.le
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul_of_nonneg hr₀]
    calc
      r * ‖y‖ ≤ r * (R + mollEps n) := by
        apply mul_le_mul_of_nonneg_left _ hr₀
        have hTriangle := norm_add_le (y - x) x
        rw [sub_add_cancel] at hTriangle
        linarith
      _ = r * R + r * mollEps n := mul_add _ _ _
      _ ≤ r * R + (1 - r) * R := by
        refine add_le_add le_rfl ?_
        calc
          r * mollEps n ≤ mollEps n := mul_le_of_le_one_left he₀ hr₁
          _ = (1 - r) * (1 / 4) := by change (1 - r) / 4 = _; ring
          _ ≤ (1 - r) * R := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hr₁)
      _ = R := by ring
  · rw [dist_eq_norm]
    change ‖r • y - x‖ ≤ _
    have heq : r • y - x = r • (y - x) - (1 - r) • x := by module
    rw [heq]
    calc
      ‖r • (y - x) - (1 - r) • x‖ ≤ ‖r • (y - x)‖ + ‖(1 - r) • x‖ := norm_sub_le _ _
      _ = r * ‖y - x‖ + (1 - r) * ‖x‖ := by
        rw [norm_smul_of_nonneg hr₀, norm_smul_of_nonneg (sub_nonneg.mpr hr₁)]
      _ ≤ _ := add_le_add
        ((mul_le_mul_of_nonneg_left hxy hr₀).trans (mul_le_of_le_one_left he₀ hr₁))
        (mul_le_of_le_one_right (sub_nonneg.mpr hr₁) (hxR.trans hR₁.le))

private lemma mollifyBall_dist_le (v : E4 → E) (hv : MemLp v 6 μ)
    (n : ℕ) (x : E4) (z : E) {ε : ℝ} (hε : 0 ≤ ε)
    (hnear : ∀ y ∈ Metric.ball x (mollEps n), dist (dilatedZeroExtension v n y) z ≤ ε) :
    dist (mollifyBall v n x) z ≤ ε := by
  unfold mollifyBall
  rw [convolution_flip]
  exact dist_convolution_le hε (mollBump n).support_normed_eq.subset
    (mollBump n).nonneg_normed (mollBump n).integral_normed
    (dilatedZeroExtension_aestronglyMeasurable hv n) hnear

/-- Value convergence and a bound obtained directly from the same normalized convolution. -/
private lemma mollifyBall_scaled_uniform (v : E4 → E) (hv : MemLp v 6 μ)
    (hvc : ContinuousOn v Ball) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1))
    (haBounds : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    {K : Set E4} (hK : IsCompact K) (hKB : K ⊆ Ball) :
    TendstoUniformlyOn (fun n x => a n • mollifyBall v n x) v atTop K ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K → ‖a n • mollifyBall v n x‖ ≤ M ∧ ‖v x‖ ≤ M := by
  obtain ⟨R, hR, hR₁, hKR⟩ := compact_ball_buffer hK hKB
  let L := Metric.closedBall (0 : E4) R
  have hLB : L ⊆ Ball := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((by simpa only [L, Metric.mem_closedBall, dist_zero_right] using hx) : ‖x‖ ≤ R).trans_lt hR₁
  have hL : IsCompact L := isCompact_closedBall _ _
  have hvcL : ContinuousOn v L := hvc.mono hLB
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hvcL
  let M : ℝ := max 0 C
  have hM : 0 ≤ M := le_max_left _ _
  have hnorm : ∀ x ∈ L, ‖v x‖ ≤ M := fun x hx => (hC x hx).trans (le_max_right _ _)
  have hsamples (n : ℕ) {x y : E4} (hx : x ∈ K) (hy : y ∈ Metric.ball x (mollEps n)) :
      dilatedZeroExtension v n y = v (dilRadius n • y) ∧
        dilRadius n • y ∈ L ∧ dist (dilRadius n • y) x ≤ mollEps n + (1 - dilRadius n) := by
    obtain ⟨hmem, hdist⟩ := dilated_mollifier_sample hR hR₁ n (hKR hx) hy
    exact ⟨Set.indicator_of_mem (hLB hmem) _, hmem, hdist⟩
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.mp
      (hL.uniformContinuousOn_of_continuous hvcL) (ε / 2) (half_pos hε)
    have hStep : Tendsto (fun n => mollEps n + (1 - dilRadius n)) atTop (𝓝 0) := by
      simpa using tendsto_mollEps.add ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_dilRadius)
    have hScale : Tendsto (fun n => ‖a n - 1‖ * M) atTop (𝓝 0) := by
      simpa using (ha.sub_const 1).norm.mul_const M
    filter_upwards [hStep.eventually (gt_mem_nhds hδ),
      hScale.eventually (gt_mem_nhds (half_pos hε))] with n hn hscale x hx
    have hconv := mollifyBall_dist_le v hv n x (v x) (half_pos hε).le (fun y hy => by
      obtain ⟨heq, hyL, hdist⟩ := hsamples n hx hy
      rw [heq]
      exact (hUC _ hyL _ (hKR hx) (hdist.trans_lt hn)).le)
    rw [dist_eq_norm] at hconv
    rw [dist_comm, dist_eq_norm]
    calc
      ‖a n • mollifyBall v n x - v x‖ =
          ‖a n • (mollifyBall v n x - v x) + (a n - 1) • v x‖ := by
        congr 1
        first | module
      _ ≤ a n * ‖mollifyBall v n x - v x‖ + ‖a n - 1‖ * ‖v x‖ := by
        apply (norm_add_le _ _).trans_eq
        rw [norm_smul_of_nonneg (haBounds n).1, norm_smul]
      _ ≤ ε / 2 + ‖a n - 1‖ * M := add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) (haBounds n).2).trans hconv)
        (mul_le_mul_of_nonneg_left (hnorm x (hKR hx)) (norm_nonneg _))
      _ < ε := by linarith
  · refine ⟨M, hM, fun n x hx => ⟨?_, hnorm x (hKR hx)⟩⟩
    have hbound := mollifyBall_dist_le v hv n x 0 hM (fun y hy => by
      obtain ⟨heq, hyL, _⟩ := hsamples n hx hy
      rw [heq, dist_zero_right]
      exact hnorm _ hyL)
    rw [dist_zero_right] at hbound
    rw [norm_smul_of_nonneg (haBounds n).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (haBounds n).2).trans hbound

theorem the_actual_weak_six_jet_has_its_one_smooth_interior_approximation :
    ExpectedActualWeakSixJetHasItsOneSmoothInteriorApproximation.{u} := by
  intro E _ _ _ f g h hf hg hh
  let F : ℕ → E4 → E := mollifyBall f
  have hw := fun n => mollifyBall_derivative f g hf hg n
  have hw₂ := fun i n => mollifyBall_derivative (g i) (fun j => h j i) (hg i).1 (fun j => hh j i) n
  have hD : ∀ n i x, x ∈ Ball → D (F n) i x = dilRadius n • mollifyBall (g i) n x :=
    fun n i x hx => (hw n).2.2 x hx i
  have hD₂ : ∀ n j i x, x ∈ Ball →
      D (D (F n) i) j x = dilRadius n ^ 2 • mollifyBall (h j i) n x := by
    intro n j i x hx
    have hloc : D (F n) i =ᶠ[𝓝 x] dilRadius n • mollifyBall (g i) n := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact hD n i y hy
    change fderiv ℝ (D (F n) i) x (S4StereographicMetric.basis j) = _
    rw [hloc.fderiv_eq, fderiv_const_smul_field]
    change dilRadius n • D (mollifyBall (g i) n) j x = _
    rw [(hw₂ i n).2.2 x hx j, smul_smul, pow_two]
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (F n) := (hw n).1
  have hSmooth₁ (n : ℕ) (i : Fin 4) : ContDiff ℝ ∞ (D (F n) i) :=
    directional_smooth (hSmooth n) i
  refine ⟨F, fun n => ⟨hSmooth n, (hw n).2.1⟩, ⟨fun n => ?_, hf, ?_⟩,
    fun i => ⟨fun n => ?_, (hg i).1, ?_⟩, fun j i => ⟨fun n => ?_, (hh j i).1, ?_⟩, ?_⟩
  · exact continuous_memLp_restrict _ (hSmooth n).continuous
  · simpa only [F, one_smul] using
      mollifyBall_scaled_tendsto f hf (fun _ => 1) tendsto_const_nhds
  · exact continuous_memLp_restrict _ (hSmooth₁ n i).continuous
  · refine (mollifyBall_scaled_tendsto (g i) (hg i).1 dilRadius tendsto_dilRadius).congr (fun n => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [hD n i x hx]
  · exact continuous_memLp_restrict _ (directional_smooth (hSmooth₁ n i) j).continuous
  · have ha : Tendsto (fun n => dilRadius n ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_dilRadius.pow 2
    refine (mollifyBall_scaled_tendsto (h j i) (hh j i).1 (fun n => dilRadius n ^ 2) ha).congr (fun n => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [hD₂ n j i x hx]
  · intro hfc hgc K hK hKB
    have huf : TendstoUniformlyOn F f atTop K := by
      simpa only [F, one_smul] using
        (mollifyBall_scaled_uniform f hf hfc (fun _ => 1) tendsto_const_nhds
          (fun _ => ⟨zero_le_one, le_rfl⟩) hK hKB).1
    have hRows (i : Fin 4) :=
      mollifyBall_scaled_uniform (g i) (hg i).1 (hgc i) dilRadius tendsto_dilRadius
        (fun n => ⟨(dilRadius_pos n).le, (dilRadius_bounds n).2.1.le⟩) hK hKB
    refine ⟨huf, fun i => ?_, ?_⟩
    · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hRows i).1 ε hε] with n hn x hx
      rw [hD n i x (hKB hx)]
      exact hn x hx
    · classical
      choose M hM hBound using fun i => (hRows i).2
      refine ⟨∑ i, M i, Finset.sum_nonneg (fun i _ => hM i), fun n x hx i => ?_⟩
      have hi : M i ≤ ∑ k, M k :=
        Finset.single_le_sum (fun k _ => hM k) (Finset.mem_univ i)
      rw [hD n i x (hKB hx)]
      exact ⟨((hBound i n x hx).1).trans hi, ((hBound i n x hx).2).trans hi⟩


end KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation

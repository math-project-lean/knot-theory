import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsHaveTheirActualInteriorDilations
import KnotHolonomy.ProofExecution20261113.OriginalBallLocalWeakJetsHaveExactSmoothConvolutionApproximants
import KnotHolonomy.ProofExecution20261113.OriginalClosedBallWeakJetLimitsHaveTheSameSmoothRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasItsCompatibleWordFamilyAndPoissonValues

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannSolutionIsSmoothOnItsActualClosedBall

#eval IO.eprintln "B1025:START:NOT_PASS"

private abbrev E := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev B : Set E := Metric.ball 0 1
private abbrev C : Set E := Metric.closedBall 0 1
private abbrev μ : Measure E := volume.restrict B
private abbrev L2 := Lp ℝ 2 μ
private abbrev T := PiLp 2 (fun _ : Fin 5 => L2)
private abbrev V (u : T) : E → ℝ := fun x => (u 0 : L2) x
private abbrev H (u : T) (i : Fin 4) : E → ℝ := fun x => (u i.succ : L2) x
private abbrev Word := List (Fin 4)
private abbrev d (g : E → ℝ) (i : Fin 4) (x : E) : ℝ := fderiv ℝ g x (b i)
private abbrev dc (g : E → ℝ) (i : Fin 4) (x : E) : ℝ := fderivWithin ℝ g C x (b i)
private abbrev word (g : E → ℝ) (w : Word) : E → ℝ := w.foldl d g
private abbrev wordC (g : E → ℝ) (w : Word) : E → ℝ := w.foldl dc g
private abbrev lap (g : E → ℝ) (x : E) : ℝ := ∑ i : Fin 4, d (d g i) i x
private abbrev lapC (g : E → ℝ) (x : E) : ℝ := ∑ i : Fin 4, dc (dc g i) i x

private abbrev Weak (O : Set E) (v : E → ℝ) (g : Fin 4 → E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∀ j : Fin 4, (∫ x, g j x * φ x ∂((volume : Measure E).restrict O)) =
      -(∫ x, v x * d φ j x ∂((volume : Measure E).restrict O))

private instance ballFinite : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private theorem d_smooth {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 4) :
    ContDiff ℝ ∞ (d g i) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

private theorem word_smooth (w : Word) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (word g w) := by
  induction w generalizing g with
  | nil => exact hg
  | cons i w ih => exact ih (d_smooth hg i)

private theorem word_memLp (w : Word) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    MemLp (word g w) 2 μ := by
  have hcont := (word_smooth w hg).continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable M
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx =>
      hM x (Metric.ball_subset_closedBall hx))

private def dilation (j : ℕ) : ℝ := ((j : ℝ) + 1) / ((j : ℝ) + 2)

private theorem dilation_radius (j : ℕ) : 1 < (dilation j)⁻¹ := by
  unfold dilation
  apply (one_lt_inv₀ (by positivity)).mpr
  apply (div_lt_one (by positivity)).mpr
  linarith

private theorem finite_words (N : ℕ) : {w : Word | w.length ≤ N}.Finite := by
  induction N with
  | zero =>
    apply (Set.finite_singleton ([] : Word)).subset
    intro w hw
    have hz : w.length = 0 := Nat.eq_zero_of_le_zero hw
    exact List.length_eq_zero_iff.mp hz
  | succ N ih =>
    let cons := fun p : Fin 4 × Word => p.1 :: p.2
    have hprod : ((univ : Set (Fin 4)) ×ˢ {w : Word | w.length ≤ N}).Finite :=
      Set.finite_univ.prod ih
    apply ((Set.finite_singleton ([] : Word)).union (hprod.image cons)).subset
    intro w hw
    cases w with
    | nil => exact Or.inl rfl
    | cons i w =>
      apply Or.inr
      have hw' : w.length ≤ N := Nat.le_of_succ_le_succ
        (show w.length.succ ≤ N.succ from hw)
      exact ⟨(i, w), ⟨mem_univ _, hw'⟩, rfl⟩

private theorem one_finite_approximation (Z : Word → L2)
    (hZ : ∀ w, Weak B (Z w) (fun i x => Z (w ++ [i]) x))
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ w : Word, w.length ≤ N + 1 → ∃ hw : MemLp (word g w) 2 μ,
        ‖hw.toLp (word g w) - Z w‖ < 2 * ε := by
  obtain ⟨A, R, _hA, hSame, hW, _hNorm, hReturn⟩ :=
    OriginalUnitBallWeakJetsHaveTheirActualInteriorDilations.original_weak_jet_words_scale_to_larger_balls_and_return_strongly
      N Z (fun w _ => hZ w)
  have hFinite : {w : Word | w.length ≤ N + 1}.Finite := finite_words (N + 1)
  have hCommon : ∀ᶠ j in atTop, ∀ w : Word, w.length ≤ N + 1 → ‖R j w - Z w‖ < ε := by
    apply hFinite.eventually_all.mpr
    intro w hw
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (hReturn w hw) ε hε)
  obtain ⟨j, hj⟩ := hCommon.exists
  obtain ⟨_bump, g, _hBump, hg, hSupp, hLocal⟩ :=
    OriginalBallLocalWeakJetsHaveExactSmoothConvolutionApproximants.same_local_weak_word_jets_are_simultaneously_approximated_by_one_smooth_function
      (dilation j)⁻¹ (dilation_radius j) N (A j) (R j) (hSame j) (hW j) ε hε
  refine ⟨g, hg, hSupp, fun w hw => ?_⟩
  obtain ⟨_hConvolution, hm, hConv⟩ := hLocal w hw
  refine ⟨hm, ?_⟩
  calc
    ‖hm.toLp (word g w) - Z w‖ =
        ‖(hm.toLp (word g w) - R j w) + (R j w - Z w)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖hm.toLp (word g w) - R j w‖ + ‖R j w - Z w‖ := norm_add_le _ _
    _ < 2 * ε := by linarith [hj w hw]

#eval IO.eprintln "B1025:SAME_DILATION_AND_CONVOLUTION_PER_INDEX:NOT_PASS"

private def err (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem err_pos (n : ℕ) : 0 < err n := by unfold err; positivity

private theorem err_limit : Tendsto err atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

private theorem simultaneous_smooth_approximation (Z : Word → L2)
    (hZ : ∀ w, Weak B (Z w) (fun i x => Z (w ++ [i]) x)) :
    ∃ (g : ℕ → E → ℝ) (A : ℕ → Word → L2),
      (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n w, (fun x => A n w x) =ᵐ[μ] word (g n) w) ∧
      ∀ w, Tendsto (fun n => A n w) atTop (𝓝 (Z w)) := by
  classical
  choose g hg hSupp hError using fun n : ℕ => one_finite_approximation Z hZ n (err n) (err_pos n)
  let hm (n : ℕ) (w : Word) := word_memLp w (hg n)
  let A (n : ℕ) (w : Word) := (hm n w).toLp (word (g n) w)
  have hA (n : ℕ) (w : Word) : (fun x => A n w x) =ᵐ[μ] word (g n) w :=
    (hm n w).coeFn_toLp
  refine ⟨g, A, fun n => ⟨hg n, hSupp n⟩, hA, fun w => ?_⟩
  have hBound (n : ℕ) (hw : w.length ≤ n + 1) : ‖A n w - Z w‖ < 2 * err n := by
    obtain ⟨h, hh⟩ := hError n w hw
    have he : A n w = h.toLp (word (g n) w) :=
      Lp.ext ((hA n w).trans h.coeFn_toLp.symm)
    rw [he]
    exact hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hTwo : Tendsto (fun n => 2 * err n) atTop (𝓝 0) := by
    simpa only [mul_zero] using err_limit.const_mul 2
  filter_upwards [Metric.tendsto_nhds.mp hTwo ε hε, eventually_ge_atTop w.length] with n hn hw
  rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (err_pos n).le)] at hn
  rw [dist_eq_norm]
  exact (hBound n (hw.trans (Nat.le_succ n))).trans hn

#eval IO.eprintln "B1025:ONE_SEQUENCE_ALL_WORDS:NOT_PASS"

private theorem uniform_sum_four {F : Fin 4 → ℕ → E → ℝ} {G : Fin 4 → E → ℝ}
    (h : ∀ i, TendstoUniformlyOn (F i) (G i) atTop C) :
    TendstoUniformlyOn (fun n x => ∑ i : Fin 4, F i n x)
      (fun x => ∑ i : Fin 4, G i x) atTop C := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hAll : ∀ᶠ n in atTop, ∀ (i : Fin 4) (x : E), x ∈ C →
      dist (G i x) (F i n x) < ε / 8 :=
    eventually_all.mpr fun i => Metric.tendstoUniformlyOn_iff.mp (h i) (ε / 8) (by positivity)
  filter_upwards [hAll] with n hn x hx
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc
    ‖∑ i : Fin 4, (G i x - F i n x)‖ ≤ ∑ i : Fin 4, ‖G i x - F i n x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ε / 8 := Finset.sum_le_sum fun i _ => by
      simpa only [dist_eq_norm] using (hn i x hx).le
    _ < ε := by simp; linarith

private theorem pointwise_of_original_ae {g h : E → ℝ} (hg : ContinuousOn g C)
    (hh : ContinuousOn h C) (ha : g =ᵐ[μ] h) : EqOn g h C := by
  have hsub : B ⊆ C := Metric.ball_subset_closedBall
  have hOn : EqOn g h B :=
    Measure.eqOn_open_of_ae_eq ha Metric.isOpen_ball (hg.mono hsub) (hh.mono hsub)
  have hCl : closure B = C := closure_ball (0 : E) (by norm_num)
  exact hOn.of_subset_closure hg hh hsub hCl.symm.subset

private theorem same_laplace_limit {g : E → ℝ} {F : ℕ → E → ℝ}
    (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hRep : ∀ w, TendstoUniformlyOn (fun n => word (F n) w) (wordC g w) atTop C)
    {f : E → ℝ} (hf : ContinuousOn f C) (hAE : lapC g =ᵐ[μ] f) :
    EqOn (lapC g) f C ∧ TendstoUniformlyOn (fun n => lap (F n)) (lapC g) atTop C := by
  have hLap : TendstoUniformlyOn (fun n => lap (F n)) (lapC g) atTop C :=
    uniform_sum_four (F := fun i n => d (d (F n) i) i) (G := fun i => dc (dc g i) i)
      (fun i => hRep [i, i])
  have hl (n : ℕ) : Continuous (lap (F n)) := by
    apply continuous_finsetSum
    intro i _
    exact (word_smooth [i, i] (hF n)).continuous
  have hCont := hLap.continuousOn (Eventually.of_forall fun n => (hl n).continuousOn).frequently
  exact ⟨pointwise_of_original_ae hCont hf hAE, hLap⟩

#eval IO.eprintln "B1025:CLOSED_BALL_POISSON_READOUT:NOT_PASS"


theorem same_original_homogeneous_neumann_inverse_has_actual_smooth_value_and_poisson :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let m : Measure E4 := volume;
  let B := Metric.ball (0 : E4) 1;
  let μ := m.restrict B;
  let LpB := Lp ℝ 2 μ;
  let T := PiLp 2 (fun _ : Fin 5 => LpB);
  let V := fun (a : T) => ((a 0 : LpB) : E4 → ℝ);
  let H := fun (a : T) (j : Fin 4) => ((a j.succ : LpB) : E4 → ℝ);
  let W := fun (Ω : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict Ω)) =
        -(∫ x : E4, v x * d φ j x ∂(m.restrict Ω));
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ f C x (b i);
  let lap := fun f x => ∑ i : Fin 4, d (d f i) i x;
  let lapc := fun f x => ∑ i : Fin 4, dc (dc f i) i x;
  ∀ (u : T) (f : LpB) (fSmooth : E4 → ℝ),
      ContDiff ℝ ∞ fSmooth → (fun x => f x) =ᵐ[μ] fSmooth →
      W B (V u) (H u) →
      (∀ v : T, W B (V v) (H v) →
        (∑ i : Fin 4, ∫ x : E4, H u i x * H v i x ∂μ) =
          -(∫ x : E4, f x * V v x ∂μ)) →
      ∃ (g : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
        ContDiffOn ℝ ∞ g C ∧
        g =ᵐ[μ] V u ∧ (∀ i : Fin 4, dc g i =ᵐ[μ] H u i) ∧ EqOn (lapc g) fSmooth C ∧
        (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
        TendstoUniformlyOn approximants g atTop C ∧
        (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc g i) atTop C) ∧
        TendstoUniformlyOn (fun n => lap (approximants n)) (lapc g) atTop C
:= by
  dsimp only
  intro u f fSmooth hf hF hW hEquation
  obtain ⟨Z, h0, h1, hWords, _hMixed, hForcing⟩ :=
    OriginalNeumannSolutionHasItsCompatibleWordFamilyAndPoissonValues.same_original_neumann_solution_has_compatible_all_order_words_with_literal_body_forcing
      u f fSmooth hf hF hW hEquation
  obtain ⟨F, A, hFreg, hA, hConv⟩ := simultaneous_smooth_approximation Z hWords
  obtain ⟨g, hg, hRep, hLim, _hUnique⟩ :=
    OriginalClosedBallWeakJetLimitsHaveTheSameSmoothRepresentative.same_original_all_order_l2_jet_limits_have_their_unique_smooth_closed_ball_values
      Z F A (fun n => (hFreg n).1) hA hConv
  have hg0 : g =ᵐ[μ] V u := by
    have h : g =ᵐ[μ] fun x => Z [] x := hRep []
    rw [h0] at h
    exact h
  have hg1 (i : Fin 4) : dc g i =ᵐ[μ] H u i := by
    have h : dc g i =ᵐ[μ] fun x => Z [i] x := hRep [i]
    rw [h1 i] at h
    exact h
  have hDiagonal (i : Fin 4) : dc (dc g i) i =ᵐ[μ] fun x => Z [i, i] x :=
    hRep [i, i]
  have hPoisson : lapC g =ᵐ[μ] fSmooth := by
    have hSum : (fun x => ∑ i : Fin 4, Z [i, i] x) =ᵐ[μ] fSmooth := hForcing []
    filter_upwards [eventually_all.mpr hDiagonal, hSum] with x hDx hFx
    exact (Finset.sum_congr rfl fun i _ => hDx i).trans hFx
  have hLimitWords (w : Word) : TendstoUniformlyOn (fun n => word (F n) w) (wordC g w) atTop C :=
    hLim w
  have hLap := same_laplace_limit (fun n => (hFreg n).1) hLimitWords hf.continuous.continuousOn hPoisson
  exact ⟨g, F, hg, hg0, hg1, hLap.1, hFreg, hLimitWords [], fun i => hLimitWords [i], hLap.2⟩

#eval IO.eprintln "B1025:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalHomogeneousNeumannSolutionIsSmoothOnItsActualClosedBall

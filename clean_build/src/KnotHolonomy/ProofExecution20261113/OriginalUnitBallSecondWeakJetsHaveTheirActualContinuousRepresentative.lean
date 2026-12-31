import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal _root_.Topology ContDiff BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative

universe u

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 Ball μ Jet weakJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl (ClosedBall)

abbrev Closed := ↥ClosedBall

def readClosed {W : Type u} [TopologicalSpace W] [Zero W] (F : C(Closed, W)) (x : E4) : W := by
  classical
  exact if hx : x ∈ ClosedBall then F ⟨x, hx⟩ else 0

def ExpectedActualCoordinateDifferentialBound : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] (A : E4 →L[ℝ] W),
    ‖A‖ ≤ ∑ i : Fin 4, ‖A (S4StereographicMetric.basis i)‖

def ExpectedActualClosedRepresentativeUnique : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] (F G : C(Closed, W)),
    readClosed F =ᵐ[μ] readClosed G → F = G

def ExpectedActualSecondWeakContinuousRepresentative : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W],
    ∃ C : ℝ, 0 < C ∧
    ∀ a : Jet W, weakJet a →
      ∃ (f : C(Closed, W)) (F : ℕ → E4 → W),
        (readClosed f =ᵐ[μ] fun x => a.1 x) ∧
        ‖f‖ ≤ C * ‖a‖ ∧
        (∀ x y : Closed, ‖f x - f y‖ ≤ C * ‖a‖ * ‖(x : E4) - (y : E4)‖ ^ (2 / 3 : ℝ)) ∧
        (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Closed, ‖F n x - f x‖ < ε) ∧
        Tendsto (fun n => eLpNorm (fun x => F n x - a.1 x) 3 μ) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => F n x - a.1 x) 12 μ) atTop (𝓝 0) ∧
        (∀ i, Tendsto (fun n => eLpNorm (fun x => D (F n) i x - a.2.1 i x) 3 μ) atTop (𝓝 0) ∧
          Tendsto (fun n => eLpNorm (fun x => D (F n) i x - a.2.1 i x) 12 μ) atTop (𝓝 0)) ∧
        ∀ i j, Tendsto (fun n => eLpNorm (fun x => D (D (F n) i) j x - a.2.2 i j x) 3 μ)
          atTop (𝓝 0)

def ExpectedActualSecondWeakContinuousReadMap : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (X : Submodule ℝ (Jet W)), (X : Set (Jet W)) = {a | weakJet a} →
    ∃ (T : X →L[ℝ] C(Closed, W)) (C : ℝ), 0 < C ∧ ‖T‖ ≤ C ∧
      (∀ a : X, readClosed (T a) =ᵐ[μ] fun x => a.val.1 x) ∧
      (∀ a : X, ∀ x y : Closed,
        ‖T a x - T a y‖ ≤ C * ‖a‖ * ‖(x : E4) - (y : E4)‖ ^ (2 / 3 : ℝ)) ∧
      Function.Injective T

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private instance : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_lt_top

private theorem readClosed_apply {W : Type u} [TopologicalSpace W] [Zero W]
    (f : C(Closed, W)) (x : Closed) : readClosed f x = f x := by
  simp only [readClosed, dite_eq_left x.property]

private theorem readClosed_continuousOn {W : Type u} [TopologicalSpace W] [Zero W]
    (f : C(Closed, W)) : ContinuousOn (readClosed f) ClosedBall := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (fun x : Closed => readClosed f x) = f := funext (readClosed_apply f)
  change Continuous (fun x : Closed => readClosed f x)
  rw [h]
  exact f.continuous

theorem the_actual_coordinate_differential_has_its_basis_norm_bound :
    ExpectedActualCoordinateDifferentialBound.{u} := by
  intro W _ _ A
  apply A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  have hExpand : ∑ i : Fin 4, x i • S4StereographicMetric.basis i = x := by
    simpa only [S4StereographicMetric.basis, ← EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  calc
    ‖A x‖ = ‖∑ i : Fin 4, x i • A (S4StereographicMetric.basis i)‖ := by
      have h := congrArg A hExpand
      simp only [map_sum, map_smul] at h
      rw [h]
    _ ≤ ∑ i : Fin 4, ‖x i • A (S4StereographicMetric.basis i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ‖A (S4StereographicMetric.basis i)‖ * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)
    _ = _ := Finset.sum_mul _ _ _ |>.symm

theorem the_same_continuous_closed_representative_is_unique :
    ExpectedActualClosedRepresentativeUnique.{u} := by
  intro W _ F G h
  have hF := readClosed_continuousOn F
  have hG := readClosed_continuousOn G
  have hBall : Ball ⊆ ClosedBall := Metric.ball_subset_closedBall
  have hOpen : EqOn (readClosed F) (readClosed G) Ball :=
    Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) h Metric.isOpen_ball (hF.mono hBall) (hG.mono hBall)
  have hClosed : EqOn (readClosed F) (readClosed G) ClosedBall :=
    hOpen.of_subset_closure hF hG hBall (by
      rw [show closure Ball = ClosedBall from closure_ball (0 : E4) (by norm_num)])
  ext x
  simpa only [readClosed_apply] using hClosed x.property

private abbrev l12 {W : Type u} [NormedAddCommGroup W] (f : E4 → W) : ℝ :=
  (eLpNorm f 12 μ).toReal

private theorem l12_sub_le {W : Type u} [NormedAddCommGroup W] {f g : E4 → W}
    (hf : MemLp f 12 μ) (hg : MemLp g 12 μ) :
    l12 (f - g) ≤ l12 f + l12 g := by
  have htop := ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩
  change (eLpNorm (f - g) 12 μ).toReal ≤ (eLpNorm f 12 μ).toReal + (eLpNorm g 12 μ).toReal
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono htop (eLpNorm_sub_le (by norm_num))

private theorem l12_le_add_error {W : Type u} [NormedAddCommGroup W] {f g : E4 → W}
    (hf : MemLp f 12 μ) (hg : MemLp g 12 μ) :
    l12 f ≤ l12 g + l12 (f - g) := by
  have he := hf.sub hg
  calc
    l12 f = l12 (g + (f - g)) := by rw [add_sub_cancel]
    _ ≤ l12 g + l12 (f - g) := by
      change (eLpNorm (g + (f - g)) 12 μ).toReal ≤
        (eLpNorm g 12 μ).toReal + (eLpNorm (f - g) 12 μ).toReal
      rw [← ENNReal.toReal_add hg.eLpNorm_ne_top he.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg.eLpNorm_ne_top, he.eLpNorm_ne_top⟩)
        (eLpNorm_add_le (by norm_num))

private theorem l12_sub_le_errors {W : Type u} [NormedAddCommGroup W] {f g h : E4 → W}
    (hf : MemLp f 12 μ) (hg : MemLp g 12 μ) (hh : MemLp h 12 μ) :
    l12 (f - g) ≤ l12 (f - h) + l12 (g - h) := by
  simpa only [sub_sub_sub_cancel_right] using l12_sub_le (hf.sub hh) (hg.sub hh)

private theorem smooth_direction_memLp {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E4 → W} (hF : ContDiff ℝ ∞ F) (hK : HasCompactSupport F) (i : Fin 4) :
    MemLp (D F i) 12 μ := by
  exact ((hF.continuous_fderiv_apply (by simp)).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : E4 => S4StereographicMetric.basis i))).memLp_of_hasCompactSupport
      (HasCompactSupport.fderiv_apply ℝ hK (S4StereographicMetric.basis i))

private theorem smooth_differential_l12_le {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E4 → W} (hF : ContDiff ℝ ∞ F) (hK : HasCompactSupport F) :
    l12 (fderiv ℝ F) ≤ ∑ i : Fin 4, l12 (D F i) := by
  have hRows (i : Fin 4) := smooth_direction_memLp hF hK i
  have hLe : eLpNorm (fderiv ℝ F) 12 μ ≤ ∑ i : Fin 4, eLpNorm (D F i) 12 μ := by
    calc
      _ ≤ eLpNorm (fun x => ∑ i : Fin 4, ‖D F i x‖) 12 μ :=
        eLpNorm_mono_ae_real (hF.continuous_fderiv (by simp)).aestronglyMeasurable
          (Eventually.of_forall fun x =>
            the_actual_coordinate_differential_has_its_basis_norm_bound W (fderiv ℝ F x))
      _ ≤ _ := by
        have hSum := eLpNorm_sum_le (μ := μ) (p := 12) (s := (Finset.univ : Finset (Fin 4)))
          (f := fun i x => ‖D F i x‖) (by norm_num)
        have hFunction : (∑ i : Fin 4, fun x => ‖D F i x‖) =
            (fun x => ∑ i : Fin 4, ‖D F i x‖) := by
          ext x
          exact Finset.sum_apply x _ _
        simpa only [hFunction, eLpNorm_norm _ (hRows _).aestronglyMeasurable] using hSum
  change (eLpNorm (fderiv ℝ F) 12 μ).toReal ≤ ∑ i : Fin 4, (eLpNorm (D F i) 12 μ).toReal
  rw [← ENNReal.toReal_sum (fun i _ => (hRows i).eLpNorm_ne_top)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => (hRows i).eLpNorm_ne_top) hLe

private theorem smooth_direction_sub {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F G : E4 → W} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (i : Fin 4) :
    D (F - G) i = D F i - D G i := by
  funext x
  simp only [D, fderiv_sub (hF.differentiable (by simp) x) (hG.differentiable (by simp) x),
    sub_apply, Pi.sub_apply]

private theorem uniform_closed_limit_l3 {W : Type u} [NormedAddCommGroup W] [CompactSpace Closed]
    (F : ℕ → E4 → W) (Fclosed : ℕ → C(Closed, W)) (f : C(Closed, W))
    (hF : ∀ n, Continuous (F n)) (hClosed : ∀ n (x : Closed), Fclosed n x = F n x)
    (hLim : Tendsto (fun n => ‖Fclosed n - f‖) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => F n x - readClosed f x) 3 μ) atTop (𝓝 0) := by
  let volPower := μ univ ^ ((3 : ℝ≥0∞).toReal)⁻¹
  have hFinite : volPower ≠ (∞ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top _ _)
  have hSmall : Tendsto (fun n => volPower * ENNReal.ofReal ‖Fclosed n - f‖) atTop (𝓝 0) := by
    have hReal : Tendsto (fun n => ENNReal.ofReal ‖Fclosed n - f‖) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hLim
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := volPower) hReal (Or.inr hFinite)
  have hReadMeas : AEStronglyMeasurable (readClosed f) μ :=
    ((readClosed_continuousOn f).mono Metric.ball_subset_closedBall).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSmall
    (fun _ => zero_le) ?_
  intro n
  apply eLpNorm_le_of_ae_bound ((hF n).aestronglyMeasurable.sub hReadMeas)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) Metric.isOpen_ball.measurableSet] with x hx
  let y : Closed := ⟨x, Metric.ball_subset_closedBall hx⟩
  have h := (Fclosed n - f).norm_coe_le_norm y
  change ‖Fclosed n y - f y‖ ≤ _ at h
  rw [hClosed n y, ← readClosed_apply f y] at h
  exact h


private theorem representative_using_parents
    (critical : OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore.ExpectedActualSecondWeakCriticalCore.{u})
    (morrey : OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl.ExpectedActualSmoothUnitBallMorrey.{u}) :
    ExpectedActualSecondWeakContinuousRepresentative.{u} := by
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  intro W _ _ _
  obtain ⟨C, hC, hCore⟩ := critical W
  obtain ⟨M, hM, hMorrey⟩ := morrey W
  refine ⟨M * (25 * C), by positivity, ?_⟩
  intro a ha
  obtain ⟨hValueMem, hValueBound, hFirstBound, F, hF, hF₃, hF₁₂, hFirst, hSecond⟩ :=
    hCore a.1 a.2.1 a.2.2 ha.1 ha.2
  let Fc (n : ℕ) : C(Closed, W) :=
    ⟨fun x => F n x, (hF n).1.continuous.comp continuous_subtype_val⟩
  have hMem (n : ℕ) : MemLp (F n) 12 μ :=
    (hF n).1.continuous.memLp_of_hasCompactSupport (hF n).2
  have hDMem (n : ℕ) (i : Fin 4) : MemLp (D (F n) i) 12 μ :=
    smooth_direction_memLp (hF n).1 (hF n).2 i
  let error (n : ℕ) : ℝ :=
    l12 (F n - fun x => a.1 x) + ∑ i : Fin 4, l12 (D (F n) i - fun x => a.2.1 i x)
  have hErrorNonneg (n : ℕ) : 0 ≤ error n :=
    add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hError : Tendsto error atTop (𝓝 0) := by
    have hValueErr : Tendsto (fun n => l12 (F n - fun x => a.1 x)) atTop (𝓝 0) := by
      exact (ENNReal.tendsto_toReal_zero_iff (fun n => ((hMem n).sub hValueMem).eLpNorm_ne_top)).2 hF₁₂
    have hFirstErr (i : Fin 4) :
        Tendsto (fun n => l12 (D (F n) i - fun x => a.2.1 i x)) atTop (𝓝 0) := by
      exact (ENNReal.tendsto_toReal_zero_iff (fun n =>
        ((hDMem n i).sub (hFirstBound i).1).eLpNorm_ne_top)).2 (hFirst i).2
    have hSumErr : Tendsto (fun n => ∑ i : Fin 4, l12 (D (F n) i - fun x => a.2.1 i x))
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finsetSum Finset.univ (fun i _ => hFirstErr i))
    simpa only [error, add_zero] using hValueErr.add hSumErr
  have hPair (n m : ℕ) : ‖Fc n - Fc m‖ ≤ M * (error n + error m) := by
    have hs : ContDiff ℝ ∞ (F n - F m) := (hF n).1.sub (hF m).1
    have hk : HasCompactSupport (F n - F m) := (hF n).2.sub (hF m).2
    have hValue := l12_sub_le_errors (hMem n) (hMem m) hValueMem
    have hGrad := smooth_differential_l12_le hs hk
    have hRows :
        (∑ i : Fin 4, l12 (D (F n - F m) i)) ≤
          (∑ i : Fin 4, l12 (D (F n) i - fun x => a.2.1 i x)) +
          (∑ i : Fin 4, l12 (D (F m) i - fun x => a.2.1 i x)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by
        rw [smooth_direction_sub (hF n).1 (hF m).1 i]
        exact l12_sub_le_errors (hDMem n i) (hDMem m i) (hFirstBound i).1
    have hSize : l12 (F n - F m) + l12 (fderiv ℝ (F n - F m)) ≤ error n + error m := by
      dsimp only [error]
      linarith only [hValue, hGrad, hRows]
    refine (ContinuousMap.norm_le _ (mul_nonneg hM.le (add_nonneg (hErrorNonneg n) (hErrorNonneg m)))).2 ?_
    intro x
    change ‖(F n - F m) x‖ ≤ _
    exact ((hMorrey (F n - F m) hs).1 x x.property).trans (mul_le_mul_of_nonneg_left hSize hM.le)
  have hcauchy : CauchySeq Fc := by
    refine Metric.cauchySeq_iff.2 ?_
    intro ε hε
    have hScaled : Tendsto (fun n => M * error n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hError.const_mul M
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hScaled.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    exact (hPair n m).trans_lt (by rw [mul_add]; linarith only [hN n hn, hN m hm])
  obtain ⟨f, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlimNorm : Tendsto (fun n => ‖Fc n - f‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hlim
  have hUniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x : Closed, ‖F n x - f x‖ < ε := by
    filter_upwards [hlimNorm.eventually (gt_mem_nhds hε)] with n hn x
    exact ((Fc n - f).norm_coe_le_norm x).trans_lt hn
  have hRead : readClosed f =ᵐ[μ] fun x => a.1 x := by
    have hLimL3 := uniform_closed_limit_l3 F Fc f (fun n => (hF n).1.continuous) (fun _ _ => rfl) hlimNorm
    have hMeasureF : TendstoInMeasure μ F atTop (readClosed f) :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 3) (by norm_num) hLimL3
    have hMeasureA : TendstoInMeasure μ F atTop (fun x => a.1 x) :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 3) (by norm_num) hF₃
    exact tendstoInMeasure_ae_unique hMeasureF hMeasureA
  have hValueRow : ‖a.1‖ ≤ ‖a‖ := norm_fst_le a
  have hFirstRow (i : Fin 4) : ‖a.2.1 i‖ ≤ ‖a‖ :=
    (norm_le_pi_norm a.2.1 i).trans ((norm_fst_le a.2).trans (norm_snd_le a))
  have hSecondRow (i j : Fin 4) : ‖a.2.2 i j‖ ≤ ‖a‖ :=
    (norm_le_pi_norm (a.2.2 i) j).trans ((norm_le_pi_norm a.2.2 i).trans
      ((norm_snd_le a.2).trans (norm_snd_le a)))
  have hOriginal :
      l12 (fun x => a.1 x) + ∑ i : Fin 4, l12 (fun x => a.2.1 i x) ≤ 25 * C * ‖a‖ := by
    have hBlock (b : ℝ) (hb : b ≤ ‖a‖) (row : Fin 4 → ℝ) (hr : ∀ i, row i ≤ ‖a‖) :
        b + ∑ i, row i ≤ 5 * ‖a‖ := by
      calc
        _ ≤ ‖a‖ + ∑ _ : Fin 4, ‖a‖ := add_le_add hb (Finset.sum_le_sum fun i _ => hr i)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
    have hV : l12 (fun x => a.1 x) ≤ C * (5 * ‖a‖) :=
      hValueBound.trans (mul_le_mul_of_nonneg_left (hBlock _ hValueRow _ hFirstRow) hC.le)
    have hD (i : Fin 4) : l12 (fun x => a.2.1 i x) ≤ C * (5 * ‖a‖) :=
      (hFirstBound i).2.trans (mul_le_mul_of_nonneg_left (hBlock _ (hFirstRow i) _ (hSecondRow i)) hC.le)
    calc
      _ ≤ C * (5 * ‖a‖) + ∑ _ : Fin 4, C * (5 * ‖a‖) :=
        add_le_add hV (Finset.sum_le_sum fun i _ => hD i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hSize (n : ℕ) : l12 (F n) + l12 (fderiv ℝ (F n)) ≤ 25 * C * ‖a‖ + error n := by
    have hValue := l12_le_add_error (hMem n) hValueMem
    have hGrad := smooth_differential_l12_le (hF n).1 (hF n).2
    have hRows :
        (∑ i : Fin 4, l12 (D (F n) i)) ≤
          (∑ i : Fin 4, l12 (fun x => a.2.1 i x)) +
          (∑ i : Fin 4, l12 (D (F n) i - fun x => a.2.1 i x)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => l12_le_add_error (hDMem n i) (hFirstBound i).1
    dsimp only [error]
    linarith only [hValue, hGrad, hRows, hOriginal]
  have hRhs : Tendsto (fun n => M * (25 * C * ‖a‖ + error n))
      atTop (𝓝 (M * (25 * C * ‖a‖))) := by
    simpa only [add_zero] using (hError.const_add (25 * C * ‖a‖)).const_mul M
  have hNorm : ‖f‖ ≤ M * (25 * C) * ‖a‖ := by
    have hBound (n : ℕ) : ‖Fc n‖ ≤ M * (25 * C * ‖a‖ + error n) := by
      refine (ContinuousMap.norm_le _ (by positivity)).2 ?_
      intro x
      exact ((hMorrey (F n) (hF n).1).1 x x.property).trans (mul_le_mul_of_nonneg_left (hSize n) hM.le)
    simpa only [mul_assoc] using le_of_tendsto_of_tendsto' hlim.norm hRhs hBound
  have hHolder (x y : Closed) : ‖f x - f y‖ ≤
      M * (25 * C) * ‖a‖ * ‖(x : E4) - (y : E4)‖ ^ (2 / 3 : ℝ) := by
    let δ := ‖(x : E4) - (y : E4)‖ ^ (2 / 3 : ℝ)
    have hδ : 0 ≤ δ := Real.rpow_nonneg (norm_nonneg _) _
    have hx : Tendsto (fun n => Fc n x) atTop (𝓝 (f x)) :=
      (continuous_eval_const x).continuousAt.tendsto.comp hlim
    have hy : Tendsto (fun n => Fc n y) atTop (𝓝 (f y)) :=
      (continuous_eval_const y).continuousAt.tendsto.comp hlim
    have hBound (n : ℕ) : ‖Fc n x - Fc n y‖ ≤ M * (25 * C * ‖a‖ + error n) * δ := by
      have hGrad : l12 (fderiv ℝ (F n)) ≤ 25 * C * ‖a‖ + error n :=
        (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (hSize n)
      exact ((hMorrey (F n) (hF n).1).2 x x.property y y.property).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGrad hM.le) hδ)
    have hBoundLimit := le_of_tendsto_of_tendsto' (hx.sub hy).norm (hRhs.mul_const δ) hBound
    simpa only [δ, mul_assoc] using hBoundLimit
  exact ⟨f, F, hRead, hNorm, hHolder, hF, hUniform, hF₃, hF₁₂, hFirst, hSecond⟩

private theorem readClosed_add {W : Type u} [NormedAddCommGroup W] (f g : C(Closed, W)) (x : E4) :
    readClosed (f + g) x = readClosed f x + readClosed g x := by
  by_cases hx : x ∈ ClosedBall <;> simp [readClosed, hx]

private theorem readClosed_smul {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (r : ℝ) (f : C(Closed, W)) (x : E4) :
    readClosed (r • f) x = r • readClosed f x := by
  by_cases hx : x ∈ ClosedBall <;> simp [readClosed, hx]

private theorem continuous_read_map_using_representative
    (representative : ExpectedActualSecondWeakContinuousRepresentative.{u}) :
    ExpectedActualSecondWeakContinuousReadMap.{u} := by
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  intro W _ _ _ X hX
  obtain ⟨Y, hY, _, _, hUnique, _, _⟩ :=
    OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.the_same_actual_second_weak_graph_is_closed_and_complete W
  have hXY : Y = X := SetLike.coe_injective (hY.trans hX.symm)
  subst Y
  obtain ⟨C, hC, hRep⟩ := representative W
  have hExists (a : X) : ∃ f : C(Closed, W),
      (readClosed f =ᵐ[μ] fun x => a.val.1 x) ∧ ‖f‖ ≤ C * ‖a‖ ∧
      ∀ x y : Closed, ‖f x - f y‖ ≤ C * ‖a‖ * ‖(x : E4) - (y : E4)‖ ^ (2 / 3 : ℝ) := by
    have ha : weakJet a.val := by
      have hmem : a.val ∈ (X : Set (Jet W)) := a.property
      rw [hX] at hmem
      exact hmem
    obtain ⟨f, _, hRead, hNorm, hHolder, _⟩ := hRep a.val ha
    exact ⟨f, hRead, hNorm, hHolder⟩
  choose f hf hNorm hHolder using hExists
  let T₀ : X →ₗ[ℝ] C(Closed, W) :=
    { toFun := f
      map_add' := by
        intro a b
        apply the_same_continuous_closed_representative_is_unique W
        refine (hf (a + b)).trans ?_
        have hSlot : (fun x : E4 => (a + b).val.1 x) =ᵐ[μ]
            fun x => a.val.1 x + b.val.1 x := Lp.coeFn_add a.val.1 b.val.1
        filter_upwards [hSlot, hf a, hf b] with x h₀ h₁ h₂
        exact h₀.trans (by rw [readClosed_add, h₁, h₂])
      map_smul' := by
        intro r a
        apply the_same_continuous_closed_representative_is_unique W
        refine (hf (r • a)).trans ?_
        have hSlot : (fun x : E4 => (r • a).val.1 x) =ᵐ[μ]
            fun x => r • a.val.1 x := Lp.coeFn_smul r a.val.1
        filter_upwards [hSlot, hf a] with x h₀ h₁
        exact h₀.trans (by simp only [readClosed_smul, h₁, RingHom.id_apply]) }
  let T := T₀.mkContinuous C hNorm
  refine ⟨T, C, hC, LinearMap.mkContinuous_norm_le T₀ hC.le hNorm, hf, hHolder, ?_⟩
  intro a b heq
  apply hUnique a b
  apply Lp.ext
  change f a = f b at heq
  exact (hf a).symm.trans (heq ▸ hf b)


theorem the_same_second_weak_jet_has_its_actual_continuous_representative :
    ExpectedActualSecondWeakContinuousRepresentative.{u} :=
  representative_using_parents
    OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore.the_same_unit_ball_second_weak_jets_have_their_actual_critical_core
    OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl.the_same_unit_ball_smooth_fields_have_their_actual_morrey_control

theorem the_same_second_weak_graph_has_its_actual_continuous_read_map :
    ExpectedActualSecondWeakContinuousReadMap.{u} :=
  continuous_read_map_using_representative
    the_same_second_weak_jet_has_its_actual_continuous_representative

#print axioms the_actual_coordinate_differential_has_its_basis_norm_bound
#print axioms the_same_continuous_closed_representative_is_unique
#print axioms the_same_second_weak_jet_has_its_actual_continuous_representative
#print axioms the_same_second_weak_graph_has_its_actual_continuous_read_map


end KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative

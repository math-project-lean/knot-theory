import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualMollifierLimit

def ExpectedWholeB2409 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  ∀ (O : Set E), IsOpen O → IsCompact (closure O) →
    let ν := μ.restrict O
    ∀ (u : Lp ℝ 2 ν) (r : ℕ → ℝ) (κ : ℕ → E → ℝ),
      (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
      (∀ n, ContDiff ℝ ∞ (κ n)) →
      (∀ n y, 0 ≤ κ n y) →
      (∀ n, tsupport (κ n) ⊆ Metric.closedBall (0 : E) (r n)) →
      (∀ n, (∫ y, κ n y ∂μ) = 1) →
      ∃ (z : Lp ℝ 2 μ) (s : ℕ → Lp ℝ 2 μ),
        (⇑z =ᵐ[μ] O.indicator (fun y => u y)) ∧
        ‖z‖ = ‖u‖ ∧
        (∀ n,
          (fun x => s n x) =ᵐ[μ] fun x => ∫ y, u y * κ n (x - y) ∂ν) ∧
        (∀ n, ‖s n‖ ≤ ‖z‖) ∧
        (∀ n,
          ‖s n - z‖ ≤ ∫ y, κ n y *
            ‖Lp.compMeasurePreserving (fun x : E => x + -y)
                (measurePreserving_add_right μ (-y)) z - z‖ ∂μ) ∧
        Tendsto s atTop (𝓝 z)

open scoped Convolution

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev Y := Lp ℝ 2 (volume : Measure E)
private abbrev scalarAction : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ

private abbrev vol : Measure E := volume

private def translation (y : E) : C(E, E) :=
  ⟨fun x => x + -y, continuous_id.add continuous_const⟩

private theorem translation_preserving (y : E) : MeasurePreserving (translation y) vol vol :=
  measurePreserving_add_right vol (-y)

private def translate (y : E) (z : Y) : Y :=
  Lp.compMeasurePreserving (translation y) (translation_preserving y) z

private theorem translate_continuous (z : Y) : Continuous (fun y : E => translate y z) := by
  have ht : Continuous translation := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add continuous_fst.neg
  exact continuous_const.compMeasurePreservingLp ht translation_preserving (by norm_num)

private theorem translate_zero (z : Y) : translate 0 z = z := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving z (translation_preserving (0 : E))).trans
    (Eventually.of_forall fun x => by simp [translation])

private theorem translate_norm (y : E) (z : Y) : ‖translate y z‖ = ‖z‖ :=
  Lp.norm_compMeasurePreserving z (translation_preserving y)

private theorem translate_readback {g : E → ℝ} (hg : MemLp g 2 vol) (y : E) :
    (fun x : E => translate y (hg.toLp g) x) =ᵐ[vol] fun x => g (x - y) := by
  refine (Lp.coeFn_compMeasurePreserving (hg.toLp g) (translation_preserving y)).trans ?_
  have h := (translation_preserving y).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp
  simpa only [Function.comp_def, translation, ContinuousMap.coe_mk, sub_eq_add_neg] using h

private def averageLp (k : E → ℝ) (z : Y) : Y :=
  ∫ y : E, k y • translate y z ∂vol

private theorem average_integrable {k : E → ℝ} (hk : Continuous k) (hc : HasCompactSupport k)
    (z : Y) : Integrable (fun y : E => k y • translate y z) vol :=
  (hk.smul (translate_continuous z)).integrable_of_hasCompactSupport
    (hc.smul_right (f' := fun y => translate y z))

private theorem average_norm_le {k : E → ℝ} (z : Y)
    (hn : ∀ y, 0 ≤ k y) (hm : (∫ y, k y ∂vol) = 1) :
    ‖averageLp k z‖ ≤ ‖z‖ := by
  calc
    _ ≤ ∫ y : E, ‖k y • translate y z‖ ∂vol := norm_integral_le_integral_norm _
    _ = ∫ y : E, k y * ‖z‖ ∂vol := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change ‖k y • translate y z‖ = k y * ‖z‖
        rw [norm_smul, Real.norm_of_nonneg (hn y), translate_norm]
    _ = ‖z‖ := by rw [integral_mul_const, hm, one_mul]

private theorem average_error_le {k : E → ℝ} (hk : Continuous k) (hc : HasCompactSupport k)
    (z : Y) (hn : ∀ y, 0 ≤ k y) (hm : (∫ y, k y ∂vol) = 1) :
    ‖averageLp k z - z‖ ≤ ∫ y, k y * ‖translate y z - z‖ ∂vol := by
  have hki : Integrable k vol := hk.integrable_of_hasCompactSupport hc
  have hDifference : (∫ y : E, k y • (translate y z - z) ∂vol) = averageLp k z - z := by
    simp_rw [smul_sub]
    rw [integral_sub (average_integrable hk hc z) (hki.smul_const z), integral_smul_const, hm,
      one_smul]
    rfl
  rw [← hDifference]
  calc
    _ ≤ ∫ y : E, ‖k y • (translate y z - z)‖ ∂vol := norm_integral_le_integral_norm _
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change ‖k y • (translate y z - z)‖ = k y * ‖translate y z - z‖
        rw [norm_smul, Real.norm_of_nonneg (hn y)]

/-- Integration on a finite-volume test set gives a continuous linear map on the
actual ambient scalar L² space. -/
private def setIntegral (s : Set E) (hs : vol s < ⊤) : Y →L[ℝ] ℝ := by
  let ν := vol.restrict s
  let c : ℝ≥0∞ := ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let L : Y →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ x in s, v x ∂vol
      map_add' := fun v w => by
        change (∫ x in s, (v + w) x ∂vol) = (∫ x in s, v x ∂vol) + ∫ x in s, w x ∂vol
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add v w))]
        exact integral_add (integrableOn_Lp_of_measure_ne_top v hp hs.ne)
          (integrableOn_Lp_of_measure_ne_top w hp hs.ne)
      map_smul' := fun a v => by
        change (∫ x in s, (a • v) x ∂vol) = a • ∫ x in s, v x ∂vol
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul a v))]
        exact integral_smul a _ }
  have hc : c ≠ ⊤ := by
    apply (ENNReal.rpow_lt_top_of_nonneg ?_ ?_).ne
    · norm_num
    · simpa [ν] using hs.ne
  refine L.mkContinuous c.toReal ?_
  intro v
  have hv : AEStronglyMeasurable (fun x : E => v x) ν := (Lp.aestronglyMeasurable v).restrict
  have hse : eLpNorm (fun x : E => v x) 1 ν ≤ eLpNorm v 2 vol * c :=
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hv).trans
      (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure _ Measure.restrict_le_self) (by positivity))
  change ‖∫ x in s, v x ∂vol‖ ≤ c.toReal * ‖v‖
  calc
    _ ≤ ∫ x in s, ‖v x‖ ∂vol := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x : E => v x) 1 ν).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hv, integral_norm_eq_lintegral_enorm hv]
    _ ≤ _ := by
      rw [Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top v) hc) hse

private theorem average_readback {k g : E → ℝ} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hg : MemLp g 2 vol) (hgSupport : HasCompactSupport g) :
    (fun x : E => averageLp k (hg.toLp g) x) =ᵐ[vol] fun x => ∫ y, k y • g (x - y) ∂vol := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let v := hg.toLp g
  let f (x : E) := ∫ y, k y • g (x - y) ∂vol
  have hfSmooth : ContDiff ℝ ∞ f :=
    hc.contDiff_convolution_left scalarAction hk (hg.locallyIntegrable hp)
  have hf : MemLp f 2 vol :=
    hfSmooth.continuous.memLp_of_hasCompactSupport (hc.convolution (L := scalarAction) (μ := vol) hgSupport)
  have hin (w : Y) (s : Set E) (_ : MeasurableSet s) (hvols : vol s < ⊤) : IntegrableOn w s vol :=
    integrableOn_Lp_of_measure_ne_top w hp hvols.ne
  refine (Lp.ae_eq_of_forall_setIntegral_eq (averageLp k v) (hf.toLp f) (by norm_num) (by norm_num)
    (hin _) (hin _) ?_).trans hf.coeFn_toLp
  intro s _ hvols
  let I : Y →L[ℝ] ℝ := setIntegral s hvols
  have hki : Integrable k vol := hk.continuous.integrable_of_hasCompactSupport hc
  have hgi : Integrable g vol :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport g)).mp
      ((hg.locallyIntegrable hp).integrableOn_isCompact hgSupport.isCompact)
  have hpairs : Integrable (Function.uncurry (fun x y : E => k y • g (x - y)))
      ((vol.restrict s).prod vol) :=
    (hki.convolution_integrand scalarAction hgi).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  calc
    (∫ x in s, averageLp k v x ∂vol) = I (averageLp k v) := rfl
    _ = ∫ y : E, I (k y • translate y v) ∂vol :=
      (I.integral_comp_comm (average_integrable hk.continuous hc v)).symm
    _ = ∫ y : E, ∫ x in s, k y • g (x - y) ∂vol ∂vol := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change (∫ x in s, (k y • translate y v) x ∂vol) = _
      apply integral_congr_ae
      exact ae_restrict_of_ae ((Lp.coeFn_smul (k y) (translate y v)).trans
        ((translate_readback hg y).fun_comp (fun w : ℝ => k y • w)))
    _ = ∫ x in s, f x ∂vol := (integral_integral_swap hpairs).symm
    _ = ∫ x in s, hf.toLp f x ∂vol := integral_congr_ae (ae_restrict_of_ae hf.coeFn_toLp.symm)

private theorem average_tendsto (z : Y) (r : ℕ → ℝ) (k : ℕ → E → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hk : ∀ n, Continuous (k n))
    (hc : ∀ n, HasCompactSupport (k n)) (hn : ∀ n y, 0 ≤ k n y)
    (hs : ∀ n, tsupport (k n) ⊆ Metric.closedBall (0 : E) (r n))
    (hm : ∀ n, (∫ y, k n y ∂vol) = 1) :
    Tendsto (fun n => averageLp (k n) z) atTop (𝓝 z) := by
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  have hnbr : ∀ᶠ y : E in 𝓝 (0 : E), ‖translate y z - z‖ < ε / 2 := by
    have ht := (translate_continuous z).continuousAt (x := (0 : E))
    have ht' : ∀ᶠ y : E in 𝓝 (0 : E), translate y z ∈ Metric.ball (translate 0 z) (ε / 2) :=
      ht.eventually (Metric.ball_mem_nhds (translate 0 z) (half_pos hε))
    exact ht'.mono fun y hy => by
      simpa only [Metric.mem_ball, dist_eq_norm, translate_zero] using hy
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp hnbr
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr δ hδ
  refine ⟨N, fun n hNn => ?_⟩
  rw [dist_eq_norm]
  calc
    _ ≤ ∫ y, k n y * ‖translate y z - z‖ ∂vol := average_error_le (hk n) (hc n) z (hn n) (hm n)
    _ ≤ ∫ y, k n y * (ε / 2) ∂vol := by
      apply integral_mono_of_nonneg
        (Eventually.of_forall fun y => mul_nonneg (hn n y) (norm_nonneg _))
        (((hk n).integrable_of_hasCompactSupport (hc n)).mul_const _)
      exact Eventually.of_forall fun y => by
        change k n y * ‖translate y z - z‖ ≤ k n y * (ε / 2)
        by_cases hy : y ∈ Metric.closedBall (0 : E) (r n)
        · have hnδ : r n < δ := (le_abs_self _).trans_lt (by simpa using hN n hNn)
          exact mul_le_mul_of_nonneg_left
            (hsmall y ((Metric.mem_closedBall.mp hy).trans_lt hnδ)).le (hn n y)
        · have hky : k n y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hs n h)
          simp only [hky, zero_mul, le_refl]
    _ = ε / 2 := by rw [integral_mul_const, hm n, one_mul]
    _ < ε := half_lt_self hε

/-- The original scalar restricted L² class has its physical zero extension and
the prescribed normalized mollifiers converge to that same ambient L² class. -/
theorem the_same_spatial_restricted_lp_has_its_actual_mollifier_limit :
    ExpectedWholeB2409 := by
  dsimp only [ExpectedWholeB2409]
  intro O hO hCompact u r k _hrPos hr hk hn hs hm
  let g : E → ℝ := O.indicator (fun y => u y)
  have hg : MemLp g 2 vol := (memLp_indicator_iff_restrict hO.measurableSet).2 (Lp.memLp u)
  have hgs : Function.support g ⊆ O := by
    intro y hy
    by_contra h
    exact hy (indicator_of_notMem h _)
  have hgc : HasCompactSupport g :=
    hCompact.of_isClosed_subset (isClosed_tsupport _) (closure_mono hgs)
  have hc (n : ℕ) : HasCompactSupport (k n) :=
    (isCompact_closedBall (0 : E) (r n)).of_isClosed_subset (isClosed_tsupport _) (hs n)
  let z := hg.toLp g
  let s (n : ℕ) := averageLp (k n) z
  refine ⟨z, s, hg.coeFn_toLp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hO.measurableSet]
  · intro n
    refine (average_readback (hk n) (hc n) hg hgc).trans (Eventually.of_forall fun x => ?_)
    change (k n ⋆[scalarAction, vol] g) x = ∫ y in O, u y * k n (x - y) ∂vol
    rw [convolution_eq_swap scalarAction, ← integral_indicator hO.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change k n (x - y) * g y = O.indicator (fun a => u a * k n (x - a)) y
      by_cases hy : y ∈ O
      · simp only [g, indicator_of_mem hy, mul_comm]
      · simp only [g, indicator_of_notMem hy, mul_zero]
  · exact fun n => average_norm_le z (hn n) (hm n)
  · exact fun n => average_error_le (hk n).continuous (hc n) z (hn n) (hm n)
  · exact average_tendsto z r k hr (fun n => (hk n).continuous) hc hn hs hm

end KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualMollifierLimit

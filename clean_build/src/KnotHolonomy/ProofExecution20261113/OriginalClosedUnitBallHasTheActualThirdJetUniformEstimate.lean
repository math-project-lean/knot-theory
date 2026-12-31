import KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasAFiniteInteriorAndNormalCollarCover
import Mathlib.Analysis.Calculus.TaylorIntegral

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedUnitBallHasTheActualThirdJetUniformEstimate

#eval IO.eprintln "B1015:START:NOT_PASS"

private abbrev E := S4StereographicMetric.E4
private abbrev B : Set E := Metric.ball 0 1
private abbrev C : Set E := Metric.closedBall 0 1
private abbrev W : Set E := Metric.ball 0 (1 / 2)
private abbrev Wclosed : Set E := Metric.closedBall 0 (1 / 2)
private abbrev μ : Measure E := volume.restrict B
private abbrev ν : Measure E := volume.restrict W
private abbrev I : Set ℝ := Icc 0 1
private abbrev τ : Measure ℝ := volume.restrict I
private abbrev mass : ℝ := (ν univ).toReal

private instance halfBallFinite : IsFiniteMeasure ν :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private instance intervalFinite : IsFiniteMeasure τ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩

private theorem mass_pos : 0 < mass := by
  have hp : 0 < ν univ := by
    rw [Measure.restrict_apply_univ]
    exact Metric.measure_ball_pos volume 0 (by norm_num)
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)

private theorem time_mass : (τ univ).toReal = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private theorem integrable_of_compact_ae {X : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ρ : Measure X} [IsFiniteMeasure ρ] {S : Set X} {g : X → ℝ}
    (hS : IsCompact S) (hmem : ∀ᵐ z ∂ρ, z ∈ S) (hg : Continuous g) :
    Integrable g ρ := by
  have h := hg.continuousOn.integrableOn_compact (μ := ρ) hS
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at h

private theorem ae_halfBall : ∀ᵐ z ∂ν, z ∈ W :=
  ae_restrict_mem Metric.isOpen_ball.measurableSet

private theorem ae_time : ∀ᵐ t ∂τ, t ∈ I :=
  ae_restrict_mem measurableSet_Icc

private theorem halfBall_integrable {g : E → ℝ} (hg : Continuous g) :
    Integrable g ν :=
  integrable_of_compact_ae (isCompact_closedBall _ _)
    (ae_halfBall.mono fun _ hz => Metric.ball_subset_closedBall hz) hg

private theorem time_integrable {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g τ :=
  integrable_of_compact_ae isCompact_Icc ae_time hg

private theorem unitBall_integrable {g : E → ℝ} (hg : Continuous g) :
    Integrable g μ := by
  exact (hg.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0 : E) 1)).mono_set Metric.ball_subset_closedBall

private theorem cs_halfBall {g : E → ℝ} (hg : Integrable g ν)
    (hg₂ : Integrable (fun z => g z ^ 2) ν) :
    (∫ z, g z ∂ν) ≤ Real.sqrt mass * Real.sqrt (∫ z, g z ^ 2 ∂ν) := by
  let L := ∫ z, g z ∂ν
  let Q := ∫ z, g z ^ 2 ∂ν
  let c := L / mass
  have hshift : (∫ z, (g z - c) ^ 2 ∂ν) = Q - 2 * c * L + mass * c ^ 2 := by
    calc
      _ = ∫ z, g z ^ 2 - (2 * c) * g z + c ^ 2 ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by ring
      _ = (∫ z, g z ^ 2 - (2 * c) * g z ∂ν) + ∫ _ : E, c ^ 2 ∂ν :=
        integral_add (hg₂.sub (hg.const_mul (2 * c))) (integrable_const _)
      _ = (Q - ∫ z, (2 * c) * g z ∂ν) + ∫ _ : E, c ^ 2 ∂ν :=
        congrArg (fun a => a + ∫ _ : E, c ^ 2 ∂ν)
          (integral_sub hg₂ (hg.const_mul (2 * c)))
      _ = _ := by
        rw [integral_const_mul, integral_const]
        rfl
  have hmc : mass * c = L := by
    dsimp [c]
    field_simp [mass_pos.ne']
  have hnonneg := integral_nonneg (μ := ν) (f := fun z => (g z - c) ^ 2)
    fun _ => sq_nonneg _
  rw [hshift] at hnonneg
  have hbound : L ^ 2 ≤ mass * Q := by
    have hpoly : mass * (Q - 2 * c * L + mass * c ^ 2) = mass * Q - L ^ 2 := by
      calc
        _ = mass * Q - 2 * (mass * c) * L + (mass * c) ^ 2 := by ring
        _ = _ := by rw [hmc]; ring
    have h := mul_nonneg mass_pos.le hnonneg
    rw [hpoly] at h
    exact sub_nonneg.mp h
  exact (Real.le_sqrt_of_sq_le hbound).trans_eq (Real.sqrt_mul mass_pos.le _)

#eval IO.eprintln "B1015:COMPACT_INTEGRABILITY_AND_CAUCHY_SCHWARZ:NOT_PASS"

private abbrev segment (z x : E) (t : ℝ) : E := z + t • (x - z)

private theorem segment_eq (z x : E) (t : ℝ) :
    segment z x t = t • x + (1 - t) • z := by
  unfold segment
  rw [smul_sub, sub_smul, one_smul]
  abel

private theorem segment_mem_ball {z x : E} (hz : z ∈ W) (hx : x ∈ C)
    {t : ℝ} (ht : t ∈ I) (ht₁ : t < 1) : segment z x t ∈ B := by
  rw [Metric.mem_ball, dist_zero_right]
  have hz' : ‖z‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [segment_eq]
  calc
    ‖t • x + (1 - t) • z‖ ≤ ‖t • x‖ + ‖(1 - t) • z‖ := norm_add_le _ _
    _ = t * ‖x‖ + (1 - t) * ‖z‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    _ < t * 1 + (1 - t) * (1 / 2) :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx' ht.1)
        (mul_lt_mul_of_pos_left hz' (sub_pos.mpr ht₁))
    _ ≤ 1 := by linarith [ht.2]

private theorem affine_volume_map (a : E) (r : ℝ) (hr : 0 < r) :
    Measure.map (fun z : E => a + r • z) volume =
      ENNReal.ofReal ((r ^ 4)⁻¹) • (volume : Measure E) := by
  let translate : E → E := fun z => a + z
  let dilate : E → E := fun z => r • z
  have hTranslate : MeasurePreserving translate volume volume := measurePreserving_add_left volume a
  have hDilate : Measurable dilate := (continuous_id.const_smul r).measurable
  have hRank : Module.finrank ℝ E = 4 := finrank_euclideanSpace_fin
  have hMap : Measure.map dilate volume =
      ENNReal.ofReal ((r ^ 4)⁻¹) • (volume : Measure E) := by
    simpa only [hRank, abs_of_pos (inv_pos.mpr (pow_pos hr 4))] using
      (Measure.map_addHaar_smul (volume : Measure E) hr.ne')
  change Measure.map (translate ∘ dilate) volume = _
  rw [← Measure.map_map hTranslate.measurable hDilate, hMap,
    Measure.map_smul _ hTranslate.measurable.aemeasurable, hTranslate.map_eq]

private theorem square_slice_le {g : E → ℝ}
    (hg₂ : Integrable (fun z => g z ^ 2) μ)
    {x : E} (hx : x ∈ C) {t : ℝ} (ht : t ∈ I) (ht₁ : t < 1) :
    (∫ z, (g (segment z x t)) ^ 2 ∂ν) ≤
      ((1 - t) ^ 4)⁻¹ * ∫ z, (g z) ^ 2 ∂μ := by
  let T := fun z : E => segment z x t
  let r := 1 - t
  let c := (r ^ 4)⁻¹
  have hr : 0 < r := sub_pos.mpr ht₁
  have hc : 0 ≤ c := inv_nonneg.mpr (pow_nonneg hr.le _)
  have hT : Continuous T := by unfold T segment; fun_prop
  have hAff : T = (fun z => t • x + r • z) := funext fun z => segment_eq z x t
  have hDom : Measure.map T ν ≤ ENNReal.ofReal c • μ := by
    have hs : ∀ᵐ z ∂(Measure.map T ν), z ∈ B := by
      apply (ae_map_iff hT.measurable.aemeasurable Metric.isOpen_ball.measurableSet).2
      exact ae_halfBall.mono fun _ hz => segment_mem_ball hz hx ht ht₁
    calc
      Measure.map T ν = (Measure.map T ν).restrict B :=
        (Measure.restrict_eq_self_of_ae_mem hs).symm
      _ ≤ (Measure.map T volume).restrict B :=
        Measure.restrict_mono Subset.rfl (Measure.map_mono Measure.restrict_le_self hT.measurable)
      _ = ENNReal.ofReal c • μ := by rw [hAff, affine_volume_map _ _ hr, Measure.restrict_smul]
  have hgScaled : Integrable (fun z => g z ^ 2) (ENNReal.ofReal c • μ) :=
    hg₂.smul_measure ENNReal.ofReal_ne_top
  calc
    _ = ∫ z, g z ^ 2 ∂(Measure.map T ν) :=
      (integral_map hT.measurable.aemeasurable
        (hgScaled.mono_measure hDom).aestronglyMeasurable).symm
    _ ≤ ∫ z, g z ^ 2 ∂(ENNReal.ofReal c • μ) :=
      integral_mono_measure hDom (Eventually.of_forall fun z => sq_nonneg (g z)) hgScaled
    _ = _ := by rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]

private abbrev weighted (g : E → ℝ) (x z : E) (t : ℝ) : ℝ :=
  (1 - t) ^ 2 * g (segment z x t)

private theorem weighted_slice_le {g : E → ℝ} (hg : Continuous g)
    {x : E} (hx : x ∈ C) {t : ℝ} (ht : t ∈ I) :
    (∫ z, weighted g x z t ∂ν) ≤ Real.sqrt mass * Real.sqrt (∫ z, g z ^ 2 ∂μ) := by
  by_cases ht₁ : t = 1
  · simp [weighted, ht₁]
    positivity
  have hlt : t < 1 := lt_of_le_of_ne ht.2 ht₁
  have hr : 0 < 1 - t := sub_pos.mpr hlt
  have hT : Continuous (fun z => g (segment z x t)) := by
    apply hg.comp
    unfold segment
    fun_prop
  have hcs := cs_halfBall (halfBall_integrable hT) (halfBall_integrable (hT.pow 2))
  have hscale := square_slice_le (unitBall_integrable (hg.pow 2)) hx ht hlt
  have hroot : Real.sqrt (((1 - t) ^ 4)⁻¹) = ((1 - t) ^ 2)⁻¹ := by
    rw [Real.sqrt_inv, show (1 - t) ^ 4 = ((1 - t) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  calc
    _ = (1 - t) ^ 2 * ∫ z, g (segment z x t) ∂ν := integral_const_mul _ _
    _ ≤ (1 - t) ^ 2 * (Real.sqrt mass * Real.sqrt (∫ z, (g (segment z x t)) ^ 2 ∂ν)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ (1 - t) ^ 2 *
        (Real.sqrt mass * Real.sqrt (((1 - t) ^ 4)⁻¹ * ∫ z, g z ^ 2 ∂μ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hscale) (Real.sqrt_nonneg _)) (sq_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg hr.le _)), hroot]
      field_simp [hr.ne']

private theorem weighted_integrable {g : E → ℝ} (hg : Continuous g) (x : E) :
    Integrable (fun p : E × ℝ => weighted g x p.1 p.2) (ν.prod τ) := by
  have hFirst : Wclosed =ᵐ[ν] univ :=
    ae_halfBall.mono fun _ hz => by simp [Metric.ball_subset_closedBall hz]
  have hSecond : I =ᵐ[τ] univ := ae_time.mono fun _ ht => by simp [ht]
  have hSupport : ∀ᵐ p ∂(ν.prod τ), p ∈ Wclosed ×ˢ I :=
    (Measure.set_prod_ae_eq hFirst hSecond).mono fun _ hp => hp.mpr (by simp)
  refine integrable_of_compact_ae ((isCompact_closedBall _ _).prod isCompact_Icc) hSupport ?_
  unfold weighted segment
  fun_prop

private theorem weighted_average_le {g : E → ℝ} (hg : Continuous g)
    {x : E} (hx : x ∈ C) :
    (∫ z, (∫ t, weighted g x z t ∂τ) ∂ν) ≤
      Real.sqrt mass * Real.sqrt (∫ z, g z ^ 2 ∂μ) := by
  have hBoth := weighted_integrable hg x
  rw [integral_integral_swap (f := fun z t => weighted g x z t) hBoth]
  have h := integral_mono_ae hBoth.integral_prod_right (integrable_const _)
    (ae_time.mono fun _ ht => weighted_slice_le hg hx ht)
  simpa only [integral_const, measureReal_def, smul_eq_mul, time_mass, one_mul] using h

#eval IO.eprintln "B1015:AFFINE_HAAR_CANCELLATION_AND_FUBINI:NOT_PASS"

private abbrev jet (f : E → ℝ) (k : ℕ) (x : E) : ℝ := ‖iteratedFDeriv ℝ k f x‖

private theorem jet_continuous {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    Continuous (jet f k) :=
  (hf.continuous_iteratedFDeriv (m := k) (by simp)).norm

private theorem jet_application_le (f : E → ℝ) (k : ℕ) (z v : E) :
    ‖iteratedFDeriv ℝ k f z (fun _ => v)‖ ≤ jet f k z * ‖v‖ ^ k := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ k f z).le_opNorm (fun _ => v)

private theorem lower_taylor_term_le (f : E → ℝ) (k : ℕ) (hk : k ∈ Finset.range 3)
    (z v : E) (hv : ‖v‖ ≤ 2) :
    ‖(k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f z (fun _ => v)‖ ≤ 4 * jet f k z := by
  have hfac : 1 ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hInv : (k.factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfac
  have hNonneg : 0 ≤ (k.factorial : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hp : (2 : ℝ) ^ k ≤ 4 := by
    have hk' : k < 3 := Finset.mem_range.mp hk
    interval_cases k <;> norm_num
  rw [norm_smul, Real.norm_of_nonneg hNonneg]
  calc
    _ ≤ 1 * (jet f k z * ‖v‖ ^ k) :=
      mul_le_mul hInv (jet_application_le f k z v) (norm_nonneg _) zero_le_one
    _ ≤ 4 * jet f k z := by
      rw [one_mul, mul_comm 4]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) hv k).trans hp) (norm_nonneg _)

private theorem third_taylor_pointwise {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {x z : E} (hx : x ∈ C) (hz : z ∈ W) :
    ‖f x‖ ≤ 4 * (∑ k ∈ Finset.range 3, jet f k z) +
      4 * (∫ t, weighted (jet f 3) x z t ∂τ) := by
  let v := x - z
  have hz' : ‖z‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hv : ‖v‖ ≤ 2 := by
    have h := norm_sub_le x z
    dsimp [v]
    linarith
  let T := fun k : ℕ => (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f z (fun _ => v)
  let R := fun t : ℝ => (1 - t) ^ 2 • iteratedFDeriv ℝ 3 f (segment z x t) (fun _ => v)
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv (x := z) (y := v) (n := 2)
    (fun _ _ => hf3.contDiffAt)
  have hFormula : f x = (∑ k ∈ Finset.range 3, T k) + (1 / 2 : ℝ) * (∫ t, R t ∂τ) := by
    have hArg : z + v = x := by dsimp [v]; abel
    rw [hArg, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hTaylor
    simpa [T, R, segment, v, τ, Nat.factorial, smul_eq_mul, div_eq_mul_inv] using hTaylor
  have hLower : ‖∑ k ∈ Finset.range 3, T k‖ ≤ 4 * (∑ k ∈ Finset.range 3, jet f k z) := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => lower_taylor_term_le f k hk z v hv)
  have hLine : Continuous (fun t : ℝ => segment z x t) := by unfold segment; fun_prop
  have hEval : Continuous (fun t : ℝ => iteratedFDeriv ℝ 3 f (segment z x t) (fun _ => v)) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => E) ℝ (fun _ => v)).continuous.comp
      ((hf.continuous_iteratedFDeriv (m := 3) (by simp)).comp hLine)
  have hw : Continuous (fun t => weighted (jet f 3) x z t) :=
    ((continuous_const.sub continuous_id).pow 2).mul ((jet_continuous hf 3).comp hLine)
  have hR : Continuous R :=
    ((continuous_const.sub continuous_id).pow 2).smul hEval
  have hTail : ‖∫ t, R t ∂τ‖ ≤ 8 * ∫ t, weighted (jet f 3) x z t ∂τ := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm R).trans
      (integral_mono (time_integrable hR.norm) (time_integrable (hw.const_mul 8)) ?_)
    intro t
    change ‖R t‖ ≤ 8 * weighted (jet f 3) x z t
    rw [show ‖R t‖ = (1 - t) ^ 2 *
        ‖iteratedFDeriv ℝ 3 f (segment z x t) (fun _ => v)‖ by
      rw [show R t = _ from rfl, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]]
    calc
      _ ≤ (1 - t) ^ 2 * (jet f 3 (segment z x t) * ‖v‖ ^ 3) :=
        mul_le_mul_of_nonneg_left (jet_application_le f 3 _ _) (sq_nonneg _)
      _ = ((1 - t) ^ 2 * jet f 3 (segment z x t)) * ‖v‖ ^ 3 := by ring
      _ ≤ ((1 - t) ^ 2 * jet f 3 (segment z x t)) * 8 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (norm_nonneg _))
        have h := pow_le_pow_left₀ (norm_nonneg _) hv 3
        norm_num at h ⊢
        exact h
      _ = _ := by unfold weighted; ring
  rw [hFormula]
  have h := norm_add_le (∑ k ∈ Finset.range 3, T k) ((1 / 2 : ℝ) * ∫ t, R t ∂τ)
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  linarith [hLower, hTail]

private theorem jet_average_le {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    (∫ z, jet f k z ∂ν) ≤ Real.sqrt mass * Real.sqrt (∫ z, jet f k z ^ 2 ∂μ) := by
  have hc := jet_continuous hf k
  refine (cs_halfBall (halfBall_integrable hc) (halfBall_integrable (hc.pow 2))).trans ?_
  have hWB : W ⊆ B := Metric.ball_subset_ball (by norm_num)
  have hmono := integral_mono_measure (Measure.restrict_mono hWB le_rfl)
    (Eventually.of_forall fun z => sq_nonneg (jet f k z)) (unitBall_integrable (hc.pow 2))
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono) (Real.sqrt_nonneg _)

#eval IO.eprintln "B1015:POINTWISE_TAYLOR:NOT_PASS"


theorem smooth_functions_have_a_uniform_closed_ball_bound_from_the_same_open_ball_jets :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let C := Metric.closedBall (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  ∃ A : ℝ, 0 < A ∧
    ∀ f : E4 → ℝ, ContDiff ℝ ∞ f →
    ∀ x ∈ C,
      ‖f x‖ ≤ A * ∑ k ∈ Finset.range 4,
        Real.sqrt (∫ y : E4, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ)
:= by
  dsimp only
  refine ⟨4 * Real.sqrt mass / mass, div_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 mass_pos)) mass_pos, ?_⟩
  intro f hf x hx
  let Q := fun k : ℕ => Real.sqrt (∫ z, (jet f k z) ^ 2 ∂μ)
  let R := fun z : E => ∫ t, weighted (jet f 3) x z t ∂τ
  have hS : Integrable (fun z => ∑ k ∈ Finset.range 3, jet f k z) ν :=
    integrable_finsetSum _ fun k _ => halfBall_integrable (jet_continuous hf k)
  have hR : Integrable R ν := (weighted_integrable (jet_continuous hf 3) x).integral_prod_left
  have hLower : (∫ z, ∑ k ∈ Finset.range 3, jet f k z ∂ν) ≤
      Real.sqrt mass * ∑ k ∈ Finset.range 3, Q k := by
    rw [integral_finsetSum _ (fun k _ => halfBall_integrable (jet_continuous hf k)), Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => jet_average_le hf k
  have hTail : (∫ z, R z ∂ν) ≤ Real.sqrt mass * Q 3 :=
    weighted_average_le (jet_continuous hf 3) hx
  have hMajorant : Integrable (fun z => 4 * (∑ k ∈ Finset.range 3, jet f k z) + 4 * R z) ν :=
    (hS.const_mul 4).add (hR.const_mul 4)
  have hi := integral_mono_ae (integrable_const ‖f x‖) hMajorant
    (ae_halfBall.mono fun _ hz => third_taylor_pointwise hf hx hz)
  have hp : mass * ‖f x‖ ≤
      4 * (∫ z, ∑ k ∈ Finset.range 3, jet f k z ∂ν) + 4 * ∫ z, R z ∂ν := by
    calc
      _ ≤ ∫ z, 4 * (∑ k ∈ Finset.range 3, jet f k z) + 4 * R z ∂ν := by
        simpa only [integral_const, measureReal_def, smul_eq_mul, mass, Pi.add_apply] using hi
      _ = (∫ z, 4 * (∑ k ∈ Finset.range 3, jet f k z) ∂ν) + ∫ z, 4 * R z ∂ν :=
        integral_add (hS.const_mul 4) (hR.const_mul 4)
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  change ‖f x‖ ≤ 4 * Real.sqrt mass / mass * ∑ k ∈ Finset.range 4, Q k
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ mass_pos).mpr
  rw [Finset.sum_range_succ]
  calc
    ‖f x‖ * mass = mass * ‖f x‖ := mul_comm _ _
    _ ≤ 4 * (∫ z, ∑ k ∈ Finset.range 3, jet f k z ∂ν) + 4 * ∫ z, R z ∂ν := hp
    _ ≤ 4 * (Real.sqrt mass * ∑ k ∈ Finset.range 3, Q k) + 4 * (Real.sqrt mass * Q 3) :=
      add_le_add (mul_le_mul_of_nonneg_left hLower (by norm_num))
        (mul_le_mul_of_nonneg_left hTail (by norm_num))
    _ = _ := by ring

#eval IO.eprintln "B1015:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalClosedUnitBallHasTheActualThirdJetUniformEstimate

import KnotHolonomy.ProofExecution20261113.OriginalUnitBallScalarMeanSatisfiesSobolevPoincare
import KnotHolonomy.ProofExecution20261113.OriginalClosedBallHasItsActualLpFirstJetInterpolation

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators Interval ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalFourBallL1GradientLimitIsTheActualConstantMean

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1088:{stage}:NOT_PASS"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev E := S4StereographicMetric.E4
private abbrev B (a : E) (r : ℝ) : Set E := Metric.ball a r
private abbrev K (a : E) (r : ℝ) : Set E := Metric.closedBall a r
private abbrev μ (a : E) (r : ℝ) : Measure E := volume.restrict (B a r)
private abbrev I : Set ℝ := Icc 0 1
private abbrev τ : Measure ℝ := volume.restrict I
private abbrev mass (a : E) (r : ℝ) : ℝ := (μ a r univ).toReal

private theorem mass_finite (a : E) (r : ℝ) : μ a r univ < ⊤ := by
  rw [Measure.restrict_apply_univ]
  exact measure_ball_lt_top

private instance ballFinite (a : E) (r : ℝ) : IsFiniteMeasure (μ a r) := ⟨mass_finite a r⟩

private theorem mass_positive (a : E) {r : ℝ} (hr : 0 < r) : 0 < mass a r := by
  have h : 0 < μ a r univ := by
    rw [Measure.restrict_apply_univ]
    exact Metric.measure_ball_pos volume a hr
  exact ENNReal.toReal_pos h.ne' (mass_finite a r).ne

private theorem mem_ball_ae (a : E) (r : ℝ) : ∀ᵐ x ∂(μ a r), x ∈ B a r :=
  ae_restrict_mem Metric.isOpen_ball.measurableSet

private theorem mem_closed_ball_ae (a : E) (r : ℝ) : ∀ᵐ x ∂(μ a r), x ∈ K a r :=
  (mem_ball_ae a r).mono fun _ hx => Metric.ball_subset_closedBall hx

private theorem mem_interval_ae : ∀ᵐ t ∂τ, t ∈ I :=
  ae_restrict_mem measurableSet_Icc

private theorem interval_mass : (τ univ).toReal = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private theorem compact_integrable {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {S : Set X} {f : X → ℝ}
    (hS : IsCompact S) (hmem : ∀ᵐ x ∂ν, x ∈ S) (hf : ContinuousOn f S) : Integrable f ν := by
  have h := hf.integrableOn_compact (μ := ν) hS
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at h

private theorem ae_mem_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ξ : Measure Y} [SFinite ν] [SFinite ξ] {S : Set X} {T : Set Y}
    (hS : ∀ᵐ x ∂ν, x ∈ S) (hT : ∀ᵐ y ∂ξ, y ∈ T) :
    ∀ᵐ z ∂(ν.prod ξ), z ∈ S ×ˢ T := by
  have h₁ : S =ᵐ[ν] univ := hS.mono fun _ h => by simp [h]
  have h₂ : T =ᵐ[ξ] univ := hT.mono fun _ h => by simp [h]
  exact (Measure.set_prod_ae_eq h₁ h₂).mono fun z hz => hz.mpr (by simp)

private abbrev seg (x y : E) (t : ℝ) : E := x + t • (y - x)

private theorem seg_convex (x y : E) (t : ℝ) :
    seg x y t = (1 - t) • x + t • y := by
  unfold seg
  rw [smul_sub, sub_smul, one_smul]
  abel

section BallSegments
variable (a : E) (r : ℝ)

private theorem seg_mem_closed {x y : E} (hx : x ∈ (K a r)) (hy : y ∈ (K a r)) {t : ℝ} (ht : t ∈ I) :
    seg x y t ∈ (K a r) := by
  rw [seg_convex]
  exact (convex_closedBall a r) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

private theorem seg_mem_ball {x y : E} (hx : x ∈ (B a r)) (hy : y ∈ (B a r)) {t : ℝ} (ht : t ∈ I) :
    seg x y t ∈ (B a r) := by
  rw [seg_convex]
  exact (convex_ball a r) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

private theorem seg_continuous : Continuous (fun z : (E × E) × ℝ => seg z.1.1 z.1.2 z.2) := by
  unfold seg
  fun_prop

end BallSegments

private abbrev gradSize (a : E) (r : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ‖fderivWithin ℝ f (K a r) x‖

private theorem closed_ball_unique (a : E) {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (K a r) := by
  apply uniqueDiffOn_convex (convex_closedBall a r)
  exact ⟨a, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)⟩

private theorem segment_difference (a : E) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (K a r)) {x y : E} (hx : x ∈ B a r) (hy : y ∈ B a r) :
    |f x - f y| ≤ (2 * r) * ∫ t, gradSize a r f (seg x y t) ∂τ := by
  let D := fderivWithin ℝ f (K a r)
  let p := fun t : ℝ => D (seg x y t) (y - x)
  have hD : ContinuousOn D (K a r) :=
    hf.continuousOn_fderivWithin (closed_ball_unique a hr) (by simp)
  have hS : MapsTo (seg x y) I (K a r) :=
    fun _ ht => Metric.ball_subset_closedBall (seg_mem_ball a r hx hy ht)
  have hSc : Continuous (seg x y) := by unfold seg; fun_prop
  have hp : ContinuousOn p I :=
    (hD.comp hSc.continuousOn hS).clm_apply continuousOn_const
  have hFTC : (∫ t, p t ∂τ) = f y - f x := by
    change (∫ t in Icc (0 : ℝ) 1, p t) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (f ∘ seg x y) (p t) t := by
      have htI : t ∈ I := by simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
      have hs : seg x y t ∈ B a r := seg_mem_ball a r hx hy htI
      have hNear : K a r ∈ 𝓝 (seg x y t) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hs) Metric.ball_subset_closedBall
      have hF :=
        ((hf.differentiableOn (by simp) _ (hS htI)).hasFDerivWithinAt).hasFDerivAt hNear
      have hSeg : HasDerivAt (seg x y) (y - x) t := by
        have hLinear : HasDerivAt (fun s : ℝ => s • (y - x)) (y - x) t := by
          simpa only [one_smul] using (hasDerivAt_id' t).smul_const (y - x)
        exact hLinear.const_add x
      exact hF.comp_hasDerivAt t hSeg
    simpa [seg, add_sub_cancel] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hp.intervalIntegrable_of_Icc (by norm_num)))
  have hDistance : ‖y - x‖ ≤ 2 * r := by
    calc
      ‖y - x‖ = dist y x := (dist_eq_norm ..).symm
      _ ≤ dist y a + dist a x := dist_triangle .. 
      _ ≤ 2 * r := by
        rw [dist_comm a x]
        linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy]
  have hCompare (t : ℝ) : ‖p t‖ ≤ (2 * r) * gradSize a r f (seg x y t) := by
    calc
      ‖p t‖ ≤ ‖D (seg x y t)‖ * ‖y - x‖ := (D _).le_opNorm _
      _ ≤ ‖D (seg x y t)‖ * (2 * r) := mul_le_mul_of_nonneg_left hDistance (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hG : Integrable (fun t => gradSize a r f (seg x y t)) τ :=
    (hD.norm.comp hSc.continuousOn hS).integrableOn_Icc
  calc
    |f x - f y| = ‖∫ t, p t ∂τ‖ := by rw [hFTC,Real.norm_eq_abs]; exact abs_sub_comm _ _
    _ ≤ ∫ t, ‖p t‖ ∂τ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (2 * r) * gradSize a r f (seg x y t) ∂τ :=
      integral_mono hp.integrableOn_Icc.norm (hG.const_mul _) hCompare
    _ = _ := integral_const_mul _ _

private theorem affine_volume_map (z : E) (r : ℝ) (hr : 0 < r) :
    Measure.map (fun x : E => z + r • x) volume =
      ENNReal.ofReal ((r ^ 4)⁻¹) • (volume : Measure E) := by
  let translate : E → E := fun x => z + x
  let dilate : E → E := fun x => r • x
  have hTranslate : MeasurePreserving translate volume volume := measurePreserving_add_left volume z
  have hDilate : Measurable dilate := (continuous_id.const_smul r).measurable
  have hRank : Module.finrank ℝ E = 4 := finrank_euclideanSpace_fin
  have hMap : Measure.map dilate volume =
      ENNReal.ofReal ((r ^ 4)⁻¹) • (volume : Measure E) := by
    simpa only [hRank, abs_of_pos (inv_pos.mpr (pow_pos hr 4))] using
      (Measure.map_addHaar_smul (volume : Measure E) hr.ne')
  change Measure.map (translate ∘ dilate) volume = _
  rw [← Measure.map_map hTranslate.measurable hDilate, hMap,
    Measure.map_smul _ hTranslate.measurable.aemeasurable, hTranslate.map_eq]

section BallAveraging
variable (a : E) (r : ℝ)

private theorem first_half_slice {G : E → ℝ} (hG : Integrable G (μ a r)) (hNonneg : ∀ x, 0 ≤ G x)
    {y : E} (hy : y ∈ (B a r)) {t : ℝ} (ht : t ∈ I) (htHalf : t ≤ 1 / 2) :
    (∫ x, G (seg x y t) ∂(μ a r)) ≤ 16 * ∫ z, G z ∂(μ a r) := by
  let ρ := 1 - t
  let T := fun x : E => seg x y t
  let c := (ρ ^ 4)⁻¹
  have hr : 0 < ρ := by dsimp [ρ]; linarith
  have hc : 0 ≤ c := inv_nonneg.mpr (pow_nonneg hr.le _)
  have hT : Continuous T := by unfold T seg; fun_prop
  have hAff : T = (fun x => t • y + ρ • x) := by
    funext x
    rw [show T x = seg x y t from rfl, seg_convex, add_comm]
  have hDom : Measure.map T (μ a r) ≤ ENNReal.ofReal c • (μ a r) := by
    have hs : ∀ᵐ z ∂(Measure.map T (μ a r)), z ∈ (B a r) := by
      apply (ae_map_iff hT.measurable.aemeasurable Metric.isOpen_ball.measurableSet).2
      exact (mem_ball_ae a r).mono fun _ hx => (seg_mem_ball a r) hx hy ht
    calc
      Measure.map T (μ a r) = (Measure.map T (μ a r)).restrict (B a r) :=
        (Measure.restrict_eq_self_of_ae_mem hs).symm
      _ ≤ (Measure.map T volume).restrict (B a r) :=
        Measure.restrict_mono Subset.rfl (Measure.map_mono Measure.restrict_le_self hT.measurable)
      _ = ENNReal.ofReal c • (μ a r) := by rw [hAff, affine_volume_map _ _ hr, Measure.restrict_smul]
  have hGScale : Integrable G (ENNReal.ofReal c • (μ a r)) :=
    hG.smul_measure ENNReal.ofReal_ne_top
  have hScale : c ≤ 16 := by
    have hrHalf : (1 / 2 : ℝ) ≤ ρ := by dsimp [ρ]; linarith
    have hPow : (1 / 2 : ℝ) ^ 4 ≤ ρ ^ 4 := pow_le_pow_left₀ (by norm_num) hrHalf _
    calc
      c ≤ ((1 / 2 : ℝ) ^ 4)⁻¹ :=
        (inv_le_inv₀ (pow_pos hr 4) (by positivity : 0 < (1 / 2 : ℝ) ^ 4)).2 hPow
      _ = 16 := by norm_num
  calc
    (∫ x, G (seg x y t) ∂(μ a r)) = ∫ x, G x ∂(Measure.map T (μ a r)) :=
      (integral_map hT.measurable.aemeasurable (hGScale.mono_measure hDom).aestronglyMeasurable).symm
    _ ≤ ∫ x, G x ∂(ENNReal.ofReal c • (μ a r)) :=
      integral_mono_measure hDom (Eventually.of_forall hNonneg) hGScale
    _ = c * ∫ x, G x ∂(μ a r) := by rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale (integral_nonneg hNonneg)

private theorem slice_integrable {G : E → ℝ} (hG : ContinuousOn G (K a r)) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun z : E × E => G (seg z.1 z.2 t)) ((μ a r).prod (μ a r)) := by
  have hP : Continuous (fun z : E × E => seg z.1 z.2 t) := by unfold seg; fun_prop
  exact compact_integrable ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (ae_mem_product (mem_closed_ball_ae a r) (mem_closed_ball_ae a r))
    (hG.comp hP.continuousOn (fun z hz => (seg_mem_closed a r) hz.1 hz.2 ht))

private theorem double_slice_bound {G : E → ℝ} (hG : Integrable G (μ a r)) (hGC : ContinuousOn G (K a r))
    (hNonneg : ∀ x, 0 ≤ G x) {t : ℝ} (ht : t ∈ I) :
    (∫ z : E × E, G (seg z.1 z.2 t) ∂((μ a r).prod (μ a r))) ≤ (mass a r) * (16 * ∫ x, G x ∂(μ a r)) := by
  by_cases hHalf : t ≤ 1 / 2
  · have hSlice := (slice_integrable a r) hGC ht
    rw [integral_prod_symm _ hSlice]
    have h := integral_mono_ae hSlice.integral_prod_right
      (integrable_const (16 * ∫ x, G x ∂(μ a r)))
      ((mem_ball_ae a r).mono fun _ hy => (first_half_slice a r) hG hNonneg hy ht hHalf)
    simpa only [integral_const, measureReal_def, smul_eq_mul, mass] using h
  · have ht' : 1 - t ∈ I := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have htHalf' : 1 - t ≤ 1 / 2 := by linarith
    have hSlice := (slice_integrable a r) hGC ht
    rw [integral_prod _ hSlice]
    have hFlip (x y : E) : seg x y t = seg y x (1 - t) := by
      rw [seg_convex, seg_convex, sub_sub_cancel, add_comm]
    simp only [hFlip]
    have hSlice' := (slice_integrable a r) hGC ht'
    have h := integral_mono_ae hSlice'.integral_prod_right
      (integrable_const (16 * ∫ x, G x ∂(μ a r)))
      ((mem_ball_ae a r).mono fun _ hx => (first_half_slice a r) hG hNonneg hx ht' htHalf')
    simpa only [integral_const, measureReal_def, smul_eq_mul, mass] using h

private theorem triple_segment_integrable {G : E → ℝ} (hGC : ContinuousOn G (K a r)) :
    Integrable (fun z : (E × E) × ℝ => G (seg z.1.1 z.1.2 z.2)) (((μ a r).prod (μ a r)).prod τ) :=
  compact_integrable (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc)
    (ae_mem_product (ae_mem_product (mem_closed_ball_ae a r) (mem_closed_ball_ae a r)) mem_interval_ae)
    (hGC.comp seg_continuous.continuousOn (fun _ hz => (seg_mem_closed a r) hz.1.1 hz.1.2 hz.2))

private theorem double_average_bound {G : E → ℝ} (hG : Integrable G (μ a r)) (hGC : ContinuousOn G (K a r))
    (hNonneg : ∀ x, 0 ≤ G x) :
    (∫ z : E × E, (∫ t, G (seg z.1 z.2 t) ∂τ) ∂((μ a r).prod (μ a r))) ≤
      (mass a r) * (16 * ∫ x, G x ∂(μ a r)) := by
  have hTriple := (triple_segment_integrable a r) hGC
  have hSwap := integral_integral_swap
    (f := fun (z : E × E) (t : ℝ) => G (seg z.1 z.2 t)) hTriple
  rw [hSwap]
  have h := integral_mono_ae hTriple.integral_prod_right
    (integrable_const ((mass a r) * (16 * ∫ x, G x ∂(μ a r))))
    (mem_interval_ae.mono fun _ ht => (double_slice_bound a r) hG hGC hNonneg ht)
  simpa only [integral_const, measureReal_def, smul_eq_mul, interval_mass, one_mul] using h

end BallAveraging

private theorem mean_controls_l1 (a : E) {r : ℝ} (hr : 0 < r) (f : E → ℝ)
    (hf : ContDiffOn ℝ ∞ f (K a r)) :
    let m := (∫ x, f x ∂(μ a r)) / mass a r
    Integrable f (μ a r) ∧ Integrable (gradSize a r f) (μ a r) ∧
      (∫ x, |f x - m| ∂(μ a r)) ≤ (64 * r) * ∫ x, gradSize a r f x ∂(μ a r) := by
  intro m
  let ν := μ a r
  let V := mass a r
  let G := gradSize a r f
  have hV : 0 < V := mass_positive a hr
  have hC : IsCompact (K a r) := isCompact_closedBall _ _
  have hfI : Integrable f ν := compact_integrable hC (mem_closed_ball_ae a r) hf.continuousOn
  have hGC : ContinuousOn G (K a r) :=
    (hf.continuousOn_fderivWithin (closed_ball_unique a hr) (by simp)).norm
  have hGI : Integrable G ν := compact_integrable hC (mem_closed_ball_ae a r) hGC
  have hGpos (x : E) : 0 ≤ G x := norm_nonneg _
  have hMean (x : E) : V * |f x - m| ≤ ∫ y, |f x - f y| ∂ν := by
    have hEq : (∫ y, f x - f y ∂ν) = V * (f x - m) := by
      rw [integral_sub (integrable_const _) hfI, integral_const]
      change V * f x - (∫ y, f y ∂ν) = V * (f x - m)
      change V * f x - (∫ y, f y ∂ν) = V * (f x - (∫ y, f y ∂ν) / V)
      field_simp [hV.ne']
    have h := norm_integral_le_integral_norm (μ := ν) (fun y => f x - f y)
    simpa only [hEq,Real.norm_eq_abs,abs_mul,abs_of_pos hV] using h
  have hPairInt : Integrable (fun z : E × E => |f z.1 - f z.2|) (ν.prod ν) := by
    apply compact_integrable (hC.prod hC)
      (ae_mem_product (mem_closed_ball_ae a r) (mem_closed_ball_ae a r))
    have h₁ : ContinuousOn (fun z : E × E => f z.1) (K a r ×ˢ K a r) :=
      hf.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have h₂ : ContinuousOn (fun z : E × E => f z.2) (K a r ×ˢ K a r) :=
      hf.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
    exact (h₁.sub h₂).abs
  have hLow : V * (∫ x, |f x - m| ∂ν) ≤ ∫ z : E × E, |f z.1 - f z.2| ∂(ν.prod ν) := by
    rw [integral_prod _ hPairInt, ← integral_const_mul]
    exact integral_mono ((hfI.sub (integrable_const m)).abs.const_mul V)
      hPairInt.integral_prod_left hMean
  have hHigh : (∫ z : E × E, |f z.1 - f z.2| ∂(ν.prod ν)) ≤
      (2 * r) * ∫ z : E × E, (∫ t, G (seg z.1 z.2 t) ∂τ) ∂(ν.prod ν) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hPairInt ((triple_segment_integrable a r hGC).integral_prod_left.const_mul _)
    filter_upwards [ae_mem_product (mem_ball_ae a r) (mem_ball_ae a r)] with z hz
    exact segment_difference a hr hf hz.1 hz.2
  refine ⟨hfI,hGI,(mul_le_mul_iff_right₀ hV).mp ?_⟩
  calc
    V * (∫ x, |f x - m| ∂ν) ≤
        (2 * r) * ∫ z : E × E, (∫ t, G (seg z.1 z.2 t) ∂τ) ∂(ν.prod ν) := hLow.trans hHigh
    _ ≤ (2 * r) * (V * (16 * ∫ x, G x ∂ν)) :=
      mul_le_mul_of_nonneg_left (double_average_bound a r hGI hGC hGpos) (by positivity)
    _ = V * ((32 * r) * ∫ x, G x ∂ν) := by ring
    _ ≤ V * ((64 * r) * ∫ x, G x ∂ν) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
        (integral_nonneg hGpos)) hV.le

run_cmd recordBoundary "ACTUAL_WITHIN_DERIVATIVE_SEGMENT_AND_MEAN_DONE"

theorem same_ball_L1_limit_with_vanishing_gradient_is_its_constant_mean :
let E4 := S4StereographicMetric.E4;
  ∀ (a : E4) (r : ℝ), 0 < r →
    let B := Metric.ball a r;
    let C := Metric.closedBall a r;
    let μ := (volume : Measure E4).restrict B;
    let V := (μ Set.univ).toReal;
    let avg := fun f : E4 → ℝ => (∫ x : E4, f x ∂μ) / V;
    let err := fun (f g : E4 → ℝ) => ∫ x : E4, |f x - g x| ∂μ;
    let gradL1 := fun f : E4 → ℝ => ∫ x : E4, ‖fderivWithin ℝ f C x‖ ∂μ;
    0 < V ∧
    (∀ f : E4 → ℝ, ContDiffOn ℝ ∞ f C →
      Integrable f μ ∧ Integrable (fun x : E4 => ‖fderivWithin ℝ f C x‖) μ ∧
      err f (fun _ => avg f) ≤ (64 * r) * gradL1 f) ∧
    ∀ (f : E4 → ℝ) (u : ℕ → E4 → ℝ), Integrable f μ →
      (∀ n, ContDiffOn ℝ ∞ (u n) C) →
      Tendsto (fun n => err (u n) f) atTop (𝓝 0) →
      Tendsto (fun n => gradL1 (u n)) atTop (𝓝 0) →
      f =ᵐ[μ] (fun _ => avg f) := by
  dsimp only
  intro a r hr
  let ν := μ a r
  let V := mass a r
  let m (f : E → ℝ) := (∫ x, f x ∂ν) / V
  let err (f g : E → ℝ) := ∫ x, |f x - g x| ∂ν
  let grad (f : E → ℝ) := ∫ x, gradSize a r f x ∂ν
  have hV : 0 < V := mass_positive a hr
  have hP := mean_controls_l1 a hr
  refine ⟨hV,hP,?_⟩
  intro f u hf hu hErr hGrad
  have hU (n : ℕ) : Integrable (u n) ν := (hP (u n) (hu n)).1
  have hAbs : Integrable (fun x => |f x - m f|) ν := (hf.sub (integrable_const _)).abs
  have hMean (n : ℕ) : V * |m (u n) - m f| ≤ err (u n) f := by
    have hEq : (∫ x, u n x - f x ∂ν) = V * (m (u n) - m f) := by
      rw [integral_sub (hU n) hf]
      change (∫ x, u n x ∂ν) - (∫ x, f x ∂ν) =
        V * ((∫ x, u n x ∂ν) / V - (∫ x, f x ∂ν) / V)
      field_simp [hV.ne']
    have h := norm_integral_le_integral_norm (μ := ν) (fun x => u n x - f x)
    simpa only [hEq,Real.norm_eq_abs,abs_mul,abs_of_pos hV,err] using h
  have hUpper (n : ℕ) : err f (fun _ => m f) ≤ 2 * err (u n) f + (64 * r) * grad (u n) := by
    let g₁ : E → ℝ := fun x => |u n x - f x|
    let g₂ : E → ℝ := fun x => |u n x - m (u n)|
    let g₃ : E → ℝ := fun _ => |m (u n) - m f|
    have hg₁ : Integrable g₁ ν := ((hU n).sub hf).abs
    have hg₂ : Integrable g₂ ν := ((hU n).sub (integrable_const _)).abs
    have hg₃ : Integrable g₃ ν := integrable_const _
    have hPoint (x : E) : |f x - m f| ≤ (g₁ x + g₂ x) + g₃ x := by
      calc
        _ = |(f x - u n x) + (u n x - m (u n)) + (m (u n) - m f)| := by
          congr 1
          ring
        _ ≤ |(f x - u n x) + (u n x - m (u n))| + g₃ x := abs_add_le _ _
        _ ≤ (g₁ x + g₂ x) + g₃ x := by
          apply add_le_add_left
          simpa only [g₁,g₂,abs_sub_comm (f x) (u n x)] using
            (abs_add_le (f x - u n x) (u n x - m (u n)))
    have hInt : (∫ x, |f x - m f| ∂ν) ≤ ∫ x, (g₁ x + g₂ x) + g₃ x ∂ν :=
      integral_mono hAbs ((hg₁.add hg₂).add hg₃) hPoint
    have hSplit₁ : (∫ x, (g₁ x + g₂ x) + g₃ x ∂ν) =
        (∫ x, g₁ x + g₂ x ∂ν) + ∫ x, g₃ x ∂ν := integral_add (hg₁.add hg₂) hg₃
    have hSplit₂ : (∫ x, g₁ x + g₂ x ∂ν) =
        (∫ x, g₁ x ∂ν) + ∫ x, g₂ x ∂ν := integral_add hg₁ hg₂
    rw [hSplit₁,hSplit₂] at hInt
    change err f (fun _ => m f) ≤ _ at hInt
    have hThird : (∫ x, g₃ x ∂ν) = V * |m (u n) - m f| := by
      simp only [g₃, integral_const, V, ν, mass, measureReal_def, smul_eq_mul]
    have hSecond : (∫ x, g₂ x ∂ν) ≤ (64 * r) * grad (u n) := (hP (u n) (hu n)).2.2
    calc
      _ ≤ ((∫ x, g₁ x ∂ν) + (∫ x, g₂ x ∂ν)) + (∫ x, g₃ x ∂ν) := hInt
      _ ≤ (err (u n) f + (64 * r) * grad (u n)) + err (u n) f :=
        add_le_add (add_le_add_right hSecond _) (by rw [hThird]; exact hMean n)
      _ = _ := by ring
  have hErr' : Tendsto (fun n => err (u n) f) atTop (𝓝 0) := hErr
  have hGrad' : Tendsto (fun n => grad (u n)) atTop (𝓝 0) := hGrad
  have hLimit : Tendsto (fun n => 2 * err (u n) f + (64 * r) * grad (u n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hErr').add
        ((tendsto_const_nhds (x := 64 * r)).mul hGrad')
  have hz : err f (fun _ => m f) = 0 :=
    le_antisymm (ge_of_tendsto' hLimit hUpper) (integral_nonneg fun _ => abs_nonneg _)
  have hAE := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => abs_nonneg _) hAbs).mp hz
  filter_upwards [hAE] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

run_cmd recordBoundary "SAME_L1_LIMIT_AND_CONSTANT_MEAN_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalFourBallL1GradientLimitIsTheActualConstantMean

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.MeanInequalities
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators Interval ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallScalarMeanSatisfiesSobolevPoincare


#eval IO.eprintln "B945:START:NOT_PASS"

private abbrev E := S4StereographicMetric.E4
private abbrev B : Set E := Metric.ball 0 1
private abbrev K : Set E := Metric.closedBall 0 1
private abbrev μ : Measure E := volume.restrict B
private abbrev I : Set ℝ := Icc 0 1
private abbrev τ : Measure ℝ := volume.restrict I
private abbrev mass : ℝ := (μ univ).toReal

private theorem mass_finite : μ univ < ⊤ := by
  rw [Measure.restrict_apply_univ]
  exact measure_ball_lt_top

private instance unitBallFinite : IsFiniteMeasure μ := ⟨mass_finite⟩

private theorem mass_positive : 0 < mass := by
  have h : 0 < μ univ := by
    rw [Measure.restrict_apply_univ]
    exact Metric.measure_ball_pos volume 0 zero_lt_one
  exact ENNReal.toReal_pos h.ne' mass_finite.ne

private theorem mem_ball_ae : ∀ᵐ x ∂μ, x ∈ B :=
  ae_restrict_mem Metric.isOpen_ball.measurableSet

private theorem mem_closed_ball_ae : ∀ᵐ x ∂μ, x ∈ K :=
  mem_ball_ae.mono fun _ hx => Metric.ball_subset_closedBall hx

private theorem mem_interval_ae : ∀ᵐ t ∂τ, t ∈ I :=
  ae_restrict_mem measurableSet_Icc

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

private abbrev density (f : E → ℝ) (x : E) : ℝ :=
  ∑ j : Fin 4, (fderiv ℝ f x (S4StereographicMetric.basis j)) ^ 2

private theorem density_nonneg (f : E → ℝ) (x : E) : 0 ≤ density f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem density_cont {U : Set E} {f : E → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (density f) U := by
  apply continuousOn_finsetSum
  intro j _
  exact ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).pow 2

private theorem actual_basis_bound (L : E →L[ℝ] ℝ) (v : E) :
    (L v) ^ 2 ≤ (∑ j : Fin 4, (L (S4StereographicMetric.basis j)) ^ 2) * ‖v‖ ^ 2 := by
  have hCoord : L v = ∑ j : Fin 4, L (S4StereographicMetric.basis j) * v j := by
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    calc
      L v = L (∑ j : Fin 4, e.repr v j • e j) := congrArg L (e.sum_repr v).symm
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply, e, S4StereographicMetric.basis, mul_comm]
  rw [hCoord, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => L (S4StereographicMetric.basis j)) v

private abbrev seg (x y : E) (t : ℝ) : E := x + t • (y - x)

private theorem seg_convex (x y : E) (t : ℝ) :
    seg x y t = (1 - t) • x + t • y := by
  unfold seg
  rw [smul_sub, sub_smul, one_smul]
  abel

private theorem seg_mem_closed {x y : E} (hx : x ∈ K) (hy : y ∈ K) {t : ℝ} (ht : t ∈ I) :
    seg x y t ∈ K := by
  rw [seg_convex]
  exact (convex_closedBall (0 : E) 1) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

private theorem seg_mem_ball {x y : E} (hx : x ∈ B) (hy : y ∈ B) {t : ℝ} (ht : t ∈ I) :
    seg x y t ∈ B := by
  rw [seg_convex]
  exact (convex_ball (0 : E) 1) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)

private theorem seg_continuous : Continuous (fun z : (E × E) × ℝ => seg z.1.1 z.1.2 z.2) := by
  unfold seg
  fun_prop

private theorem shifted_square_integral {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ}
    (hf : Integrable f ν) (hf₂ : Integrable (fun x => (f x) ^ 2) ν) (c : ℝ) :
    (∫ x, (f x - c) ^ 2 ∂ν) =
      (∫ x, (f x) ^ 2 ∂ν) - (2 * c) * (∫ x, f x ∂ν) + (ν univ).toReal * c ^ 2 := by
  have h (x : X) : (f x - c) ^ 2 = (f x) ^ 2 - (2 * c) * f x + c ^ 2 := by ring
  calc
    _ = ∫ x, (f x) ^ 2 - (2 * c) * f x + c ^ 2 ∂ν :=
      integral_congr_ae (Eventually.of_forall h)
    _ = (∫ x, (f x) ^ 2 - (2 * c) * f x ∂ν) + (∫ x, c ^ 2 ∂ν) :=
      integral_add (hf₂.sub (hf.const_mul (2 * c))) (integrable_const _)
    _ = _ := by
      rw [integral_sub hf₂ (hf.const_mul (2 * c)), integral_const_mul, integral_const]
      rfl

private theorem interval_mass : (τ univ).toReal = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private theorem segment_difference {U : Set E} {f : E → ℝ}
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    (f x - f y) ^ 2 ≤ 4 * ∫ t, density f (seg x y t) ∂τ := by
  let p := fun t : ℝ => fderiv ℝ f (seg x y t) (y - x)
  have hS : MapsTo (seg x y) I U := fun _ ht => hKU (seg_mem_closed hx hy ht)
  have hSc : Continuous (seg x y) := by unfold seg; fun_prop
  have hp : ContinuousOn p I :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp hSc.continuousOn hS).clm_apply
      continuousOn_const
  have hFTC : (∫ t, p t ∂τ) = f y - f x := by
    change (∫ t in Icc (0 : ℝ) 1, p t) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (f ∘ seg x y) (p t) t := by
      have htI : t ∈ I := by simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
      have hD := ((hf _ (hS htI)).contDiffAt (hU.mem_nhds (hS htI))).differentiableAt one_ne_zero
      have hSeg : HasDerivAt (seg x y) (y - x) t := by
        have hLinear : HasDerivAt (fun s : ℝ => s • (y - x)) (y - x) t := by
          simpa only [one_smul] using (hasDerivAt_id' t).smul_const (y - x)
        exact hLinear.const_add x
      exact hD.hasFDerivAt.comp_hasDerivAt t hSeg
    simpa [seg, add_sub_cancel] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hp.intervalIntegrable_of_Icc (by norm_num)))
  have hpI : Integrable p τ := hp.integrableOn_Icc
  have hp₂ : Integrable (fun t => (p t) ^ 2) τ := (hp.pow 2).integrableOn_Icc
  have hCauchy : (∫ t, p t ∂τ) ^ 2 ≤ ∫ t, (p t) ^ 2 ∂τ := by
    have h := shifted_square_integral hpI hp₂ (∫ t, p t ∂τ)
    have h0 : 0 ≤ ∫ t, (p t - (∫ s, p s ∂τ)) ^ 2 ∂τ := integral_nonneg fun _ => sq_nonneg _
    rw [h, interval_mass] at h0
    nlinarith
  have hDiff : ‖y - x‖ ≤ 2 := by
    have hNx : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hNy : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    exact (norm_sub_le _ _).trans (by linarith)
  have hPair : ∀ t, (p t)^2 ≤ 4 * density f (seg x y t) := by
    intro t
    have h := actual_basis_bound (fderiv ℝ f (seg x y t)) (y - x)
    exact h.trans (by
      rw [mul_comm 4]
      apply mul_le_mul_of_nonneg_left _ (density_nonneg _ _)
      nlinarith [norm_nonneg (y - x)])
  have hE : Integrable (fun t => density f (seg x y t)) τ :=
    ((density_cont hU hf).comp hSc.continuousOn hS).integrableOn_Icc
  have hMono := integral_mono (μ := τ) hp₂ (hE.const_mul 4) hPair
  rw [integral_const_mul] at hMono
  rw [hFTC] at hCauchy
  calc
    (f x - f y)^2 = (f y - f x)^2 := by ring
    _ ≤ ∫ t, (p t)^2 ∂τ := hCauchy
    _ ≤ _ := hMono

#eval IO.eprintln "B945:SEGMENT_FTC_AND_CAUCHY:NOT_PASS"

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

private theorem first_half_slice {G : E → ℝ} (hG : Integrable G μ) (hNonneg : ∀ x, 0 ≤ G x)
    {y : E} (hy : y ∈ B) {t : ℝ} (ht : t ∈ I) (htHalf : t ≤ 1 / 2) :
    (∫ x, G (seg x y t) ∂μ) ≤ 16 * ∫ z, G z ∂μ := by
  let r := 1 - t
  let T := fun x : E => seg x y t
  let c := (r ^ 4)⁻¹
  have hr : 0 < r := by dsimp [r]; linarith
  have hc : 0 ≤ c := inv_nonneg.mpr (pow_nonneg hr.le _)
  have hT : Continuous T := by unfold T seg; fun_prop
  have hAff : T = (fun x => t • y + r • x) := by
    funext x
    rw [show T x = seg x y t from rfl, seg_convex, add_comm]
  have hDom : Measure.map T μ ≤ ENNReal.ofReal c • μ := by
    have hs : ∀ᵐ z ∂(Measure.map T μ), z ∈ B := by
      apply (ae_map_iff hT.measurable.aemeasurable Metric.isOpen_ball.measurableSet).2
      exact mem_ball_ae.mono fun _ hx => seg_mem_ball hx hy ht
    calc
      Measure.map T μ = (Measure.map T μ).restrict B :=
        (Measure.restrict_eq_self_of_ae_mem hs).symm
      _ ≤ (Measure.map T volume).restrict B :=
        Measure.restrict_mono Subset.rfl (Measure.map_mono Measure.restrict_le_self hT.measurable)
      _ = ENNReal.ofReal c • μ := by rw [hAff, affine_volume_map _ _ hr, Measure.restrict_smul]
  have hGScale : Integrable G (ENNReal.ofReal c • μ) :=
    hG.smul_measure ENNReal.ofReal_ne_top
  have hScale : c ≤ 16 := by
    have hrHalf : (1 / 2 : ℝ) ≤ r := by dsimp [r]; linarith
    have hPow : (1 / 2 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hrHalf _
    calc
      c ≤ ((1 / 2 : ℝ) ^ 4)⁻¹ :=
        (inv_le_inv₀ (pow_pos hr 4) (by positivity : 0 < (1 / 2 : ℝ) ^ 4)).2 hPow
      _ = 16 := by norm_num
  calc
    (∫ x, G (seg x y t) ∂μ) = ∫ x, G x ∂(Measure.map T μ) :=
      (integral_map hT.measurable.aemeasurable (hGScale.mono_measure hDom).aestronglyMeasurable).symm
    _ ≤ ∫ x, G x ∂(ENNReal.ofReal c • μ) :=
      integral_mono_measure hDom (Eventually.of_forall hNonneg) hGScale
    _ = c * ∫ x, G x ∂μ := by rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale (integral_nonneg hNonneg)

private theorem slice_integrable {G : E → ℝ} (hG : ContinuousOn G K) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun z : E × E => G (seg z.1 z.2 t)) (μ.prod μ) := by
  have hP : Continuous (fun z : E × E => seg z.1 z.2 t) := by unfold seg; fun_prop
  exact compact_integrable ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (ae_mem_product mem_closed_ball_ae mem_closed_ball_ae)
    (hG.comp hP.continuousOn (fun z hz => seg_mem_closed hz.1 hz.2 ht))

private theorem double_slice_bound {G : E → ℝ} (hG : Integrable G μ) (hGC : ContinuousOn G K)
    (hNonneg : ∀ x, 0 ≤ G x) {t : ℝ} (ht : t ∈ I) :
    (∫ z : E × E, G (seg z.1 z.2 t) ∂(μ.prod μ)) ≤ mass * (16 * ∫ x, G x ∂μ) := by
  by_cases hHalf : t ≤ 1 / 2
  · have hSlice := slice_integrable hGC ht
    rw [integral_prod_symm _ hSlice]
    have h := integral_mono_ae hSlice.integral_prod_right
      (integrable_const (16 * ∫ x, G x ∂μ))
      (mem_ball_ae.mono fun _ hy => first_half_slice hG hNonneg hy ht hHalf)
    simpa only [integral_const, measureReal_def, smul_eq_mul, mass] using h
  · have ht' : 1 - t ∈ I := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have htHalf' : 1 - t ≤ 1 / 2 := by linarith
    have hSlice := slice_integrable hGC ht
    rw [integral_prod _ hSlice]
    have hFlip (x y : E) : seg x y t = seg y x (1 - t) := by
      rw [seg_convex, seg_convex, sub_sub_cancel, add_comm]
    simp only [hFlip]
    have hSlice' := slice_integrable hGC ht'
    have h := integral_mono_ae hSlice'.integral_prod_right
      (integrable_const (16 * ∫ x, G x ∂μ))
      (mem_ball_ae.mono fun _ hx => first_half_slice hG hNonneg hx ht' htHalf')
    simpa only [integral_const, measureReal_def, smul_eq_mul, mass] using h

private theorem triple_segment_integrable {G : E → ℝ} (hGC : ContinuousOn G K) :
    Integrable (fun z : (E × E) × ℝ => G (seg z.1.1 z.1.2 z.2)) ((μ.prod μ).prod τ) :=
  compact_integrable (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc)
    (ae_mem_product (ae_mem_product mem_closed_ball_ae mem_closed_ball_ae) mem_interval_ae)
    (hGC.comp seg_continuous.continuousOn (fun _ hz => seg_mem_closed hz.1.1 hz.1.2 hz.2))

private theorem double_average_bound {G : E → ℝ} (hG : Integrable G μ) (hGC : ContinuousOn G K)
    (hNonneg : ∀ x, 0 ≤ G x) :
    (∫ z : E × E, (∫ t, G (seg z.1 z.2 t) ∂τ) ∂(μ.prod μ)) ≤
      mass * (16 * ∫ x, G x ∂μ) := by
  have hTriple := triple_segment_integrable hGC
  have hSwap := integral_integral_swap
    (f := fun (z : E × E) (t : ℝ) => G (seg z.1 z.2 t)) hTriple
  rw [hSwap]
  have h := integral_mono_ae hTriple.integral_prod_right
    (integrable_const (mass * (16 * ∫ x, G x ∂μ)))
    (mem_interval_ae.mono fun _ ht => double_slice_bound hG hGC hNonneg ht)
  simpa only [integral_const, measureReal_def, smul_eq_mul, interval_mass, one_mul] using h

#eval IO.eprintln "B945:AFFINE_HAAR_AND_FUBINI:NOT_PASS"

private theorem poincare_on_ball (U : Set E) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : E → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    let m : ℝ := (∫ x, f x ∂μ) / mass
    Integrable f μ ∧ Integrable (fun x => (f x - m) ^ 2) μ ∧
    Integrable (density f) μ ∧ (∫ x, f x - m ∂μ) = 0 ∧
    (∫ x, (f x - m) ^ 2 ∂μ) ≤ 64 * ∫ x, density f x ∂μ := by
  intro m
  let u := fun x => f x - m
  have hfC : ContinuousOn f K := hf.continuousOn.mono hKU
  have hEC : ContinuousOn (density f) K := (density_cont hU hf).mono hKU
  have hK : IsCompact K := isCompact_closedBall _ _
  have hfI := compact_integrable hK mem_closed_ball_ae hfC
  have hE := compact_integrable hK mem_closed_ball_ae hEC
  have hu : Integrable u μ := hfI.sub (integrable_const m)
  have hu₂ : Integrable (fun x => (u x) ^ 2) μ :=
    compact_integrable hK mem_closed_ball_ae ((hfC.sub continuousOn_const).pow 2)
  have hu0 : (∫ x, u x ∂μ) = 0 := by
    change (∫ x, f x - m ∂μ) = 0
    rw [integral_sub hfI (integrable_const m), integral_const]
    change (∫ x, f x ∂μ) - mass * m = 0
    dsimp [m]
    field_simp [mass_positive.ne']
    ring
  let variance : ℝ := ∫ x, (u x) ^ 2 ∂μ
  have hVarGe : 0 ≤ variance := integral_nonneg fun _ => sq_nonneg _
  have hPair (x : E) : (∫ y, (f x - f y) ^ 2 ∂μ) = variance + mass * (u x)^2 := by
    calc
      _ = ∫ y, (u y - u x) ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y => by dsimp [u]; ring)
      _ = _ := by
        rw [shifted_square_integral hu hu₂, hu0, mul_zero, sub_zero]
  have hVariancePair :
      (∫ x, ∫ y, (f x - f y) ^ 2 ∂μ ∂μ) = 2 * mass * variance := by
    have hConst : Integrable (fun _ : E => variance) μ := integrable_const _
    simp only [hPair]
    rw [integral_add hConst (hu₂.const_mul _), integral_const, integral_const_mul]
    change mass * variance + mass * variance = 2 * mass * variance
    ring
  have hRealPairInt : Integrable (fun z : E × E => (f z.1 - f z.2) ^ 2) (μ.prod μ) := by
    refine compact_integrable (hK.prod hK) (ae_mem_product mem_closed_ball_ae mem_closed_ball_ae) ?_
    have h₁ : ContinuousOn (fun z : E × E => f z.1) (K ×ˢ K) :=
      hfC.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have h₂ : ContinuousOn (fun z : E × E => f z.2) (K ×ˢ K) :=
      hfC.comp continuous_snd.continuousOn (fun _ hz => hz.2)
    exact (h₁.sub h₂).pow 2
  have hSegInt := (triple_segment_integrable hEC).integral_prod_left
  have hDom : (∫ z : E × E, (f z.1 - f z.2) ^ 2 ∂(μ.prod μ)) ≤
      4 * ∫ z : E × E, (∫ t, density f (seg z.1 z.2 t) ∂τ) ∂(μ.prod μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hRealPairInt (hSegInt.const_mul 4)
    filter_upwards [ae_mem_product mem_closed_ball_ae mem_closed_ball_ae] with z hz
    exact segment_difference hU hKU hf hz.1 hz.2
  have hCombined : 2 * mass * variance ≤ 4 * (mass * (16 * ∫ x, density f x ∂μ)) := by
    have hAverage := double_average_bound hE hEC (density_nonneg f)
    rw [integral_prod _ hRealPairInt, hVariancePair] at hDom
    exact hDom.trans (mul_le_mul_of_nonneg_left hAverage (by norm_num))
  have hDone : 2 * variance ≤ 64 * ∫ x, density f x ∂μ := by
    apply (mul_le_mul_iff_right₀ mass_positive).mp
    calc
      _ = 2 * mass * variance := by ring
      _ ≤ _ := hCombined
      _ = _ := by ring
  refine ⟨hfI, hu₂, hE, hu0, ?_⟩
  change variance ≤ _
  linarith

theorem the_actual_unit_ball_mean_controls_the_same_scalar_by_its_gradient :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let K := Metric.closedBall (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let V := (μ Set.univ).toReal;
  let derivEnergy := fun (f : E4 → ℝ) (x : E4) =>
    ∑ j : Fin 4, (fderiv ℝ f x (S4StereographicMetric.basis j)) ^ 2;
  0 < V ∧ μ Set.univ < ⊤ ∧
  ∀ U : Set E4, IsOpen U → K ⊆ U → ∀ f : E4 → ℝ,
    ContDiffOn ℝ 1 f U →
    let m : ℝ := (∫ x : E4, f x ∂μ) / V;
    Integrable f μ ∧ Integrable (fun x => (f x - m) ^ 2) μ ∧
    Integrable (derivEnergy f) μ ∧ (∫ x : E4, (f x - m) ∂μ) = 0 ∧
    (∫ x : E4, (f x - m) ^ 2 ∂μ) ≤ 64 * ∫ x : E4, derivEnergy f x ∂μ
:= by
  exact ⟨mass_positive, mass_finite, poincare_on_ball⟩

#eval IO.eprintln "B945:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallScalarMeanSatisfiesSobolevPoincare


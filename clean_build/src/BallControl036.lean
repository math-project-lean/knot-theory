import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

noncomputable section

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace Knot036.Tail

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev halfTime : Set ℝ := Icc 0 (1 / 2)

private abbrev halfVolume : Measure ℝ := (volume : Measure ℝ).restrict halfTime

private instance : IsFiniteMeasure ((volume : Measure ℝ).restrict halfTime) := ⟨by
  rw [Measure.restrict_apply_univ, halfTime, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top⟩

private theorem halfTime_order : (0 : ℝ) ≤ 1 / 2 := by norm_num

private theorem halfVolume_mass : halfVolume.real univ = 1 / 2 := by
  rw [halfVolume, measureReal_restrict_apply_univ, halfTime,
    Real.volume_real_Icc_of_le halfTime_order, sub_zero]

private theorem halfVolume_integral (g : ℝ → ℝ) :
    (∫ t, g t ∂halfVolume) = ∫ t in (0 : ℝ)..(1 / 2), g t := by
  rw [intervalIntegral.integral_of_le halfTime_order]
  exact (setIntegral_congr_set Ioc_ae_eq_Icc).symm

private theorem segment_mem_half {b u v : E4} {r t : ℝ}
    (hu : u ∈ Metric.closedBall b r) (hv : v ∈ Metric.closedBall b r)
    (ht : t ∈ halfTime) :
    AffineMap.lineMap u v t ∈ Metric.closedBall b r := by
  rw [AffineMap.lineMap_apply_module]
  exact (convex_closedBall b r) hu hv (by linarith [ht.2]) ht.1 (by ring)

private theorem integral_sq_bound {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {g : A → ℝ}
    (hg : Integrable g μ) (hg₂ : Integrable (fun a ↦ g a ^ 2) μ)
    (hm : 0 < μ.real univ) :
    (∫ a, g a ∂μ) ^ 2 ≤ μ.real univ * ∫ a, g a ^ 2 ∂μ := by
  let m := μ.real univ
  let I := ∫ a, g a ∂μ
  let J := ∫ a, g a ^ 2 ∂μ
  let c := I / m
  have hc : c * m = I := div_mul_cancel₀ I hm.ne'
  have hvariance :
      (∫ a, (g a - c) ^ 2 ∂μ) = J - (2 * c) * I + m * c ^ 2 := by
    calc
      (∫ a, (g a - c) ^ 2 ∂μ) =
          ∫ a, (g a ^ 2 - (2 * c) * g a) + c ^ 2 ∂μ := by
        congr 1
        funext a
        ring
      _ = J - (2 * c) * I + m * c ^ 2 := by
        have hmul : Integrable (fun a ↦ (2 * c) * g a) μ := hg.const_mul (2 * c)
        have hsub : Integrable (fun a ↦ g a ^ 2 - (2 * c) * g a) μ := hg₂.sub hmul
        rw [integral_add hsub (integrable_const (c ^ 2)), integral_sub hg₂ hmul,
          integral_const_mul, integral_const, smul_eq_mul]
  have hnonneg : 0 ≤ ∫ a, (g a - c) ^ 2 ∂μ :=
    integral_nonneg (fun a ↦ sq_nonneg (g a - c))
  have hmul : m * c ^ 2 = c * I := by
    calc
      m * c ^ 2 = c * (c * m) := by ring
      _ = c * I := by rw [hc]
  have hle : c * I ≤ J := by
    rw [hvariance, hmul] at hnonneg
    linarith only [hnonneg]
  calc
    I ^ 2 = m * (c * I) := by rw [← hc]; ring
    _ ≤ m * J := mul_le_mul_of_nonneg_left hle hm.le

private theorem half_segment_sq {b u v : E4} {r : ℝ} {f : E4 → ℝ}
    (hf : ∀ z ∈ Metric.closedBall b r, ContDiffAt ℝ 1 f z)
    (hdf : ContinuousOn (fderiv ℝ f) (Metric.closedBall b r))
    (hu : u ∈ Metric.closedBall b r) (hv : v ∈ Metric.closedBall b r) :
    (f (AffineMap.lineMap u v (1 / 2 : ℝ)) - f u) ^ 2 ≤
      (1 / 2 : ℝ) * ((2 * r) ^ 2 *
        ∫ t, ‖fderiv ℝ f (AffineMap.lineMap u v t)‖ ^ 2 ∂halfVolume) := by
  let γ : ℝ → E4 := AffineMap.lineMap u v
  let d : ℝ → ℝ := fun t ↦ fderiv ℝ f (γ t) (v - u)
  have hγ : MapsTo γ halfTime (Metric.closedBall b r) :=
    fun _ ht ↦ segment_mem_half hu hv ht
  have hd : ContinuousOn d halfTime :=
    (hdf.comp' AffineMap.lineMap_continuous.continuousOn hγ).clm_apply continuousOn_const
  have hderiv (t : ℝ) (ht : t ∈ halfTime) : HasDerivAt (f ∘ γ) (d t) t := by
    have hγ' : HasDerivAt γ (v - u) t := AffineMap.hasDerivAt_lineMap
    have hf' := (hf (γ t) (hγ ht)).differentiableAt_one.hasFDerivAt
    first
    | exact hf'.comp_hasDerivAt t hγ'
    | exact hf'.comp_hasDerivAt hγ'
  have hFTC : (∫ t, d t ∂halfVolume) = f (γ (1 / 2)) - f u := by
    rw [halfVolume_integral]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (by simpa [halfTime, uIcc_of_le halfTime_order] using ht))
      (hd.intervalIntegrable_of_Icc halfTime_order)
    simpa only [Function.comp_apply, γ, AffineMap.lineMap_apply_zero] using h
  have hdist : ‖v - u‖ ≤ 2 * r := by
    calc
      ‖v - u‖ = dist v u := (dist_eq_norm v u).symm
      _ ≤ dist v b + dist b u := dist_triangle v b u
      _ ≤ 2 * r := by
        rw [dist_comm b u]
        linarith only [Metric.mem_closedBall.mp hu, Metric.mem_closedBall.mp hv]
  have hd₂ : Integrable (fun t ↦ d t ^ 2) halfVolume :=
    (hd.pow 2).integrableOn_compact isCompact_Icc
  have hD : Integrable (fun t ↦ ‖fderiv ℝ f (γ t)‖ ^ 2) halfVolume :=
    ((hdf.comp' AffineMap.lineMap_continuous.continuousOn hγ).norm.pow 2).integrableOn_compact
      isCompact_Icc
  have hcomp : (∫ t, d t ^ 2 ∂halfVolume) ≤
      (2 * r) ^ 2 * ∫ t, ‖fderiv ℝ f (γ t)‖ ^ 2 ∂halfVolume := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hd₂ (hD.const_mul _) measurableSet_Icc ?_
    intro t _
    have hnorm : ‖d t‖ ≤ ‖fderiv ℝ f (γ t)‖ * (2 * r) :=
      (fderiv ℝ f (γ t)).le_opNorm_of_le hdist
    calc
      d t ^ 2 = ‖d t‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ (‖fderiv ℝ f (γ t)‖ * (2 * r)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (2 * r) ^ 2 * ‖fderiv ℝ f (γ t)‖ ^ 2 := by ring
  have h := integral_sq_bound (hd.integrableOn_compact isCompact_Icc) hd₂
    (show 0 < halfVolume.real univ by rw [halfVolume_mass]; norm_num)
  erw [hFTC, halfVolume_mass] at h
  exact h.trans (mul_le_mul_of_nonneg_left hcomp halfTime_order)

private theorem segment_slice_bound {b v : E4} {r t : ℝ} {G : E4 → ℝ}
    (hv : v ∈ Metric.closedBall b r) (ht : t ∈ halfTime)
    (hG : IntegrableOn G (Metric.closedBall b r) volume) (hG₀ : ∀ z, 0 ≤ G z) :
    (∫ u in Metric.closedBall b r, G (AffineMap.lineMap u v t) ∂volume) ≤
      16 * ∫ z in Metric.closedBall b r, G z ∂volume := by
  let B := Metric.closedBall b r
  let d : E4 := t • v
  let S : Set E4 := (1 - t) • B
  let e : E4 ≃ᵐ E4 := (Homeomorph.addRight d).toMeasurableEquiv
  have ht' : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
  have hpos : 0 < 1 - t := by linarith
  have hsub : (fun z : E4 ↦ z + d) '' S ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hz
    simpa only [d, ← AffineMap.lineMap_apply_module] using segment_mem_half hu hv ht
  have htrans : MeasurePreserving (fun z : E4 ↦ z + d) volume volume :=
    measurePreserving_add_right volume d
  have hscale : ((1 - t) ^ 4)⁻¹ ≤ (16 : ℝ) := by
    rw [← one_div]
    apply (div_le_iff₀ (pow_pos hpos 4)).2
    have hpow := pow_le_pow_left₀ halfTime_order ht' 4
    norm_num at hpow
    linarith only [hpow]
  calc
    (∫ u in B, G (AffineMap.lineMap u v t) ∂volume) =
        ((1 - t) ^ 4)⁻¹ * ∫ z in S, G (z + d) ∂volume := by
      simpa only [S, d, AffineMap.lineMap_apply_module, finrank_euclideanSpace_fin, smul_eq_mul]
        using (Measure.setIntegral_comp_smul_of_pos (volume : Measure E4)
          (fun z ↦ G (z + d)) B hpos)
    _ = ((1 - t) ^ 4)⁻¹ * ∫ z in (fun y : E4 ↦ y + d) '' S, G z ∂volume := by
      rw [htrans.setIntegral_image_emb e.measurableEmbedding G S]
    _ ≤ ((1 - t) ^ 4)⁻¹ * ∫ z in B, G z ∂volume := by
      have hle := setIntegral_mono_set hG (Filter.Eventually.of_forall hG₀)
        (Filter.Eventually.of_forall hsub)
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (pow_nonneg hpos.le _))
    _ ≤ 16 * ∫ z in B, G z ∂volume :=
      mul_le_mul_of_nonneg_right hscale (integral_nonneg hG₀)

/-- The square oscillation on a four-dimensional closed ball is controlled by the
square integral of the derivative. The witness for the constant is 64 times the
square of the radius. -/
theorem exists_closedBall_l2_poincare (b : EuclideanSpace ℝ (Fin 4)) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : EuclideanSpace ℝ (Fin 4) → ℝ,
      (∀ z ∈ Metric.closedBall b r, ContDiffAt ℝ 1 f z) →
      ∃ c : ℝ,
        (∫ z in Metric.closedBall b r, |f z - c| ^ 2 ∂volume) ≤
          K * ∫ z in Metric.closedBall b r, ‖fderiv ℝ f z‖ ^ 2 ∂volume := by
  let B := Metric.closedBall b r
  let μ := (volume : Measure E4).restrict B
  let V := μ.real univ
  have hB : IsCompact B := isCompact_closedBall b r
  have hBm : MeasurableSet B := hB.measurableSet
  have hBfinite : (volume : Measure E4) B ≠ ∞ := hB.measure_ne_top
  letI : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact hBfinite.lt_top⟩
  have hV : 0 < V := by
    dsimp only [V, μ]
    rw [measureReal_restrict_apply_univ, measureReal_def]
    have hball : 0 < (volume : Measure E4) (Metric.ball b r) :=
      Metric.isOpen_ball.measure_pos volume ⟨b, Metric.mem_ball_self hr⟩
    exact ENNReal.toReal_pos (hball.trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
      hBfinite
  refine ⟨16 * (2 * r) ^ 2, by positivity, ?_⟩
  intro f hf
  let G : E4 → ℝ := fun z ↦ ‖fderiv ℝ f z‖ ^ 2
  let D := ∫ z, G z ∂μ
  let L : E4 → E4 → ℝ := fun u v ↦
    ∫ t, G (AffineMap.lineMap u v t) ∂halfVolume
  let Q : E4 → E4 → ℝ := fun u v ↦ (f u - f v) ^ 2
  have hfcont : ContinuousOn f B :=
    fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt
  have hdf : ContinuousOn (fderiv ℝ f) B :=
    fun z hz ↦ ((hf z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  have hGc : ContinuousOn G B := hdf.norm.pow 2
  have hGi : Integrable G μ := hGc.integrableOn_compact hB
  have hG₀ (z : E4) : 0 ≤ G z := sq_nonneg _
  have hfi : Integrable f μ := hfcont.integrableOn_compact hB
  have hProd :
      Integrable (fun p : (E4 × E4) × ℝ ↦ G (AffineMap.lineMap p.1.1 p.1.2 p.2))
        ((μ.prod μ).prod halfVolume) := by
    dsimp only [μ, halfVolume]
    rw [Measure.prod_restrict, Measure.prod_restrict]
    refine ContinuousOn.integrableOn_compact ((hB.prod hB).prod isCompact_Icc) ?_
    apply hGc.comp'
    · rw [show (fun p : (E4 × E4) × ℝ ↦ AffineMap.lineMap p.1.1 p.1.2 p.2) =
          (fun p ↦ (1 - p.2) • p.1.1 + p.2 • p.1.2) by
        funext p
        exact AffineMap.lineMap_apply_module _ _ _]
      fun_prop
    · exact fun p hp ↦ segment_mem_half hp.1.1 hp.1.2 hp.2
  have hL : Integrable (Function.uncurry L) (μ.prod μ) := hProd.integral_prod_left
  have hLswap : Integrable (Function.uncurry fun u v ↦ L v u) (μ.prod μ) := hL.swap
  have hQ : Integrable (Function.uncurry Q) (μ.prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    refine ContinuousOn.integrableOn_compact (hB.prod hB) ?_
    exact ((hfcont.comp' continuous_fst.continuousOn (fun _ hp ↦ hp.1)).sub
      (hfcont.comp' continuous_snd.continuousOn (fun _ hp ↦ hp.2))).pow 2

  -- For a fixed endpoint, integrate in the other endpoint where the Jacobian
  -- of the segment parametrization is bounded away from zero.
  have hLsec (v : E4) (hv : v ∈ B) : (∫ u, L u v ∂μ) ≤ 8 * D := by
    have hsec : Integrable (Function.uncurry fun u t ↦ G (AffineMap.lineMap u v t))
        (μ.prod halfVolume) := by
      dsimp only [μ, halfVolume]
      rw [Measure.prod_restrict]
      refine ContinuousOn.integrableOn_compact (hB.prod isCompact_Icc) ?_
      apply hGc.comp'
      · rw [show (fun p : E4 × ℝ ↦ AffineMap.lineMap p.1 v p.2) =
            (fun p ↦ (1 - p.2) • p.1 + p.2 • v) by
          funext p
          exact AffineMap.lineMap_apply_module _ _ _]
        fun_prop
      · exact fun p hp ↦ segment_mem_half hp.1 hv hp.2
    calc
      (∫ u, L u v ∂μ) = ∫ t, (∫ u, G (AffineMap.lineMap u v t) ∂μ) ∂halfVolume :=
        integral_integral_swap hsec
      _ ≤ ∫ _ : ℝ, 16 * D ∂halfVolume := by
        refine setIntegral_mono_on hsec.integral_prod_right (integrable_const _)
          measurableSet_Icc ?_
        exact fun t ht ↦ segment_slice_bound hv ht hGi hG₀
      _ = 8 * D := by rw [integral_const, halfVolume_mass, smul_eq_mul]; ring
  let J := ∫ v, (∫ u, L u v ∂μ) ∂μ
  have hJ : J ≤ V * (8 * D) := by
    calc
      J ≤ ∫ _ : E4, 8 * D ∂μ :=
        setIntegral_mono_on hL.integral_prod_right (integrable_const _) hBm hLsec
      _ = V * (8 * D) := by rw [integral_const, smul_eq_mul]

  -- Split each segment at its midpoint and apply the half-segment estimate twice.
  have hpoint (u v : E4) (hu : u ∈ B) (hv : v ∈ B) :
      Q u v ≤ (2 * r) ^ 2 * (L u v + L v u) := by
    have hmid : AffineMap.lineMap v u (1 / 2 : ℝ) = AffineMap.lineMap u v (1 / 2 : ℝ) := by
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, add_comm]
    have h₁ := half_segment_sq hf hdf hu hv
    have h₂ := half_segment_sq hf hdf hv hu
    rw [hmid] at h₂
    let m := f (AffineMap.lineMap u v (1 / 2 : ℝ))
    change (m - f u) ^ 2 ≤ (1 / 2 : ℝ) * ((2 * r)^2 * L u v) at h₁
    change (m - f v) ^ 2 ≤ (1 / 2 : ℝ) * ((2 * r)^2 * L v u) at h₂
    calc
      Q u v ≤ 2 * ((m - f u) ^ 2 + (m - f v) ^ 2) := by
        change (f u - f v)^2 ≤ _
        nlinarith only [sq_nonneg ((m - f u) + (m - f v))]
      _ ≤ (2 * r) ^ 2 * (L u v + L v u) := by
        nlinarith only [h₁, h₂]
  have hLfirst : Integrable (fun u ↦ ∫ v, L u v ∂μ) μ := hL.integral_prod_left
  have hLsecond : Integrable (fun u ↦ ∫ v, L v u ∂μ) μ := hLswap.integral_prod_left
  have hsumInt :
      Integrable (fun u ↦ (2 * r) ^ 2 *
        ((∫ v, L u v ∂μ) + ∫ v, L v u ∂μ)) μ :=
    (hLfirst.add hLsecond).const_mul _
  have hsum :
      (∫ u, (∫ v, Q u v ∂μ) ∂μ) ≤ (2 * r) ^ 2 * (J + J) := by
    calc
      (∫ u, (∫ v, Q u v ∂μ) ∂μ) ≤
          ∫ u, (2 * r) ^ 2 * ((∫ v, L u v ∂μ) + ∫ v, L v u ∂μ) ∂μ := by
        refine integral_mono_ae hQ.integral_prod_left hsumInt ?_
        filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hBm,
          hQ.prod_right_ae, hL.prod_right_ae, hLswap.prod_right_ae] with u hu hqu hlu hl'u
        change Integrable (fun v ↦ L u v) μ at hlu
        change Integrable (fun v ↦ L v u) μ at hl'u
        rw [← integral_add hlu hl'u, ← integral_const_mul]
        exact setIntegral_mono_on hqu ((hlu.add hl'u).const_mul _) hBm
          (fun v hv ↦ hpoint u v hu hv)
      _ = (2 * r) ^ 2 * (J + J) := by
        rw [integral_const_mul, integral_add hLfirst hLsecond, integral_integral_swap hL]

  -- The mean is a permissible constant by the square-integral inequality.
  let I := ∫ v, f v ∂μ
  let c := I / V
  have hc : c * V = I := div_mul_cancel₀ I hV.ne'
  have hmean (u : E4) : (∫ v, f u - f v ∂μ) = V * (f u - c) := by
    rw [integral_sub (integrable_const (f u)) hfi, integral_const, smul_eq_mul]
    change V * f u - I = _
    rw [← hc]
    ring
  have hmeanPoint (u : E4) : V * (f u - c) ^ 2 ≤ ∫ v, Q u v ∂μ := by
    have hqi : Integrable (fun v ↦ (f u - f v) ^ 2) μ :=
      ((continuousOn_const.sub hfcont).pow 2).integrableOn_compact hB
    have hlin : Integrable (fun v ↦ f u - f v) μ := (integrable_const (f u)).sub hfi
    have hj := integral_sq_bound hlin hqi hV
    rw [hmean] at hj
    apply (mul_le_mul_iff_right₀ hV).mp
    calc
      V * (V * (f u - c) ^ 2) = (V * (f u - c)) ^ 2 := by ring
      _ ≤ V * (∫ v, Q u v ∂μ) := hj
  have hosc : Integrable (fun u ↦ (f u - c) ^ 2) μ :=
    ((hfcont.sub continuousOn_const).pow 2).integrableOn_compact hB
  have hmeanInt : V * (∫ u, (f u - c) ^ 2 ∂μ) ≤ ∫ u, (∫ v, Q u v ∂μ) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hosc.const_mul V) hQ.integral_prod_left hmeanPoint
  refine ⟨c, ?_⟩
  simp only [sq_abs]
  change (∫ u, (f u - c) ^ 2 ∂μ) ≤ (16 * (2 * r) ^ 2) * D
  apply (mul_le_mul_iff_right₀ hV).mp
  calc
    V * (∫ u, (f u - c) ^ 2 ∂μ) ≤ (2 * r) ^ 2 * (J + J) := hmeanInt.trans hsum
    _ ≤ (2 * r) ^ 2 * (V * (8 * D) + V * (8 * D)) :=
      mul_le_mul_of_nonneg_left (add_le_add hJ hJ) (sq_nonneg _)
    _ = V * ((16 * (2 * r) ^ 2) * D) := by ring

#print axioms exists_closedBall_l2_poincare

end Knot036.Tail

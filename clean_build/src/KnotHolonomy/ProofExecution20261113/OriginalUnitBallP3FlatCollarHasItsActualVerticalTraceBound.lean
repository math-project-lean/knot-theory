import KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter Set Function
open scoped BigOperators ENNReal NNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FlatCollarHasItsActualVerticalTraceBound

universe u

private abbrev X := S4StereographicMetric.E4

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

private abbrev vertical (F : X → V) (e x : X) (t : ℝ) : V :=
  fderiv ℝ F (x + t • e) e

private abbrev difference (F : X → V) (e x : X) (r : ℝ) : V :=
  F (x + r • e) - F x

private abbrev radial (F : X → V) (e x : X) (r : ℝ) : ℝ :=
  ‖difference F e x r‖ ^ 3 / r ^ 3

private abbrev primitive (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in 0..r, t * g t

private theorem vertical_continuous {F : X → V} (hF : ContDiff ℝ 1 F) (e : X) :
    Continuous (fun z : X × ℝ => vertical F e z.1 z.2) := by
  exact ((hF.continuous_fderiv (by norm_num)).comp
    (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply continuous_const

private theorem scalar_speed_continuous {F : X → V} (hF : ContDiff ℝ 1 F) (e x : X) :
    Continuous (fun t : ℝ => ‖vertical F e x t‖) :=
  ((vertical_continuous hF e).comp (continuous_const.prodMk continuous_id)).norm

private theorem radial_measurable {F : X → V} (hF : ContDiff ℝ 1 F) (e : X) :
    Measurable (fun z : X × ℝ => radial F e z.1 z.2) := by
  have hΔ : Continuous (fun z : X × ℝ => difference F e z.1 z.2) :=
    (hF.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))).sub
      (hF.continuous.comp continuous_fst)
  exact (hΔ.norm.pow 3).measurable.div ((continuous_snd.pow 3).measurable)

private theorem difference_norm_le [CompleteSpace V] {F : X → V} (hF : ContDiff ℝ 1 F)
    (e x : X) {r : ℝ} (hr : 0 ≤ r) :
    ‖difference F e x r‖ ≤ ∫ t in 0..r, ‖vertical F e x t‖ := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => F (x + s • e)) (vertical F e x t) t := by
    let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight e
    have hp := (L.hasFDerivAt (x := t)).const_add x
    have h := ((hF.differentiable (by norm_num) (x + L t)).hasFDerivAt).comp t hp
    simpa only [L, vertical, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
      using h.hasDerivAt
  have hc : Continuous (vertical F e x) :=
    (vertical_continuous hF e).comp (continuous_const.prodMk continuous_id)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable 0 r)
  have hdif : (∫ t in 0..r, vertical F e x t) = difference F e x r := by
    simpa only [zero_smul, add_zero] using hFTC
  rw [← hdif]
  exact intervalIntegral.norm_integral_le_integral_norm hr

private theorem scalar_weighted_cubic (a : ℝ → ℝ) (ha : Continuous a) (ha0 : ∀ t, 0 ≤ a t)
    {r : ℝ} (hr : 0 < r) :
    (∫ t in 0..r, a t) ^ 3 ≤ 4 * r * primitive (fun t => a t ^ 3) r := by
  let I := Ioc (0 : ℝ) r
  let μ : Measure ℝ := volume.restrict I
  let f (t : ℝ) := t ^ (-(1 / 3) : ℝ)
  let g (t : ℝ) := t ^ (1 / 3 : ℝ) * a t
  have hμ : ∀ᵐ t ∂μ, t ∈ I := ae_restrict_mem measurableSet_Ioc
  have hfpos : ∀ᵐ t ∂μ, 0 ≤ f t := by
    filter_upwards [hμ] with t ht
    exact Real.rpow_nonneg ht.1.le _
  have hgpos : ∀ᵐ t ∂μ, 0 ≤ g t := by
    filter_upwards [hμ] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (ha0 t)
  have hfPow : (fun t => f t ^ (3 / 2 : ℝ)) =ᵐ[μ] fun t => t ^ (-(1 / 2) : ℝ) := by
    filter_upwards [hμ] with t ht
    change (t ^ (-(1 / 3) : ℝ)) ^ (3 / 2 : ℝ) = _
    rw [← Real.rpow_mul ht.1.le]
    norm_num
  have hgPow : (fun t => g t ^ (3 : ℝ)) =ᵐ[μ] fun t => t * a t ^ 3 := by
    filter_upwards [hμ] with t ht
    change (t ^ (1 / 3 : ℝ) * a t) ^ (3 : ℝ) = _
    rw [Real.mul_rpow (Real.rpow_nonneg ht.1.le _) (ha0 t), ← Real.rpow_mul ht.1.le,
      show a t ^ (3 : ℝ) = a t ^ (3 : ℕ) from Real.rpow_natCast _ 3]
    norm_num
  have hfInt : Integrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) μ :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) (by norm_num : -1 < -(1 / 2 : ℝ))).1
  have hgInt : Integrable (fun t => t * a t ^ 3) μ :=
    (continuous_id.mul (ha.pow 3)).intervalIntegrable 0 r |>.1
  have hfMeas : Measurable f := by unfold f; fun_prop
  have hgMeas : Measurable g := by unfold g; fun_prop
  have hfLp : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
    apply (integrable_norm_rpow_iff hfMeas.aestronglyMeasurable (by norm_num) (by simp)).mp
    rw [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3 / 2 : ℝ))]
    apply hfInt.congr
    filter_upwards [hfPow, hfpos] with t h₁ h₂
    rw [Real.norm_of_nonneg h₂, h₁]
  have hgLp : MemLp g (ENNReal.ofReal (3 : ℝ)) μ := by
    apply (integrable_norm_rpow_iff hgMeas.aestronglyMeasurable (by norm_num) (by simp)).mp
    rw [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3 : ℝ))]
    apply hgInt.congr
    filter_upwards [hgPow, hgpos] with t h₁ h₂
    rw [Real.norm_of_nonneg h₂, h₁]
  have hfg : (fun t => f t * g t) =ᵐ[μ] a := by
    filter_upwards [hμ] with t ht
    change t ^ (-(1 / 3) : ℝ) * (t ^ (1 / 3 : ℝ) * a t) = a t
    rw [← mul_assoc, ← Real.rpow_add ht.1]
    norm_num
  have hConj : (3 / 2 : ℝ).HolderConjugate 3 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num : 1 < (3 / 2 : ℝ))).mpr (by norm_num)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hConj hfpos hgpos hfLp hgLp
  rw [integral_congr_ae hfg, integral_congr_ae hfPow, integral_congr_ae hgPow] at hh
  have hfVal : (∫ t : ℝ, t ^ (-(1 / 2) : ℝ) ∂μ) = 2 * Real.sqrt r := by
    rw [← intervalIntegral.integral_of_le hr.le]
    rw [integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
    norm_num [Real.sqrt_eq_rpow, Real.zero_rpow]
    ring
  rw [hfVal] at hh
  have hgVal : (∫ t : ℝ, t * a t ^ 3 ∂μ) = primitive (fun t => a t ^ 3) r :=
    (intervalIntegral.integral_of_le hr.le).symm
  rw [hgVal] at hh
  rw [← intervalIntegral.integral_of_le hr.le] at hh
  let c := 2 * Real.sqrt r
  let G := primitive (fun t => a t ^ 3) r
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg hr.le fun t ht =>
    mul_nonneg ht.1 (pow_nonneg (ha0 t) _)
  have h0 : 0 ≤ ∫ t in 0..r, a t := intervalIntegral.integral_nonneg_of_forall hr.le ha0
  have hCube :
      (∫ t in 0..r, a t) ^ 3 ≤ (c ^ (1 / (3 / 2) : ℝ) * G ^ (1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ h0 hh 3
  rw [mul_pow, ← Real.rpow_mul_natCast hc, ← Real.rpow_mul_natCast hG] at hCube
  have hSquare : c ^ (2 : ℕ) = 4 * r := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt hr.le]
    norm_num
  norm_num at hCube
  rw [hSquare] at hCube
  exact hCube

private theorem difference_cubic [CompleteSpace V] {F : X → V} (hF : ContDiff ℝ 1 F)
    (e x : X) {r : ℝ} (hr : 0 < r) :
    ‖difference F e x r‖ ^ 3 ≤ 4 * r * primitive (fun t => ‖vertical F e x t‖ ^ 3) r := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (difference_norm_le hF e x hr.le) 3).trans
    (scalar_weighted_cubic _ (scalar_speed_continuous hF e x) (fun _ => norm_nonneg _) hr)


private theorem primitive_bounds {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ C)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ primitive g r ∧ primitive g r ≤ C * r ^ 2 := by
  constructor
  · exact intervalIntegral.integral_nonneg hr.1 fun t ht => mul_nonneg ht.1 (hg0 t)
  · calc
      _ ≤ ∫ _ in 0..r, C * r := by
        apply intervalIntegral.integral_mono_on hr.1
          ((continuous_id.mul hg).intervalIntegrable _ _) intervalIntegrable_const
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hr.2⟩
        calc
          t * g t ≤ t * C := mul_le_mul_of_nonneg_left (hBound t ht') ht.1
          _ ≤ C * r := by rw [mul_comm t C]; exact mul_le_mul_of_nonneg_left ht.2 hC
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

private abbrev radialMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

local instance radialMeasure_finite : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioo]⟩

private theorem primitive_kernel {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ C) :
    Integrable (fun r => primitive g r / r ^ 2) radialMeasure ∧
      (∫ r, primitive g r / r ^ 2 ∂radialMeasure) ≤ ∫ t in 0..1, g t := by
  let w (r : ℝ) := primitive g r / r
  let A (r : ℝ) := primitive g r / r ^ 2
  have hG : Continuous (primitive g) :=
    intervalIntegral.continuous_primitive (continuous_id.mul hg).intervalIntegrable 0
  have hAe : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hA : Integrable A radialMeasure := by
    refine Integrable.of_bound (hG.measurable.div ((continuous_id.pow 2).measurable)).aestronglyMeasurable C ?_
    filter_upwards [hAe] with r hr
    have hG := primitive_bounds hg hg0 hC hBound ⟨hr.1.le, hr.2.le⟩
    change ‖primitive g r / r ^ 2‖ ≤ C
    rw [Real.norm_of_nonneg (div_nonneg hG.1 (sq_nonneg _))]
    exact (div_le_iff₀ (pow_pos hr.1 _)).2 hG.2
  have hOn (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ w r ∧ w r ≤ C * r := by
    by_cases hr0 : r = 0
    · subst r
      simp [w]
    have hr' : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    have hG := primitive_bounds hg hg0 hC hBound hr
    refine ⟨div_nonneg hG.1 hr.1, (div_le_iff₀ hr').2 ?_⟩
    convert hG.2 using 1
    ring
  have hW0 : w 0 = 0 := by simp [w]
  have hW : ContinuousOn w (Icc (0 : ℝ) 1) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst r
      change Tendsto w (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 (w 0))
      rw [hW0]
      have hMem : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, t ∈ Icc (0 : ℝ) 1 := self_mem_nhdsWithin
      refine squeeze_zero' (hMem.mono (fun t ht => (hOn t ht).1))
        (hMem.mono (fun t ht => (hOn t ht).2)) ?_
      have hlim : ContinuousWithinAt (fun t : ℝ => C * t) (Icc 0 1) 0 :=
        (continuous_const.mul continuous_id).continuousWithinAt
      simpa only [ContinuousWithinAt, mul_zero] using hlim
    · exact (hG.continuousAt.div continuousAt_id hr0).continuousWithinAt
  have hD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt w (g r - A r) r := by
    have hcont := continuous_id.mul hg
    have hgD : HasDerivAt (primitive g) (r * g r) r :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    apply (hgD.div (hasDerivAt_id r) hr.1.ne').congr_deriv
    change ((r * g r) * r - primitive g r * 1) / r ^ 2 =
      g r - primitive g r / r ^ 2
    field_simp [hr.1.ne']
  have hIntA : IntervalIntegrable A volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hA
  have hIntg : IntervalIntegrable g volume (0 : ℝ) 1 := hg.intervalIntegrable _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hW hD (hIntg.sub hIntA)
  rw [intervalIntegral.integral_sub hIntg hIntA, hW0, sub_zero] at hh
  have hW1 : 0 ≤ w 1 := (hOn 1 ⟨by norm_num, le_rfl⟩).1
  refine ⟨hA, ?_⟩
  change (∫ r in Ioo (0 : ℝ) 1, A r) ≤ _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  linarith only [hh, hW1]

private theorem radial_kernel_le [CompleteSpace V] {F : X → V} (hF : ContDiff ℝ 1 F) (e x : X)
    {r : ℝ} (hr : 0 < r) :
    radial F e x r ≤ 4 * (primitive (fun t => ‖vertical F e x t‖ ^ 3) r / r ^ 2) := by
  calc
    _ ≤ 4 * r * primitive (fun t => ‖vertical F e x t‖ ^ 3) r / r ^ 3 :=
      div_le_div_of_nonneg_right (difference_cubic hF e x hr) (by positivity)
    _ = _ := by
      generalize primitive (fun t => ‖vertical F e x t‖ ^ 3) r = z
      field_simp [hr.ne']

private theorem scalar_radial_control {f g : ℝ → ℝ} (hf : Measurable f) (hg : Continuous g)
    (hg0 : ∀ t, 0 ≤ g t) (hf0 : ∀ r, 0 < r → 0 ≤ f r)
    (hKernel : ∀ r, 0 < r → f r ≤ 4 * (primitive g r / r ^ 2)) :
    Integrable f radialMeasure ∧
      (∫ r, f r ∂radialMeasure) ≤ 4 * (∫ t in (0 : ℝ)..1, g t ∂volume) := by
  have hCompact : IsCompact (g '' Icc (0 : ℝ) 1) := isCompact_Icc.image hg
  obtain ⟨C, hC⟩ := hCompact.bddAbove
  have hBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g t ≤ C := hC (mem_image_of_mem g ht)
  have hC0 : 0 ≤ C := (hg0 0).trans (hBound 0 ⟨le_rfl, by norm_num⟩)
  obtain ⟨hIntG, hIntBound⟩ := primitive_kernel hg hg0 hC0 hBound
  have hInt4 : Integrable (fun r => 4 * (primitive g r / r ^ 2)) radialMeasure :=
    hIntG.const_mul 4
  have hAe : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hDom : ∀ᵐ r ∂radialMeasure, ‖f r‖ ≤ 4 * (primitive g r / r ^ 2) := by
    filter_upwards [hAe] with r hr
    rw [Real.norm_of_nonneg (hf0 r hr.1)]
    exact hKernel r hr.1
  have hIntR : Integrable f radialMeasure := hInt4.mono' hf.aestronglyMeasurable hDom
  have hI : (∫ r, f r ∂radialMeasure) ≤
      ∫ r, 4 * (primitive g r / r ^ 2) ∂radialMeasure := by
    apply integral_mono_ae hIntR hInt4
    filter_upwards [hAe] with r hr
    exact hKernel r hr.1
  rw [integral_const_mul] at hI
  exact ⟨hIntR, hI.trans (mul_le_mul_of_nonneg_left hIntBound (by norm_num))⟩

private theorem radial_control [CompleteSpace V] {F : X → V} (hF : ContDiff ℝ 1 F) (e x : X) :
    Integrable (radial F e x) radialMeasure ∧
      (∫ r, radial F e x r ∂radialMeasure) ≤
        4 * (∫ t in (0 : ℝ)..1, ‖vertical F e x t‖ ^ 3 ∂volume) := by
  let g (t : ℝ) : ℝ := ‖vertical F e x t‖ ^ 3
  have hg : Continuous g := (scalar_speed_continuous hF e x).pow 3
  have hg0 (t : ℝ) : 0 ≤ g t := pow_nonneg (norm_nonneg (vertical F e x t)) 3
  have hf0 (r : ℝ) (hr : 0 < r) : 0 ≤ radial F e x r :=
    div_nonneg (pow_nonneg (norm_nonneg (difference F e x r)) 3) (pow_nonneg hr.le 3)
  have hΔ : Continuous (difference F e x) :=
    (hF.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const
  have hm : Measurable (radial F e x) :=
    (hΔ.norm.pow 3).measurable.div ((continuous_id.pow 3).measurable)
  have hle (r : ℝ) (hr : 0 < r) : radial F e x r ≤ 4 * (primitive g r / r ^ 2) :=
    radial_kernel_le hF e x hr
  exact scalar_radial_control (f := radial F e x) (g := g) hm hg hg0 hf0 hle

private theorem product_radial_control [CompleteSpace V] {F : X → V} (hF : ContDiff ℝ 1 F) (e : X)
    (m : Measure X) (K : Set X) (hK : IsCompact K) (hmK : m K < ∞) :
    Integrable (fun z : X × ℝ => radial F e z.1 z.2) ((m.restrict K).prod radialMeasure) ∧
      (∫ x in K, ∫ r in Ioo (0 : ℝ) 1, radial F e x r ∂volume ∂m) ≤
        4 * (∫ x in K, ∫ t in 0..1, ‖vertical F e x t‖ ^ 3 ∂volume ∂m) := by
  let mK := m.restrict K
  let _ : IsFiniteMeasure mK := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let g (z : X × ℝ) : ℝ := ‖vertical F e z.1 z.2‖ ^ 3
  have hg : Continuous g := (vertical_continuous hF e).norm.pow 3
  obtain ⟨D, hD⟩ := ((hK.prod isCompact_Icc).image hg :
    IsCompact (g '' (K ×ˢ Icc (0 : ℝ) 1))).bddAbove
  let C := max D 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hBound (x : X) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g (x,t) ≤ C := (hD (mem_image_of_mem g ⟨hx, ht⟩)).trans (le_max_left _ _)
  have hAe : ∀ᵐ z ∂mK.prod radialMeasure, z ∈ K ×ˢ Ioo (0 : ℝ) 1 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hK.isClosed.measurableSet.prod measurableSet_Ioo)).2
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ⟨hx, ht⟩
  have hG : Integrable g (mK.prod radialMeasure) := by
    refine Integrable.of_bound hg.measurable.aestronglyMeasurable C ?_
    filter_upwards [hAe] with z hz
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg (vertical F e z.1 z.2)) _)]
    exact hBound z.1 hz.1 z.2 ⟨hz.2.1.le, hz.2.2.le⟩
  have hR : Integrable (fun z : X × ℝ => radial F e z.1 z.2) (mK.prod radialMeasure) := by
    refine Integrable.of_bound (radial_measurable hF e).aestronglyMeasurable (4 * C) ?_
    filter_upwards [hAe] with z hz
    have hc := primitive_bounds ((scalar_speed_continuous hF e z.1).pow 3)
      (fun _ => pow_nonneg (norm_nonneg _) _) hC0 (hBound z.1 hz.1) ⟨hz.2.1.le, hz.2.2.le⟩
    have h0 : 0 ≤ radial F e z.1 z.2 :=
      div_nonneg (pow_nonneg (norm_nonneg _) 3) (pow_nonneg hz.2.1.le 3)
    rw [Real.norm_of_nonneg h0]
    exact (radial_kernel_le hF e z.1 hz.2.1).trans
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hz.2.1 _)).2 hc.2) (by norm_num))
  have hgInterval (x : X) :
      (∫ t in 0..1, ‖vertical F e x t‖ ^ 3 ∂volume) = ∫ t, g (x,t) ∂radialMeasure := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  refine ⟨hR, ?_⟩
  change (∫ x, ∫ r, radial F e x r ∂radialMeasure ∂mK) ≤
    4 * (∫ x, ∫ t in 0..1, ‖vertical F e x t‖ ^ 3 ∂volume ∂mK)
  simp only [hgInterval]
  rw [← integral_const_mul]
  exact integral_mono hR.integral_prod_left (hG.integral_prod_left.const_mul 4)
    (fun x => by simpa only [← hgInterval x] using (radial_control hF e x).2)


theorem the_same_unit_ball_p3_flat_collar_has_its_actual_vertical_trace_bound :
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    ∀ (F : E4 → V) (e : E4),
    ContDiff ℝ 1 F →
    let vertical := fun (x : E4) (t : ℝ) => fderiv ℝ F (x + t • e) e
    let boundaryDiff := fun (x : E4) (r : ℝ) => F (x + r • e) - F x
    let radial := fun (x : E4) (r : ℝ) => ‖boundaryDiff x r‖ ^ 3 / r ^ 3
    (∀ (x : E4) (r : ℝ), r ∈ Set.Ioc 0 1 →
      ‖boundaryDiff x r‖ ^ 3 ≤ 4 * r * (∫ t in 0..r, t * ‖vertical x t‖ ^ 3)) ∧
    (∀ x : E4, IntegrableOn (radial x) (Set.Ioo 0 1) ∧
      (∫ r in Set.Ioo 0 1, radial x r) ≤ 4 * (∫ t in 0..1, ‖vertical x t‖ ^ 3)) ∧
    ∀ (m : Measure E4) (K : Set E4),
      IsCompact K → m K < ∞ →
      Integrable (fun xr : E4 × ℝ => radial xr.1 xr.2)
        ((m.restrict K).prod ((volume : Measure ℝ).restrict (Set.Ioo 0 1))) ∧
      (∫ x in K, ∫ r in Set.Ioo 0 1, radial x r ∂volume ∂m) ≤
        4 * (∫ x in K, ∫ t in 0..1, ‖vertical x t‖ ^ 3 ∂volume ∂m) := by
  intro V _ _ _
  dsimp only
  intro F e hF
  refine ⟨?_, radial_control hF e, product_radial_control hF e⟩
  intro x r hr
  exact difference_cubic hF e x hr.1

#print axioms the_same_unit_ball_p3_flat_collar_has_its_actual_vertical_trace_bound

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FlatCollarHasItsActualVerticalTraceBound


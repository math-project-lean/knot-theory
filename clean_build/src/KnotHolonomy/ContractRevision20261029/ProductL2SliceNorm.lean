import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Scalar slice norms for the literal product measure. This analytic
helper will be applied to the already supplied SAME original end fields.
It distinguishes the mixed L1(L2) norm from scalar spacetime L1. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory Filter
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261029.ProductL2SliceNorm
variable {X T Y : Type*} [MeasurableSpace X] [MeasurableSpace T]
  [NormedAddCommGroup Y] (mu : Measure X) (eta : Measure T)
  [SFinite mu] [SFinite eta]

def productSliceL2Norm (f : X × T → Y) (t : T) : ℝ :=
  Real.sqrt (∫ x, ‖f (x,t)‖^2 ∂mu)

theorem productSliceL2Norm_nonneg (f : X × T → Y) (t : T) :
    0 ≤ productSliceL2Norm mu f t := Real.sqrt_nonneg _

theorem productSliceL2Norm_sq (f : X × T → Y) (t : T) :
    (productSliceL2Norm mu f t)^2 = ∫ x, ‖f (x,t)‖^2 ∂mu :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem productSliceL2Norm_aestronglyMeasurable
    {f : X × T → Y} (hf : AEStronglyMeasurable f (mu.prod eta)) :
    AEStronglyMeasurable (productSliceL2Norm mu f) eta := by
  have hm := ((hf.norm.pow 2).prod_swap).integral_prod_right'
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hm

theorem productSliceL2Norm_memLp_two
    {f : X × T → Y} (hf : MemLp f 2 (mu.prod eta)) :
    MemLp (productSliceL2Norm mu f) 2 eta := by
  apply (memLp_two_iff_integrable_sq
    (productSliceL2Norm_aestronglyMeasurable mu eta hf.aestronglyMeasurable)).mpr
  have h := (hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).integral_prod_right
  simpa only [productSliceL2Norm_sq] using h

theorem productSliceL2Norm_eLpNorm_two
    {f : X × T → Y} (hf : MemLp f 2 (mu.prod eta)) :
    eLpNorm (productSliceL2Norm mu f) 2 eta = eLpNorm f 2 (mu.prod eta) := by
  rw [(productSliceL2Norm_memLp_two mu eta hf).eLpNorm_eq_integral_rpow_norm
    (by norm_num) (by norm_num),hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,
    Real.norm_of_nonneg (productSliceL2Norm_nonneg mu f _),productSliceL2Norm_sq]
  rw [← integral_prod_symm _ (hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))]

/-- The scalar displayed by the square-root formula is the actual L2
norm on almost every slice, including its original measure. -/
theorem productSliceL2Norm_eq_lpNorm_ae
    {f : X × T → Y} (hf : MemLp f 2 (mu.prod eta)) :
    ∀ᵐ t ∂eta, productSliceL2Norm mu f t = (eLpNorm (fun x => f (x,t)) 2 mu).toReal := by
  have hs := hf.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  filter_upwards [hf.aestronglyMeasurable.prodMk_right,hs.prod_left_ae] with t hm hi
  have hft := (memLp_two_iff_integrable_sq_norm hm).mpr hi
  rw [hft.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _)]
  simpa only [productSliceL2Norm,one_div] using
    Real.sqrt_eq_rpow (∫ x, ‖f (x,t)‖^2 ∂mu)

/-- Restricting the time variable to a set of finite measure supplies a
true mixed-norm estimate, with its exact square-root time measure. -/
theorem productSliceL2Norm_L1_bound_of_support
    {f : X × T → Y} (hf : MemLp f 2 (mu.prod eta))
    (U : Set T) (hU : MeasurableSet U)
    (hzero : ∀ᵐ t ∂eta, t ∉ U → ∀ x, f (x,t) = 0) :
    eLpNorm (productSliceL2Norm mu f) 1 eta ≤
      eLpNorm f 2 (mu.prod eta) * (eta U)^((1 : ℝ)/2) := by
  have he : U.indicator (productSliceL2Norm mu f) =ᵐ[eta] productSliceL2Norm mu f := by
    filter_upwards [hzero] with t ht
    by_cases htu : t ∈ U
    · exact indicator_of_mem htu _
    · rw [indicator_of_notMem htu]
      simp only [productSliceL2Norm,ht htu,norm_zero,zero_pow (by norm_num : 2 ≠ 0),
        integral_zero,Real.sqrt_zero]
  rw [← eLpNorm_congr_ae he,eLpNorm_indicator_eq_eLpNorm_restrict hU]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ℝ≥0∞)) (q := 2)
    (μ := eta.restrict U)
    (by norm_num) (productSliceL2Norm_memLp_two mu eta hf).aestronglyMeasurable.restrict
  have hbound : eLpNorm (productSliceL2Norm mu f) 2 (eta.restrict U) ≤
      eLpNorm f 2 (mu.prod eta) := by
    rw [← productSliceL2Norm_eLpNorm_two mu eta hf]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  norm_num only [Measure.restrict_apply MeasurableSet.univ,univ_inter,ENNReal.toReal_one,
    ENNReal.toReal_ofNat,div_one] at h
  exact h.trans (mul_le_mul_left hbound ((eta U)^((1 : ℝ)/2)))

theorem productSliceL2Norm_integrable_of_support
    {f : X × T → Y} (hf : MemLp f 2 (mu.prod eta))
    (U : Set T) (hU : MeasurableSet U) (hfinite : eta U < ⊤)
    (hzero : ∀ᵐ t ∂eta, t ∉ U → ∀ x, f (x,t) = 0) :
    Integrable (productSliceL2Norm mu f) eta := by
  apply memLp_one_iff_integrable.mp
  apply (productSliceL2Norm_L1_bound_of_support mu eta hf U hU hzero).trans_lt
  exact ENNReal.mul_lt_top hf.eLpNorm_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfinite.ne)

/-- A proved summable sequence of localized product-L2 norms yields
mixed L1(L2) when its actual time supports have uniformly bounded
measure and its plateaus cover the tail. The finite initial interval is
handled by the original product L2 norm. -/
theorem productSliceL2Norm_integrable_of_bands
    {f : X × T → Y} (hf : MemLp f 2 (mu.prod eta))
    (g : ℕ → X × T → Y) (hg : ∀ n, MemLp (g n) 2 (mu.prod eta))
    (U : ℕ → Set T) (hU : ∀ n, MeasurableSet (U n))
    (L : ℝ≥0∞) (hL : L < ⊤) (hUL : ∀ n, eta (U n) ≤ L)
    (hzero : ∀ n, ∀ᵐ t ∂eta, t ∉ U n → ∀ x, g n (x,t) = 0)
    (hsum : Summable (fun n => (eLpNorm (g n) 2 (mu.prod eta)).toReal))
    (W : Set T) (hW : MeasurableSet W) (hWfin : eta W < ⊤)
    (hcover : ∀ᵐ t ∂eta, t ∉ W → ∃ n, ∀ x, g n (x,t) = f (x,t)) :
    Integrable (productSliceL2Norm mu f) eta := by
  have hN := productSliceL2Norm_memLp_two mu eta hf
  have he (n : ℕ) : ENNReal.ofReal ((eLpNorm (g n) 2 (mu.prod eta)).toReal) =
      eLpNorm (g n) 2 (mu.prod eta) := ENNReal.ofReal_toReal (hg n).eLpNorm_ne_top
  have hsumE : (∑' n, eLpNorm (g n) 2 (mu.prod eta)) ≠ ⊤ := by
    simpa only [he] using hsum.tsum_ofReal_ne_top
  have hlocal (n : ℕ) : eLpNorm (productSliceL2Norm mu (g n)) 1 eta ≤
      eLpNorm (g n) 2 (mu.prod eta) * L^((1 : ℝ)/2) := by
    apply (productSliceL2Norm_L1_bound_of_support mu eta (hg n) (U n) (hU n) (hzero n)).trans
    exact mul_le_mul_right
      (ENNReal.rpow_le_rpow (hUL n) (by norm_num : 0 ≤ (1 : ℝ)/2)) _
  have hsumL1 : (∑' n, eLpNorm (productSliceL2Norm mu (g n)) 1 eta) < ⊤ := by
    apply (ENNReal.tsum_le_tsum hlocal).trans_lt
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hsumE)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hL.ne)
  have hhead : IntegrableOn (productSliceL2Norm mu f) W eta := by
    letI : IsFiniteMeasure (eta.restrict W) := ⟨by simpa using hWfin⟩
    exact memLp_one_iff_integrable.mp ((hN.restrict W).mono_exponent (by norm_num))
  have htail : IntegrableOn (productSliceL2Norm mu f) Wᶜ eta := by
    refine ⟨hN.aestronglyMeasurable.restrict,hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have hdom : (fun t => ‖productSliceL2Norm mu f t‖ₑ) ≤ᵐ[eta.restrict Wᶜ]
        (fun t => ∑' n, ‖productSliceL2Norm mu (g n) t‖ₑ) := by
      filter_upwards [ae_restrict_of_ae hcover,ae_restrict_mem hW.compl] with t ht htw
      obtain ⟨n,hn⟩ := ht htw
      have heq : productSliceL2Norm mu (g n) t = productSliceL2Norm mu f t := by
        unfold productSliceL2Norm
        simp only [hn]
      rw [← heq]
      exact ENNReal.le_tsum (f := fun j : ℕ => ‖productSliceL2Norm mu (g j) t‖ₑ) n
    calc
      _ ≤ ∫⁻ t, ∑' n, ‖productSliceL2Norm mu (g n) t‖ₑ ∂eta.restrict Wᶜ :=
        lintegral_mono_ae hdom
      _ ≤ ∫⁻ t, ∑' n, ‖productSliceL2Norm mu (g n) t‖ₑ ∂eta :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∑' n, ∫⁻ t, ‖productSliceL2Norm mu (g n) t‖ₑ ∂eta :=
        lintegral_tsum (fun n => (productSliceL2Norm_memLp_two mu eta (hg n)).aestronglyMeasurable.enorm)
      _ ≤ ∑' n, eLpNorm (productSliceL2Norm mu (g n)) 1 eta :=
        ENNReal.tsum_le_tsum (fun _ => lintegral_enorm_le_eLpNorm_one)
      _ < ⊤ := hsumL1
  simpa only [union_compl_self,integrableOn_univ] using hhead.union htail

#print axioms productSliceL2Norm_eLpNorm_two
#print axioms productSliceL2Norm_L1_bound_of_support
#print axioms productSliceL2Norm_integrable_of_bands
end KnotHolonomy.ContractRevision20261029.ProductL2SliceNorm
end

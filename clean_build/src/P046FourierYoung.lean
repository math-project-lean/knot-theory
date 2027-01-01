import P046FourierWeights
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace P046.FourierYoung

section CauchySchwarz
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Weighted Cauchy--Schwarz.  All three quantities are literal integrals;
there is no assumed operator estimate. -/
theorem weighted_cauchy_schwarz (a b : X → ℝ)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (ha : Integrable a μ) (hb : AEStronglyMeasurable b μ)
    (hab2 : Integrable (fun x => a x * (b x)^2) μ) :
    (∫ x, a x * b x ∂μ)^2 ≤
      (∫ x, a x ∂μ) * (∫ x, a x * (b x)^2 ∂μ) := by
  have hsm : AEStronglyMeasurable (fun x => Real.sqrt (a x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable
  have hgm := hsm.mul hb
  have hs : MemLp (fun x => Real.sqrt (a x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq hsm).mpr
    simpa only [Real.sq_sqrt (ha0 _)] using ha
  have hg : MemLp (fun x => Real.sqrt (a x) * b x) 2 μ := by
    apply (memLp_two_iff_integrable_sq hgm).mpr
    simpa only [Pi.mul_apply, mul_pow, Real.sq_sqrt (ha0 _)] using hab2
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => Real.sqrt_nonneg (a x))
    (Eventually.of_forall fun x => mul_nonneg (Real.sqrt_nonneg _) (hb0 x))
    (by simpa using hs) (by simpa using hg)
  have hl : (fun x => Real.sqrt (a x) * (Real.sqrt (a x) * b x)) =
      (fun x => a x * b x) := by
    funext x
    rw [← mul_assoc, ← sq, Real.sq_sqrt (ha0 x)]
  have hs2 : (fun x => (Real.sqrt (a x)) ^ (2 : ℝ)) = a := by
    funext x
    rw [Real.rpow_two, Real.sq_sqrt (ha0 x)]
  have hg2 : (fun x => (Real.sqrt (a x) * b x) ^ (2 : ℝ)) =
      (fun x => a x * (b x)^2) := by
    funext x
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (ha0 x)]
  rw [hl, hs2, hg2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hi0 : 0 ≤ ∫ x, a x * b x ∂μ :=
    integral_nonneg (fun x => mul_nonneg (ha0 x) (hb0 x))
  have haI : 0 ≤ ∫ x, a x ∂μ := integral_nonneg ha0
  have habI : 0 ≤ ∫ x, a x * (b x)^2 ∂μ :=
    integral_nonneg (fun x => mul_nonneg (ha0 x) (sq_nonneg _))
  have hsq := (sq_le_sq₀ hi0 (by positivity)).mpr h
  simpa only [mul_pow, Real.sq_sqrt haI, Real.sq_sqrt habI] using hsq

theorem weighted_product_integrable (a b : X → ℝ)
    (ha0 : ∀ x, 0 ≤ a x) (ha : Integrable a μ)
    (hb : AEStronglyMeasurable b μ)
    (hab2 : Integrable (fun x => a x * (b x)^2) μ) :
    Integrable (fun x => a x * b x) μ := by
  have hsm : AEStronglyMeasurable (fun x => Real.sqrt (a x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable
  have hs : MemLp (fun x => Real.sqrt (a x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq hsm).mpr
    simpa only [Real.sq_sqrt (ha0 _)] using ha
  have hg : MemLp (fun x => Real.sqrt (a x) * b x) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hsm.mul hb)).mpr
    simpa only [Pi.mul_apply, mul_pow, Real.sq_sqrt (ha0 _)] using hab2
  have h := (memLp_one_iff_integrable).mp (hs.mul hg)
  have heq : (fun x => Real.sqrt (a x) * (Real.sqrt (a x) * b x)) =
      (fun x => a x * b x) := by
    funext x
    rw [← mul_assoc, ← sq, Real.sq_sqrt (ha0 x)]
  change Integrable (fun x => Real.sqrt (a x) * (Real.sqrt (a x) * b x)) μ at h
  rw [heq] at h
  exact h

end CauchySchwarz

section Kernel

variable {E 𝕜 F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G]

def kernelApply (K : E → E → F →L[𝕜] G) (v : E → F) (x : E) : G :=
  ∫ y, K x y (v y)

theorem kernelApply_aestronglyMeasurable
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (v : E → F) (hv : AEStronglyMeasurable v (volume : Measure E)) :
    AEStronglyMeasurable (kernelApply K v) (volume : Measure E) := by
  have hm : AEStronglyMeasurable (fun p : E × E => K p.1 p.2 (v p.2))
      ((volume : Measure E).prod volume) := by
    exact (ContinuousLinearMap.apply 𝕜 G).aestronglyMeasurable_comp₂
      hv.comp_snd hK.aestronglyMeasurable
  exact hm.integral_prod_right'

theorem square_majorant_integrable (h : E → ℝ)
    (hh : Integrable h (volume : Measure E)) (v : E → F)
    (hv : MemLp v 2 (volume : Measure E)) :
    Integrable (fun p : E × E => h (p.1-p.2) * ‖v p.2‖^2)
      ((volume : Measure E).prod volume) := by
  have hv2 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hp := hv2.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hh
  simpa only [ContinuousLinearMap.mul_apply', mul_comm] using hp

/-- Pointwise Cauchy--Schwarz bound at every frequency where the square
majorant is integrable.  Fubini supplies this condition almost everywhere. -/
theorem kernelApply_sq_pointwise
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y))
    (v : E → F) (hv : AEStronglyMeasurable v (volume : Measure E))
    (x : E) (hsq : Integrable (fun y => h (x-y) * ‖v y‖^2) (volume : Measure E)) :
    ‖kernelApply K v x‖^2 ≤
      (∫ z, h z) * (∫ y, h (x-y) * ‖v y‖^2) := by
  have ha := hh.comp_sub_left x
  have hw := weighted_product_integrable (fun y => h (x-y)) (fun y => ‖v y‖)
    (fun y => h0 _) ha hv.norm hsq
  have hp : ‖kernelApply K v x‖ ≤ ∫ y, h (x-y) * ‖v y‖ := by
    change ‖∫ y, K x y (v y)‖ ≤ _
    apply norm_integral_le_of_norm_le hw
    exact Eventually.of_forall fun y => (K x y).le_opNorm (v y) |>.trans
      (mul_le_mul_of_nonneg_right (hbound x y) (norm_nonneg _))
  have hCS := weighted_cauchy_schwarz (fun y => h (x-y)) (fun y => ‖v y‖)
    (fun y => h0 _) (fun y => norm_nonneg _) ha hv.norm hsq
  rw [integral_sub_left_eq_self h volume x] at hCS
  exact ((sq_le_sq₀ (norm_nonneg _) (integral_nonneg
    (fun y => mul_nonneg (h0 _) (norm_nonneg _)))).mpr hp).trans hCS

theorem kernelApply_memLp
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y))
    (v : E → F) (hv : MemLp v 2 (volume : Measure E)) :
    MemLp (kernelApply K v) 2 (volume : Measure E) := by
  have hp := square_majorant_integrable h hh v hv
  have hm := kernelApply_aestronglyMeasurable K hK v hv.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (hp.integral_prod_left.const_mul (∫ z, h z)).mono'
    (hm.norm.pow 2)
  filter_upwards [hp.prod_right_ae] with x hx
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm] using
    kernelApply_sq_pointwise K hK h h0 hh hbound v hv.aestronglyMeasurable x hx

/-- Fubini and translation invariance compute the square majorant exactly. -/
theorem integral_square_majorant
    (h : E → ℝ) (hh : Integrable h (volume : Measure E)) (v : E → F)
    (hv : MemLp v 2 (volume : Measure E)) :
    (∫ x, ∫ y, h (x-y) * ‖v y‖^2) =
      (∫ z, h z) * (∫ y, ‖v y‖^2) := by
  have hp := square_majorant_integrable h hh v hv
  rw [integral_integral_swap hp]
  simp_rw [integral_mul_const, integral_sub_right_eq_self]
  exact integral_const_mul _ _

theorem kernelApply_integral_sq_le
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y))
    (v : E → F) (hv : MemLp v 2 (volume : Measure E)) :
    (∫ x, ‖kernelApply K v x‖^2) ≤ (∫ z, h z)^2 * (∫ y, ‖v y‖^2) := by
  have hp := square_majorant_integrable h hh v hv
  have hmem := kernelApply_memLp K hK h h0 hh hbound v hv
  have hi := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hb : (∫ x, ‖kernelApply K v x‖^2) ≤
      ∫ x, (∫ z, h z) * (∫ y, h (x-y) * ‖v y‖^2) := by
    apply integral_mono_ae hi (hp.integral_prod_left.const_mul _)
    filter_upwards [hp.prod_right_ae] with x hx
    exact kernelApply_sq_pointwise K hK h h0 hh hbound v hv.aestronglyMeasurable x hx
  rw [integral_const_mul, integral_square_majorant h hh v hv] at hb
  simpa only [sq, mul_assoc] using hb

theorem kernel_integrand_integrable_ae
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y))
    (v : E → F) (hv : MemLp v 2 (volume : Measure E)) :
    ∀ᵐ x, Integrable (fun y => K x y (v y)) (volume : Measure E) := by
  have hp := square_majorant_integrable h hh v hv
  filter_upwards [hp.prod_right_ae] with x hx
  have hw := weighted_product_integrable (fun y => h (x-y)) (fun y => ‖v y‖)
    (fun y => h0 _) (hh.comp_sub_left x) hv.aestronglyMeasurable.norm hx
  apply hw.mono'
  · exact (ContinuousLinearMap.apply 𝕜 G).aestronglyMeasurable_comp₂
      hv.aestronglyMeasurable
      (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => (K x y).le_opNorm (v y) |>.trans
      (mul_le_mul_of_nonneg_right (hbound x y) (norm_nonneg _))

include 𝕜 in
theorem lp_norm_sq_eq_integral (v : Lp F 2 (volume : Measure E)) :
    ‖v‖^2 = ∫ x, ‖v x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := 𝕜) v v)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := 𝕜) (v x)).symm

def kernelToLp
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y))
    (v : Lp F 2 (volume : Measure E)) : Lp G 2 (volume : Measure E) :=
  (kernelApply_memLp K hK h h0 hh hbound v (Lp.memLp v)).toLp (kernelApply K v)

theorem kernelToLp_ae
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y))
    (v : Lp F 2 (volume : Measure E)) :
    (fun x => kernelToLp K hK h h0 hh hbound v x) =ᵐ[volume] kernelApply K v :=
  (kernelApply_memLp K hK h h0 hh hbound v (Lp.memLp v)).coeFn_toLp

theorem kernelToLp_norm_le
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y))
    (v : Lp F 2 (volume : Measure E)) :
    ‖kernelToLp K hK h h0 hh hbound v‖ ≤ (∫ z, h z) * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (integral_nonneg h0) (norm_nonneg _))).mp
  rw [mul_pow, lp_norm_sq_eq_integral (𝕜 := 𝕜), lp_norm_sq_eq_integral (𝕜 := 𝕜)]
  have heq : (∫ x, ‖kernelToLp K hK h h0 hh hbound v x‖^2) =
      ∫ x, ‖kernelApply K v x‖^2 := by
    apply integral_congr_ae
    filter_upwards [kernelToLp_ae K hK h h0 hh hbound v] with x hx
    rw [hx]
  rw [heq]
  exact kernelApply_integral_sq_le K hK h h0 hh hbound v (Lp.memLp v)

theorem kernelToLp_add
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y))
    (v w : Lp F 2 (volume : Measure E)) :
    kernelToLp K hK h h0 hh hbound (v+w) =
      kernelToLp K hK h h0 hh hbound v + kernelToLp K hK h h0 hh hbound w := by
  apply Lp.ext
  filter_upwards [kernelToLp_ae K hK h h0 hh hbound (v+w),
    kernelToLp_ae K hK h h0 hh hbound v, kernelToLp_ae K hK h h0 hh hbound w,
    Lp.coeFn_add (kernelToLp K hK h h0 hh hbound v) (kernelToLp K hK h h0 hh hbound w),
    kernel_integrand_integrable_ae K hK h h0 hh hbound v (Lp.memLp v),
    kernel_integrand_integrable_ae K hK h h0 hh hbound w (Lp.memLp w)]
      with x hvw hv hw hadd hiv hiw
  rw [hvw, hadd, Pi.add_apply, hv, hw]
  unfold kernelApply
  calc
    _ = ∫ y, K x y (v y) + K x y (w y) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add v w] with y hy
      rw [hy, Pi.add_apply, map_add]
    _ = _ := integral_add hiv hiw

theorem kernelToLp_smul
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y))
    (c : 𝕜) (v : Lp F 2 (volume : Measure E)) :
    kernelToLp K hK h h0 hh hbound (c • v) =
      c • kernelToLp K hK h h0 hh hbound v := by
  apply Lp.ext
  filter_upwards [kernelToLp_ae K hK h h0 hh hbound (c • v),
    kernelToLp_ae K hK h h0 hh hbound v,
    Lp.coeFn_smul c (kernelToLp K hK h h0 hh hbound v)] with x hcv hv hsmul
  rw [hcv, hsmul, Pi.smul_apply, hv]
  unfold kernelApply
  calc
    _ = ∫ y, c • K x y (v y) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c v] with y hy
      rw [hy, Pi.smul_apply, map_smul]
    _ = _ := integral_smul c _

/-- The actual integral kernel, completed on L2.  Its operator bound follows
from the preceding Cauchy--Schwarz and Fubini computations. -/
def kernelCLM
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y)) :
    Lp F 2 (volume : Measure E) →L[𝕜] Lp G 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := kernelToLp K hK h h0 hh hbound
      map_add' := kernelToLp_add K hK h h0 hh hbound
      map_smul' := kernelToLp_smul K hK h h0 hh hbound }
    (∫ z, h z) (kernelToLp_norm_le K hK h h0 hh hbound)

theorem kernelCLM_apply_ae
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y))
    (v : Lp F 2 (volume : Measure E)) :
    (fun x => kernelCLM K hK h h0 hh hbound v x) =ᵐ[volume]
      (fun x => ∫ y, K x y (v y)) :=
  kernelToLp_ae K hK h h0 hh hbound v

theorem kernelCLM_norm_le
    (K : E → E → F →L[𝕜] G)
    (hK : Continuous (fun p : E × E => K p.1 p.2))
    (h : E → ℝ) (h0 : ∀ z, 0 ≤ h z) (hh : Integrable h (volume : Measure E))
    (hbound : ∀ x y, ‖K x y‖ ≤ h (x-y)) :
    ‖kernelCLM K hK h h0 hh hbound‖ ≤ ∫ z, h z := by
  apply (kernelCLM K hK h h0 hh hbound).opNorm_le_bound (integral_nonneg h0)
  exact kernelToLp_norm_le K hK h h0 hh hbound

end Kernel

end P046.FourierYoung

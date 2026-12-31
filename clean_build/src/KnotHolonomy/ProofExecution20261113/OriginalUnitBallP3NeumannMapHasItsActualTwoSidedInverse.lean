import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SecondJetsHaveTheirActualForwardGreenTrace
import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
import KnotHolonomy.ProofExecution20261113.OriginalFourBallL1GradientLimitIsTheActualConstantMean
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal NNReal BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannMapHasItsActualTwoSidedInverse

private abbrev E4 := S4StereographicMetric.E4
private abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev S := ↥(Metric.sphere (0 : E4) 1)
private abbrev σ : Measure S := (volume : Measure E4).toSphere
private abbrev B := Metric.ball (0 : E4) 1
private abbrev μ : Measure E4 := (volume : Measure E4).restrict B
private abbrev b := S4StereographicMetric.basis
private abbrev U := Lp V 3 μ
private abbrev B₀ := Lp V 3 σ
private abbrev B₁ := Lp V 3 (σ.prod σ)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩


private def ApproximationAt (p : ℝ≥0∞) : Prop :=
  ∀ (u : Lp V p μ) (g : Fin 4 → Lp V p μ),
    (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, ψ x • g i x ∂μ) = -(∫ x : E4, fderiv ℝ ψ x (b i) • u x ∂μ)) →
    ∃ F : ℕ → E4 → V,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      Tendsto (fun n => eLpNorm (fun x => F n x - u x) p μ) atTop (nhds 0) ∧
      ∀ i : Fin 4, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (F n) x (b i) - g i x) p μ) atTop (nhds 0)

private theorem boundary_value_test_ext {f g : B₀}
    (h : ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x : S, ψ (x : E4) • f x ∂σ) = ∫ x : S, ψ (x : E4) • g x ∂σ) :
    f = g := by
  let inc : S → E4 := Subtype.val
  let ν := Measure.map inc σ
  have hEmb : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  let extF : E4 → V := Function.extend inc (fun x : S => f x) (fun _ => 0)
  let extG : E4 → V := Function.extend inc (fun x : S => g x) (fun _ => 0)
  have hF (x : S) : extF (inc x) = f x := hEmb.injective.extend_apply _ _ x
  have hG (x : S) : extG (inc x) = g x := hEmb.injective.extend_apply _ _ x
  have hf : Integrable extF ν := hEmb.integrable_map_iff.2
    (((Lp.memLp f).integrable (by norm_num)).congr (Eventually.of_forall fun x => (hF x).symm))
  have hg : Integrable extG ν := hEmb.integrable_map_iff.2
    (((Lp.memLp g).integrable (by norm_num)).congr (Eventually.of_forall fun x => (hG x).symm))
  have hExt : ∀ᵐ x ∂ν, extF x = extG x := by
    apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
    intro ψ hψ _
    change (∫ x, ψ x • extF x ∂(Measure.map inc σ)) = ∫ x, ψ x • extG x ∂(Measure.map inc σ)
    rw [hEmb.integral_map, hEmb.integral_map]
    simpa only [hF, hG] using h ψ hψ
  apply Lp.ext
  have hae := ae_of_ae_map hEmb.measurable.aemeasurable hExt
  filter_upwards [hae] with x hx
  exact (hF x).symm.trans (hx.trans (hG x))

private theorem scalar_error_smaller_exponent
    (c : V →L[ℝ] ℝ) (f : ℕ → E4 → V) (g : E4 → V)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (h : Tendsto (fun n => eLpNorm (fun x : E4 => f n x - g x) 3 μ) atTop (nhds 0))
    (p : ℝ≥0∞) (hp : p ≤ 3) (he : 0 ≤ 1 / p.toReal - 1 / (3 : ℝ≥0∞).toReal) :
    Tendsto (fun n => eLpNorm (fun x : E4 => c (f n x) - c (g x)) p μ) atTop (nhds 0) := by
  let K := (μ univ) ^ (1 / p.toReal - 1 / (3 : ℝ≥0∞).toReal)
  have hK : K ≠ (⊤ : ℝ≥0∞) := (ENNReal.rpow_lt_top_of_nonneg he (measure_ne_top μ univ)).ne
  have hBound (n : ℕ) :
      eLpNorm (fun x : E4 => c (f n x) - c (g x)) p μ ≤
        (ENNReal.ofReal ‖c‖ * eLpNorm (fun x : E4 => f n x - g x) 3 μ) * K := by
    let u (x : E4) := c (f n x) - c (g x)
    have hu : AEStronglyMeasurable u μ :=
      (c.continuous.comp_aestronglyMeasurable (hf n)).sub (c.continuous.comp_aestronglyMeasurable hg)
    have hl : eLpNorm u 3 μ ≤ ENNReal.ofReal ‖c‖ * eLpNorm (fun x : E4 => f n x - g x) 3 μ := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu
      apply Eventually.of_forall
      intro x
      change ‖c (f n x) - c (g x)‖ ≤ ‖c‖ * ‖f n x - g x‖
      rw [← map_sub]
      exact c.le_opNorm _
    exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hu).trans (by gcongr)
  have hFirst : Tendsto (fun n => ENNReal.ofReal ‖c‖ * eLpNorm (fun x : E4 => f n x - g x) 3 μ)
      atTop (nhds 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  have hUpper : Tendsto (fun n => (ENNReal.ofReal ‖c‖ * eLpNorm (fun x : E4 => f n x - g x) 3 μ) * K)
      atTop (nhds 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hFirst (Or.inr hK)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => bot_le) hBound

private theorem integral_norm_tendsto_of_eLpNorm_one {f : ℕ → E4 → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : Tendsto (fun n => eLpNorm (f n) 1 μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, |f n x| ∂μ) atTop (nhds 0) := by
  have ht : Tendsto (fun n => lpNorm (f n) 1 μ) atTop (nhds 0) := by
    simpa only [lpNorm, ENNReal.toReal_zero, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  exact ht.congr fun n => by rw [lpNorm_one_eq_integral_norm (hf n)]; rfl

private theorem scalar_l2_tendsto {f : ℕ → E4 → ℝ} {g : E4 → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (fun x : E4 => f n x - g x) 2 μ) atTop (nhds 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (nhds (hg.toLp g)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun n => (eLpNorm (fun x : E4 => f n x - g x) 2 μ).toReal) atTop (nhds 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine ht.congr fun n => ?_
  rw [dist_eq_norm, ← (hf n).toLp_sub hg, Lp.norm_toLp]
  rfl

private theorem opNorm_scalar_basis_le (D : E4 →L[ℝ] ℝ) :
    ‖D‖ ≤ ∑ i : Fin 4, |D (b i)| := by
  let c := EuclideanSpace.basisFun (Fin 4) ℝ
  have hc (i : Fin 4) : c i = b i := EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg (D (b i)))
  intro v
  have hcoord (i : Fin 4) : ‖c.repr v i‖ ≤ ‖v‖ :=
    (PiLp.norm_apply_le (c.repr v) i).trans_eq (c.repr.norm_map v)
  calc
    ‖D v‖ = ‖∑ i : Fin 4, c.repr v i • D (b i)‖ := by
      nth_rw 1 [← c.sum_repr v]
      simp only [map_sum, map_smul, hc]
    _ ≤ ∑ i : Fin 4, ‖c.repr v i • D (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ‖v‖ * |D (b i)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs (D (b i))]
      exact mul_le_mul_of_nonneg_right (hcoord i) (abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

private theorem scalarized_derivative (c : V →L[ℝ] ℝ) {F : E4 → V} (hF : ContDiff ℝ ∞ F)
    (x : E4) (i : Fin 4) :
    fderiv ℝ (fun y => c (F y)) x (b i) = c (fderiv ℝ F x (b i)) := by
  have h := (c.hasFDerivAt.comp x ((hF.differentiable (by simp) x).hasFDerivAt)).fderiv
  exact congrArg (fun D : E4 →L[ℝ] ℝ => D (b i)) h

private theorem scalarized_gradient_zero (c : V →L[ℝ] ℝ) (g : Fin 4 → U)
    (F : ℕ → E4 → V) (hF : ∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n))
    (hGrad : ∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun x : E4 => fderiv ℝ (F n) x (b i) - g i x) 3 μ) atTop (nhds 0))
    (hTest : ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
      (∑ i : Fin 4, ∫ x, (fderiv ℝ ψ x (b i)) • g i x ∂μ) = 0) :
    ∀ i : Fin 4, (fun x : E4 => c (g i x)) =ᵐ[μ] 0 := by
  let d (n : ℕ) (i : Fin 4) (x : E4) := fderiv ℝ (F n) x (b i)
  let ψ (n : ℕ) (x : E4) := c (F n x)
  have hψ (n : ℕ) : ContDiff ℝ ∞ (ψ n) := c.contDiff.comp (hF n).1
  have hψc (n : ℕ) : HasCompactSupport (ψ n) := (hF n).2.comp_left c.map_zero
  have hd (n : ℕ) (i : Fin 4) : Continuous (d n i) :=
    ((hF n).1.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have hD (n : ℕ) (i : Fin 4) : MemLp (fun x => c (d n i x)) 2 μ :=
    c.comp_memLp' ((hd n i).memLp_of_hasCompactSupport ((hF n).2.fderiv_apply ℝ (b i)))
  have hG (i : Fin 4) : MemLp (fun x => c (g i x)) 2 μ :=
    (c.comp_memLp (g i)).mono_exponent (by norm_num)
  let dl (n : ℕ) (i : Fin 4) := (hD n i).toLp (fun x => c (d n i x))
  let gl (i : Fin 4) := (hG i).toLp (fun x => c (g i x))
  have hConv (i : Fin 4) : Tendsto (fun n => dl n i) atTop (nhds (gl i)) :=
    scalar_l2_tendsto (fun n => hD n i) (hG i)
      (scalar_error_smaller_exponent c (fun n => d n i) (fun x => g i x)
        (fun n => (hd n i).aestronglyMeasurable) (Lp.aestronglyMeasurable _) (hGrad i)
        2 (by norm_num) (by norm_num))
  have hPair (n : ℕ) (i : Fin 4) :
      inner ℝ (dl n i) (gl i) =
        c (∫ x, fderiv ℝ (ψ n) x (b i) • g i x ∂μ) := by
    have hI : Integrable (fun x : E4 => fderiv ℝ (ψ n) x (b i) • g i x) μ := by
      have hIntG : Integrable (fun x : E4 => g i x) μ := (Lp.memLp (g i)).integrable (by norm_num)
      exact hIntG.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        (((hψ n).continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const))
        ((hψc n).fderiv_apply ℝ (b i))
    rw [L2.inner_def, ← c.integral_comp_comm hI]
    apply integral_congr_ae
    filter_upwards [(hD n i).coeFn_toLp, (hG i).coeFn_toLp] with x hx hy
    change (dl n i) x = c (d n i x) at hx
    change (gl i) x = c (g i x) at hy
    rw [hx, hy]
    change inner ℝ (c (d n i x)) (c (g i x)) = c (fderiv ℝ (ψ n) x (b i) • g i x)
    rw [map_smul, scalarized_derivative c (hF n).1 x i]
    rw [RCLike.inner_apply']
    change star (c (d n i x)) * c (g i x) = _
    rw [star_trivial, smul_eq_mul]
  have hEnergy (n : ℕ) : ∑ i : Fin 4, inner ℝ (dl n i) (gl i) = 0 := by
    simp_rw [hPair]
    rw [← map_sum]
    exact congrArg c (hTest (ψ n) (hψ n)) |>.trans c.map_zero
  have hTendsto :
      Tendsto (fun n => ∑ i : Fin 4, inner ℝ (dl n i) (gl i)) atTop
        (nhds (∑ i : Fin 4, inner ℝ (gl i) (gl i))) :=
    tendsto_finsetSum _ (fun i _ => (hConv i).inner tendsto_const_nhds)
  have hSum : (∑ i : Fin 4, inner ℝ (gl i) (gl i)) = 0 :=
    tendsto_nhds_unique hTendsto (tendsto_const_nhds.congr fun n => (hEnergy n).symm)
  intro i
  have hTerm : inner ℝ (gl i) (gl i) = 0 := by
    have h := Finset.single_le_sum (f := fun j : Fin 4 => inner ℝ (gl j) (gl j))
      (fun j _ => real_inner_self_nonneg) (Finset.mem_univ i)
    exact le_antisymm (h.trans_eq hSum) real_inner_self_nonneg
  have hZero : gl i = 0 := inner_self_eq_zero.mp hTerm
  have hRep : (fun x : E4 => gl i x) =ᵐ[μ] (fun x : E4 => c (g i x)) := (hG i).coeFn_toLp
  rw [hZero] at hRep
  exact hRep.symm.trans (Lp.coeFn_zero ℝ 2 μ)

private theorem scalarized_value_zero (c : V →L[ℝ] ℝ) (a : U) (g : Fin 4 → U)
    (F : ℕ → E4 → V) (hF : ∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n))
    (hVal : Tendsto (fun n => eLpNorm (fun x : E4 => F n x - a x) 3 μ) atTop (nhds 0))
    (hGrad : ∀ i : Fin 4, Tendsto (fun n => eLpNorm
      (fun x : E4 => fderiv ℝ (F n) x (b i) - g i x) 3 μ) atTop (nhds 0))
    (hg : ∀ i : Fin 4, (fun x : E4 => c (g i x)) =ᵐ[μ] 0)
    (hMean : (∫ x : E4, a x ∂μ) = 0) : (fun x : E4 => c (a x)) =ᵐ[μ] 0 := by
  let ψ (n : ℕ) (x : E4) := c (F n x)
  let v (x : E4) := c (a x)
  let D (n : ℕ) (i : Fin 4) (x : E4) := fderiv ℝ (ψ n) x (b i)
  let C := Metric.closedBall (0 : E4) 1
  have hψ (n : ℕ) : ContDiff ℝ ∞ (ψ n) := c.contDiff.comp (hF n).1
  have hψc (n : ℕ) : HasCompactSupport (ψ n) := (hF n).2.comp_left c.map_zero
  have hv : Integrable v μ := (c.comp_memLp a).integrable (by norm_num)
  have hConst :=
    OriginalFourBallL1GradientLimitIsTheActualConstantMean.same_ball_L1_limit_with_vanishing_gradient_is_its_constant_mean
      (0 : E4) 1 (by norm_num)
  have hL1 : Tendsto (fun n => ∫ x, |ψ n x - v x| ∂μ) atTop (nhds 0) :=
    integral_norm_tendsto_of_eLpNorm_one
      (fun n => (hψ n).continuous.aestronglyMeasurable.sub hv.aestronglyMeasurable)
      (scalar_error_smaller_exponent c F (fun x => a x)
        (fun n => (hF n).1.continuous.aestronglyMeasurable) (Lp.aestronglyMeasurable _) hVal
        1 (by norm_num) (by norm_num))
  have hDCont (n : ℕ) (i : Fin 4) : Continuous (D n i) :=
    ((hψ n).continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have hL1Grad (i : Fin 4) : Tendsto (fun n => ∫ x, |D n i x| ∂μ) atTop (nhds 0) := by
    apply integral_norm_tendsto_of_eLpNorm_one (fun n => (hDCont n i).aestronglyMeasurable)
    have hFDeriv (n : ℕ) : Continuous (fun x : E4 => fderiv ℝ (F n) x (b i)) :=
      ((hF n).1.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
    have h := scalar_error_smaller_exponent c (fun n x => fderiv ℝ (F n) x (b i))
      (fun x => g i x) (fun n => (hFDeriv n).aestronglyMeasurable)
      (Lp.aestronglyMeasurable _) (hGrad i) 1 (by norm_num) (by norm_num)
    refine h.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hg i] with x hx
    change c (g i x) = 0 at hx
    rw [hx, sub_zero]
    exact (scalarized_derivative c (hF n).1 x i).symm
  have hBound (n : ℕ) :
      (∫ x, ‖fderivWithin ℝ (ψ n) C x‖ ∂μ) ≤ ∑ i : Fin 4, ∫ x, |D n i x| ∂μ := by
    have hInt (i : Fin 4) : Integrable (fun x => |D n i x|) μ :=
      ((hDCont n i).integrable_of_hasCompactSupport ((hψc n).fderiv_apply ℝ (b i))).abs
    have hWInt : Integrable (fun x => ‖fderivWithin ℝ (ψ n) C x‖) μ :=
      (hConst.2.1 (ψ n) (hψ n).contDiffOn).2.1
    rw [← integral_finsetSum _ (fun i _ => hInt i)]
    apply integral_mono_ae hWInt (integrable_finsetSum _ (fun i _ => hInt i))
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hC : C ∈ nhds x := mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
    rw [fderivWithin_of_mem_nhds hC]
    exact opNorm_scalar_basis_le _
  have hGradLim : Tendsto (fun n => ∫ x, ‖fderivWithin ℝ (ψ n) C x‖ ∂μ) atTop (nhds 0) := by
    have hh := tendsto_finsetSum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => hL1Grad i)
    have hh' : Tendsto (fun n => ∑ i : Fin 4, ∫ x, |D n i x| ∂μ) atTop (nhds 0) := by simpa using hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh'
      (fun _ => integral_nonneg fun _ => norm_nonneg _) hBound
  have h := hConst.2.2 v ψ hv (fun n => (hψ n).contDiffOn) hL1 hGradLim
  have hI : (∫ x, v x ∂μ) = 0 := by
    change (∫ x : E4, c (a x) ∂μ) = 0
    rw [c.integral_comp_comm ((Lp.memLp a).integrable (by norm_num)), hMean, map_zero]
  change v =ᵐ[μ] (fun _ => (∫ x, v x ∂μ) / (μ univ).toReal) at h
  rw [hI, zero_div] at h
  exact h


private theorem green_formula_rearranged {bulk gradient boundary : V}
    (h : bulk + gradient = -boundary) : gradient = -bulk - boundary := by
  calc
    gradient = (bulk + gradient) - bulk := by abel
    _ = -bulk - boundary := by rw [h]; abel

private theorem boundary_integral_eq_of_tests {bulk boundary boundary' : V}
    (h : -bulk - boundary = -bulk - boundary') : boundary = boundary' := by
  apply neg_injective
  apply add_left_cancel (a := -bulk)
  simpa only [sub_eq_add_neg] using h


private theorem mean_zero_weak_value_eq_zero (a : U) (g : Fin 4 → U)
    (hApprox : ApproximationAt 3)
    (hWeak : ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ B → ∀ i : Fin 4,
      (∫ x, ψ x • g i x ∂μ) = -(∫ x, fderiv ℝ ψ x (b i) • a x ∂μ))
    (hHom : ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
      (∑ i : Fin 4, ∫ x, fderiv ℝ ψ x (b i) • g i x ∂μ) = 0)
    (hMean : (∫ x : E4, a x ∂μ) = 0) : a = 0 := by
  obtain ⟨F, hF, hVal, hGrad⟩ := hApprox a g hWeak
  let e := stdOrthonormalBasis ℝ V
  have hScalars (i : Fin (Module.finrank ℝ V)) :
      (fun x : E4 => inner ℝ (e i) (a x)) =ᵐ[μ] 0 := by
    let c := innerSL ℝ (e i)
    exact scalarized_value_zero c a g F hF hVal hGrad
      (scalarized_gradient_zero c g F hF hGrad hHom) hMean
  apply Lp.ext
  filter_upwards [eventually_all.2 hScalars, Lp.coeFn_zero V 3 μ] with x hx hzero
  change (0 : U) x = 0 at hzero
  rw [hzero]
  apply e.repr.injective
  apply PiLp.ext
  intro i
  rw [map_zero]
  change (e.repr (a x)) i = 0
  rw [e.repr_apply_apply]
  exact hx i

private abbrev TraceAmbient := B₀ × B₁
private abbrev Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
private abbrev TraceGap (h : S → V) (q : S × S) :=
  ((Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4))) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
private abbrev WeakTest {Trace : Submodule ℝ TraceAmbient} {W : Submodule ℝ Jets}
    {avg : W →L[ℝ] V} {defect : (U × Trace) →L[ℝ] V}
    (a : LinearMap.ker avg.toLinearMap) (y : LinearMap.ker defect.toLinearMap) (ψ : E4 → ℝ) : Prop :=
  (∑ i : Fin 4, ∫ x : E4, fderiv ℝ ψ x (b i) • a.val.val.2.1 i x ∂μ) =
    -(∫ x : E4, ψ x • y.val.1 x ∂μ) -
    (∫ x : S, ψ (x : E4) • y.val.2.val.1 x ∂σ)

private theorem scalar_tests_determine_the_same_trace (Trace : Submodule ℝ TraceAmbient)
    (W : Submodule ℝ Jets) (avg : W →L[ℝ] V) (defect : (U × Trace) →L[ℝ] V)
    (hTrace : (Trace : Set TraceAmbient) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] TraceGap (fun x : S => a.1 x)})
    (L : W →L[ℝ] (U × Trace))
    (L₀ : LinearMap.ker avg.toLinearMap →L[ℝ] LinearMap.ker defect.toLinearMap)
    (hValue : ∀ a, (L₀ a).val = L a.val)
    (hTest : ∀ a ψ, ContDiff ℝ ∞ ψ → WeakTest a (L₀ a) ψ) :
    ∀ (a : LinearMap.ker avg.toLinearMap) (y : LinearMap.ker defect.toLinearMap),
      (L a.val).1 = y.val.1 →
      (∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → WeakTest a y ψ) → L₀ a = y := by
  let Wa := LinearMap.ker avg.toLinearMap
  let Ya := LinearMap.ker defect.toLinearMap
  let Test := @WeakTest Trace W avg defect
  have hTraceInj : Function.Injective (fun a : Trace => a.val.1) := by
    intro a c he
    change a.val.1 = c.val.1 at he
    have ha : a.val ∈ (Trace : Set _) := a.property
    have hc : c.val ∈ (Trace : Set _) := c.property
    rw [hTrace] at ha hc
    apply Subtype.ext
    refine Prod.ext he (Lp.ext ?_)
    change (fun q : S × S => a.val.2 q) =ᵐ[σ.prod σ] _ at ha
    change (fun q : S × S => c.val.2 q) =ᵐ[σ.prod σ] _ at hc
    rw [he] at ha
    exact ha.trans hc.symm
  have hUnique (a : Wa) (y : Ya) (hBulk : (L a.val).1 = y.val.1)
      (hY : ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → Test a y ψ) : L₀ a = y := by
    have h₁ : (L₀ a).val.1 = y.val.1 := (congrArg Prod.fst (hValue a)).trans hBulk
    have h₂ : (L₀ a).val.2 = y.val.2 := by
      apply hTraceInj
      apply boundary_value_test_ext
      intro ψ hψ
      have he := (hTest a ψ hψ).symm.trans (hY ψ hψ)
      change -(∫ x : E4, ψ x • (L₀ a).val.1 x ∂μ) -
          (∫ x : S, ψ (x : E4) • (L₀ a).val.2.val.1 x ∂σ) =
        -(∫ x : E4, ψ x • y.val.1 x ∂μ) -
          (∫ x : S, ψ (x : E4) • y.val.2.val.1 x ∂σ) at he
      rw [h₁] at he
      exact boundary_integral_eq_of_tests he
    exact Subtype.ext (Prod.ext h₁ h₂)
  exact hUnique

private abbrev weak (f g : U) (i : Fin 4) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
    (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, fderiv ℝ ψ x (b i) • f x ∂μ)

private theorem same_forward_kernel_is_zero (Trace : Submodule ℝ TraceAmbient)
    (W : Submodule ℝ Jets) (avg : W →L[ℝ] V) (defect : (U × Trace) →L[ℝ] V)
    (hW : (W : Set Jets) = {a | (∀ i : Fin 4, weak a.1 (a.2.1 i) i) ∧
      (∀ i j : Fin 4, weak (a.2.1 i) (a.2.2 i j) j)})
    (hAvg : ∀ a : W, avg a = ((μ Set.univ).toReal)⁻¹ • (∫ x : E4, a.val.1 x ∂μ))
    (hInjective : Function.Injective (fun a : W => a.val.1))
    (L₀ : LinearMap.ker avg.toLinearMap →L[ℝ] LinearMap.ker defect.toLinearMap)
    (hTest : ∀ a ψ, ContDiff ℝ ∞ ψ → WeakTest a (L₀ a) ψ)
    (hApprox : ApproximationAt 3) :
    ∀ a, L₀ a = 0 → a = 0 := by
  let Wa := LinearMap.ker avg.toLinearMap
  have hKernel (a : Wa) (ha : L₀ a = 0) : a = 0 := by
    let u₀ := a.val.val.1
    let g := a.val.val.2.1
    have hHom (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
        (∑ i : Fin 4, ∫ x, fderiv ℝ ψ x (b i) • g i x ∂μ) = 0 := by
      have ht := hTest a ψ hψ
      rw [ha] at ht
      change (∑ i : Fin 4, ∫ x, fderiv ℝ ψ x (b i) • g i x ∂μ) =
        -(∫ x : E4, ψ x • (0 : U) x ∂μ) -
        (∫ x : S, ψ (x : E4) • (0 : B₀) x ∂σ) at ht
      have hBulk : (∫ x : E4, ψ x • (0 : U) x ∂μ) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero V 3 μ] with x hx
        change (0 : U) x = 0 at hx
        simp only [hx, smul_zero, Pi.zero_apply]
      have hBoundary : (∫ x : S, ψ (x : E4) • (0 : B₀) x ∂σ) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero V 3 σ] with x hx
        change (0 : B₀) x = 0 at hx
        simp only [hx, smul_zero, Pi.zero_apply]
      rw [hBulk, hBoundary, neg_zero, sub_zero] at ht
      exact ht
    have hw := a.val.property
    change a.val.val ∈ (W : Set _) at hw
    rw [hW] at hw
    change (∀ i : Fin 4, weak u₀ (g i) i) ∧ _ at hw
    have hWeak (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
        (hs : tsupport ψ ⊆ B) (i : Fin 4) :
        (∫ x, ψ x • g i x ∂μ) = -(∫ x, fderiv ℝ ψ x (b i) • u₀ x ∂μ) :=
      hw.1 i ψ hψ hc hs
    have hMean : (∫ x : E4, u₀ x ∂μ) = 0 := by
      have hz : avg a.val = 0 := a.property
      rw [hAvg] at hz
      have hMass : 0 < (μ univ).toReal :=
        (OriginalFourBallL1GradientLimitIsTheActualConstantMean.same_ball_L1_limit_with_vanishing_gradient_is_its_constant_mean
          (0 : E4) 1 (by norm_num)).1
      exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero hMass.ne')
    have hu := mean_zero_weak_value_eq_zero u₀ g hApprox hWeak hHom hMean
    apply Subtype.ext
    apply hInjective
    exact hu
  exact hKernel

private theorem inverse_on_the_forward_graph
    (Trace : Submodule ℝ TraceAmbient) (W : Submodule ℝ Jets)
    (avg : W →L[ℝ] V) (defect : (U × Trace) →L[ℝ] V)
    (hTrace : (Trace : Set TraceAmbient) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] TraceGap (fun x : S => a.1 x)})
    (hW : (W : Set Jets) = {a | (∀ i : Fin 4, weak a.1 (a.2.1 i) i) ∧
      (∀ i j : Fin 4, weak (a.2.1 i) (a.2.2 i j) j)})
    (hInjective : Function.Injective (fun a : W => a.val.1))
    (hAvg : ∀ a : W, avg a = ((μ Set.univ).toReal)⁻¹ • (∫ x : E4, a.val.1 x ∂μ))
    (hDefect : ∀ y : U × Trace, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ x : S, y.2.val.1 x ∂σ))
    (L : W →L[ℝ] (U × Trace))
    (hLap : ∀ a : W, (L a).1 = ∑ i : Fin 4, a.val.2.2 i i)
    (hCompatible : ∀ a : W,
      (∫ x : E4, (L a).1 x ∂μ) + (∫ x : S, (L a).2.val.1 x ∂σ) = 0)
    (hGreen : ∀ (a : W) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
      (∫ x : E4, ψ x • (L a).1 x ∂μ) +
        (∑ i : Fin 4, ∫ x : E4, fderiv ℝ ψ x (b i) • a.val.2.1 i x ∂μ) =
        -(∫ x : S, ψ (x : E4) • (L a).2.val.1 x ∂σ))
    (hApprox : ApproximationAt 3) :
    let Wa := LinearMap.ker avg.toLinearMap
    let Ya := LinearMap.ker defect.toLinearMap
    ∃ L₀ : Wa →L[ℝ] Ya,
      (∀ a : Wa, (L₀ a).val = L a.val) ∧
      (∀ a : W, (L a).1 = ∑ i : Fin 4, a.val.2.2 i i) ∧
      (∀ a : Wa, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → WeakTest a (L₀ a) ψ) ∧
      Function.Injective L₀ ∧
      (∀ (a : Wa) (y : Ya), (L a.val).1 = y.val.1 →
        (∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → WeakTest a y ψ) → L₀ a = y) ∧
      ∀ J : Ya →L[ℝ] Wa,
        (∀ y : Ya, (∑ i : Fin 4, (J y).val.val.2.2 i i) = y.val.1) →
        (∀ y : Ya, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → WeakTest (J y) y ψ) →
        L₀.comp J = ContinuousLinearMap.id ℝ Ya ∧
        J.comp L₀ = ContinuousLinearMap.id ℝ Wa := by
  intro Wa Ya
  let L₀ : Wa →L[ℝ] Ya :=
    (L.comp Wa.subtypeL).codRestrict Ya fun a => by
      change defect (L a.val) = 0
      rw [hDefect]
      exact hCompatible a.val
  have hValue (a : Wa) : (L₀ a).val = L a.val := rfl
  have hTest (a : Wa) (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) : WeakTest a (L₀ a) ψ := by
    have he := hGreen a.val ψ hψ
    change (∑ i : Fin 4, ∫ x, fderiv ℝ ψ x (b i) • a.val.val.2.1 i x ∂μ) =
      -(∫ x, ψ x • (L a.val).1 x ∂μ) - (∫ x : S, ψ (x : E4) • (L a.val).2.val.1 x ∂σ)
    exact green_formula_rearranged he
  have hKernel :=
    same_forward_kernel_is_zero Trace W avg defect hW hAvg hInjective L₀ hTest hApprox
  have hInject : Function.Injective L₀ := by
    intro a c h
    apply sub_eq_zero.mp
    apply hKernel
    rw [map_sub, h, sub_self]
  have hUnique :=
    scalar_tests_determine_the_same_trace Trace W avg defect hTrace L L₀ hValue hTest
  refine ⟨L₀, hValue, hLap, hTest, hInject, hUnique, ?_⟩
  intro J hJL hJT
  have hRight (y : Ya) : L₀ (J y) = y :=
    hUnique (J y) y ((hLap (J y).val).trans (hJL y)) (hJT y)
  constructor
  · apply ContinuousLinearMap.ext
    exact hRight
  · apply ContinuousLinearMap.ext
    intro a
    apply hInject
    exact hRight (L₀ a)

private theorem selected_forward_map (Trace : Submodule ℝ TraceAmbient)
    (W : Submodule ℝ Jets)
    (hTrace : (Trace : Set TraceAmbient) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] TraceGap (fun x : S => a.1 x)})
    (hComplete : CompleteSpace Trace)
    (hW : (W : Set Jets) = {a | (∀ i : Fin 4, weak a.1 (a.2.1 i) i) ∧
      (∀ i j : Fin 4, weak (a.2.1 i) (a.2.2 i j) j)}) :
    ∃ L : W →L[ℝ] U × Trace,
      (∀ a : W, (L a).1 = ∑ i : Fin 4, a.val.2.2 i i) ∧
      (∀ a : W, (∫ x : E4, (L a).1 x ∂μ) + (∫ x : S, (L a).2.val.1 x ∂σ) = 0) ∧
      ∀ (a : W) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
        (∫ x : E4, ψ x • (L a).1 x ∂μ) +
          (∑ i : Fin 4, ∫ x : E4, fderiv ℝ ψ x (b i) • a.val.2.1 i x ∂μ) =
          -(∫ x : S, ψ (x : E4) • (L a).2.val.1 x ∂σ) := by
  obtain ⟨_, _, _, L, _, _, _, hLap, _, hCompatible, hGreen⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SecondJetsHaveTheirActualForwardGreenTrace.the_same_unit_ball_p3_second_jets_have_their_actual_forward_green_trace Trace W hTrace hComplete hW
  exact ⟨L, hLap, hCompatible, hGreen⟩

private theorem smooth_approximation_p3 : ApproximationAt 3 := by
  have hp₂ : (2 : ℝ) ≤ 3 := by norm_num
  have hp₄ : (3 : ℝ) < 4 := by norm_num
  have hApprox : ApproximationAt (ENNReal.ofReal 3) := by
    refine Exists.elim (KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct.original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound (3 : ℝ) hp₂ hp₄) ?_
    intro C hC u g h
    exact (hC.2 u g h).2.2
  have hp : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
  rwa [hp] at hApprox

theorem the_same_unit_ball_p3_neumann_map_has_its_actual_two_sided_inverse :
let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let S := ↥(Metric.sphere (0 : E4) 1)
  let σ : Measure S := (volume : Measure E4).toSphere
  let B := Metric.ball (0 : E4) 1
  let μ := (volume : Measure E4).restrict B
  let b := S4StereographicMetric.basis
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let weak := fun (f g : U) (i : Fin 4) =>
    ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, (fderiv ℝ ψ x (b i)) • f x ∂μ)
  let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
  ∀ (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets),
    (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
    CompleteSpace Trace →
    (W : Set Jets) = {a | (∀ i : Fin 4, weak a.1 (a.2.1 i) i) ∧
      (∀ i j : Fin 4, weak (a.2.1 i) (a.2.2 i j) j)} →
    Function.Injective (fun a : W => a.val.1) →
    let Data := U × Trace
    ∀ (avg : W →L[ℝ] V) (defect : Data →L[ℝ] V),
      (∀ a : W, avg a = ((μ Set.univ).toReal)⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) →
      (∀ y : Data, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ x : S, y.2.val.1 x ∂σ)) →
      let Wa := LinearMap.ker avg.toLinearMap
      let Ya := LinearMap.ker defect.toLinearMap
      let Test := fun (a : Wa) (y : Ya) (ψ : E4 → ℝ) =>
        (∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (b i)) • a.val.val.2.1 i x ∂μ) =
          -(∫ x : E4, ψ x • y.val.1 x ∂μ) -
            (∫ x : S, ψ (x : E4) • y.val.2.val.1 x ∂σ)
      ∃ (L : W →L[ℝ] Data) (L₀ : Wa →L[ℝ] Ya),
        (∀ a : Wa, (L₀ a).val = L a.val) ∧
        (∀ a : W, (L a).1 = ∑ i : Fin 4, a.val.2.2 i i) ∧
        (∀ a : Wa, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → Test a (L₀ a) ψ) ∧
        Function.Injective L₀ ∧
        (∀ (a : Wa) (y : Ya), (L a.val).1 = y.val.1 →
          (∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → Test a y ψ) → L₀ a = y) ∧
        ∀ J : Ya →L[ℝ] Wa,
          (∀ y : Ya, (∑ i : Fin 4, (J y).val.val.2.2 i i) = y.val.1) →
          (∀ y : Ya, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → Test (J y) y ψ) →
          L₀.comp J = ContinuousLinearMap.id ℝ Ya ∧
          J.comp L₀ = ContinuousLinearMap.id ℝ Wa := by
  dsimp only
  intro Trace W hTrace hComplete hW hInjective avg defect hAvg hDefect
  have hT : (Trace : Set TraceAmbient) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] TraceGap (fun x : S => a.1 x)} := hTrace
  have hJ : (W : Set Jets) = {a | (∀ i : Fin 4, weak a.1 (a.2.1 i) i) ∧
      (∀ i j : Fin 4, weak (a.2.1 i) (a.2.2 i j) j)} := hW
  have hForward := selected_forward_map Trace W hT hComplete hJ
  obtain ⟨L, hLap, hCompatible, hGreen⟩ := hForward
  exact ⟨L, inverse_on_the_forward_graph Trace W avg defect hT hJ hInjective hAvg hDefect
    L hLap hCompatible hGreen smooth_approximation_p3⟩

#print axioms the_same_unit_ball_p3_neumann_map_has_its_actual_two_sided_inverse

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannMapHasItsActualTwoSidedInverse

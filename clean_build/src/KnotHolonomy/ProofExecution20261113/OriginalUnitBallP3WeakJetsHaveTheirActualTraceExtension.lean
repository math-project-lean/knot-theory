import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SmoothCoreHasItsActualGlobalTrace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff ENNReal NNReal Topology BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension

private abbrev E4 := S4StereographicMetric.E4
private abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev S := ↥(Metric.sphere (0 : E4) 1)
private abbrev σ : Measure S := (volume : Measure E4).toSphere
private abbrev B : Set E4 := Metric.ball (0 : E4) 1
private abbrev μ : Measure E4 := (volume : Measure E4).restrict B
private abbrev b := S4StereographicMetric.basis

local instance exponentThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance bulkFiniteMeasure : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private abbrev U := Lp V 3 μ
private abbrev B₀ := Lp V 3 σ
private abbrev B₁ := Lp V 3 (σ.prod σ)
private abbrev Bulk := U × (Fin 4 → U)
private abbrev dS (x y : S) : ℝ := Real.arccos (inner ℝ (x : E4) (y : E4))
private def gap (h : S → V) (q : S × S) : V :=
  ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
private abbrev direction (F : E4 → V) (i : Fin 4) (x : E4) : V := fderiv ℝ F x (b i)
private abbrev testDerivative (ψ : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ := fderiv ℝ ψ x (b i)
private def bulkWeak (a : Bulk) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) = -(∫ x : E4, testDerivative ψ i x • a.1 x ∂μ)
private def reads (F : E4 → V) (a : Bulk) : Prop :=
  (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] direction F i

private theorem derivative_continuous {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E4 → W} (h : ContDiff ℝ ∞ F) : Continuous (fderiv ℝ F) := by
  have h₁ : ContDiff ℝ 1 F := h.of_le (by simp)
  exact h₁.continuous_fderiv (by norm_num)


private theorem test_integrable {ψ : E4 → ℝ} (hψ : Continuous ψ)
    (hs : HasCompactSupport ψ) (a : U) : Integrable (fun x => ψ x • a x) μ := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hψ
  exact (Lp.memLp a).integrable (by norm_num) |>.bdd_smul
    C hψ.aestronglyMeasurable (ae_of_all _ hC)

private def testLinear (ψ : E4 → ℝ) (hψ : Continuous ψ) (hs : HasCompactSupport ψ) :
    U →ₗ[ℝ] V where
  toFun a := ∫ x : E4, ψ x • a x ∂μ
  map_add' a a' := by
    calc
      (∫ x : E4, ψ x • (a + a') x ∂μ) =
          ∫ x : E4, (ψ x • a x + ψ x • a' x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add a a'] with x hx
        change (a+a') x = a x + a' x at hx
        rw [hx, smul_add]
      _ = _ := integral_add (test_integrable hψ hs a) (test_integrable hψ hs a')
  map_smul' r a := by
    calc
      (∫ x : E4, ψ x • (r • a) x ∂μ) =
          ∫ x : E4, r • (ψ x • a x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r a] with x hx
        change (r • a) x = r • a x at hx
        rw [hx, smul_comm]
      _ = _ := integral_smul r _

private theorem weak_as_test (a : Bulk) (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (i : Fin 4) :
    ((∫ x : E4, ψ x • a.2 i x ∂μ) = -(∫ x : E4, testDerivative ψ i x • a.1 x ∂μ)) ↔
      testLinear ψ hψ.continuous hψc (a.2 i) =
        -testLinear (testDerivative ψ i)
          ((derivative_continuous hψ).clm_apply continuous_const) (hψc.fderiv_apply (𝕜 := ℝ) (b i)) a.1 :=
  Iff.rfl

private def weakSpace : Submodule ℝ Bulk where
  carrier := {a | bulkWeak a}
  zero_mem' := by
    intro ψ hψ hψc _ i
    apply (weak_as_test _ ψ hψ hψc i).2
    simp
  add_mem' := by
    intro a a' ha ha' ψ hψ hψc hs i
    apply (weak_as_test _ ψ hψ hψc i).2
    have hA := (weak_as_test a ψ hψ hψc i).1 (ha ψ hψ hψc hs i)
    have hA' := (weak_as_test a' ψ hψ hψc i).1 (ha' ψ hψ hψc hs i)
    simp only [Prod.snd_add, Pi.add_apply, Prod.fst_add, map_add, hA, hA', neg_add]
  smul_mem' := by
    intro r a ha ψ hψ hψc hs i
    apply (weak_as_test _ ψ hψ hψc i).2
    have hA := (weak_as_test a ψ hψ hψc i).1 (ha ψ hψ hψc hs i)
    change testLinear ψ hψ.continuous hψc (r • a.2 i) =
      -testLinear (testDerivative ψ i) ((derivative_continuous hψ).clm_apply continuous_const)
        (hψc.fderiv_apply (𝕜 := ℝ) (b i)) (r • a.1)
    rw [map_smul, map_smul, hA, smul_neg]

private theorem support_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E4 → W) (hf : ∀ x ∉ B, f x = 0) :
    (∫ x, f x ∂μ) = ∫ x, f x := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro x
  by_cases hx : x ∈ B
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx, hf x hx]

private theorem derivative_ibp (F : E4 → V) (hF : ContDiff ℝ ∞ F)
    (ψ : E4 → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ B) (i : Fin 4) :
    (∫ x : E4, ψ x • direction F i x ∂μ) =
      -(∫ x : E4, testDerivative ψ i x • F x ∂μ) := by
  have h₁ : Continuous (testDerivative ψ i) :=
    (derivative_continuous hψ).clm_apply continuous_const
  have h₂ : Continuous (direction F i) :=
    (derivative_continuous hF).clm_apply continuous_const
  have h₁c := hψc.fderiv_apply (𝕜 := ℝ) (b i)
  have hf'g : Integrable (fun x : E4 => testDerivative ψ i x • F x) volume :=
    (h₁.smul hF.continuous).integrable_of_hasCompactSupport h₁c.smul_right
  have hfg' : Integrable (fun x : E4 => ψ x • direction F i x) volume :=
    (hψ.continuous.smul h₂).integrable_of_hasCompactSupport hψc.smul_right
  have hfg : Integrable (fun x : E4 => ψ x • F x) volume :=
    (hψ.continuous.smul hF.continuous).integrable_of_hasCompactSupport hψc.smul_right
  rw [support_integral (fun x => ψ x • direction F i x), support_integral (fun x => testDerivative ψ i x • F x)]
  · exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hf'g hfg' hfg
      (fun x _ => hψ.differentiable (by simp) x) (fun x _ => hF.differentiable (by simp) x)
  · intro x hx
    have he : testDerivative ψ i x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hx (hs (tsupport_fderiv_apply_subset ℝ (b i) h))
    rw [he, zero_smul]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_smul]

private theorem smooth_has_weak_jet (F : E4 → V) (hF : ContDiff ℝ ∞ F) (hs : HasCompactSupport F) :
    ∃ a : weakSpace, reads F a.val := by
  have hFmem : MemLp F 3 μ := hF.continuous.memLp_of_hasCompactSupport hs
  have hDmem (i : Fin 4) : MemLp (direction F i) 3 μ :=
    ((derivative_continuous hF).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply (𝕜 := ℝ) (b i))
  let a : Bulk := (hFmem.toLp F, fun i => (hDmem i).toLp (direction F i))
  have hRead : reads F a := ⟨MemLp.coeFn_toLp hFmem, fun i => MemLp.coeFn_toLp (hDmem i)⟩
  refine ⟨⟨a, ?_⟩, hRead⟩
  intro ψ hψ hψc hψB i
  calc
    _ = ∫ x : E4, ψ x • direction F i x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hRead.2 i] with x hx
      change ψ x • a.2 i x = ψ x • direction F i x
      rw [hx]
    _ = -(∫ x : E4, testDerivative ψ i x • F x ∂μ) := derivative_ibp F hF ψ hψ hψc hψB i
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hRead.1] with x hx
      change testDerivative ψ i x • F x = testDerivative ψ i x • a.1 x
      rw [hx]


private def smoothEnergy (F : E4 → V) : ℝ :=
  ∫ x : E4, (‖F x‖ ^ 3 + ‖fderiv ℝ F x‖ ^ 3) ∂μ

private theorem integral_cube_eq_lpNorm {A W : Type*} [MeasurableSpace A] [NormedAddCommGroup W]
    (m : Measure A) (f : A → W) (hf : AEStronglyMeasurable f m) :
    (∫ x, ‖f x‖ ^ 3 ∂m) = lpNorm f 3 m ^ 3 := by
  have h : lpNorm f 3 m = (∫ x, ‖f x‖ ^ (3 : ℝ) ∂m) ^ ((3 : ℝ)⁻¹) := by
    simpa only [ENNReal.toReal_ofNat] using
      lpNorm_eq_integral_norm_rpow_toReal (p := (3 : ℝ≥0∞)) (by norm_num) (by norm_num) hf
  simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x => pow_nonneg (norm_nonneg (f x)) 3)]
  norm_num

private theorem norm_derivative_coordinates (L : E4 →L[ℝ] V) :
    ‖L‖ ≤ ∑ i : Fin 4, ‖L (b i)‖ := by
  let c := EuclideanSpace.basisFun (Fin 4) ℝ
  have hc (i : Fin 4) : c i = b i := EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg (L (b i)))
  intro v
  have hcoord (i : Fin 4) : ‖c.repr v i‖ ≤ ‖v‖ :=
    (PiLp.norm_apply_le (c.repr v) i).trans_eq (c.repr.norm_map v)
  calc
    ‖L v‖ = ‖∑ i : Fin 4, c.repr v i • L (b i)‖ := by
      nth_rw 1 [← c.sum_repr v]
      simp only [map_sum, map_smul, hc]
    _ ≤ ∑ i : Fin 4, ‖c.repr v i • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ‖v‖ * ‖L (b i)‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

private theorem derivativeLpNorm_le (F : E4 → V) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (a : Bulk) (ha : reads F a) : lpNorm (fun x : E4 => ‖fderiv ℝ F x‖) 3 μ ≤ 4 * ‖a‖ := by
  have hD := derivative_continuous hF
  let q (i : Fin 4) (x : E4) := ‖direction F i x‖
  have hq (i : Fin 4) : MemLp (q i) 3 μ := by
    exact (((hD.clm_apply continuous_const).memLp_of_hasCompactSupport
      (hFc.fderiv_apply (𝕜 := ℝ) (b i))) : MemLp (direction F i) 3 μ).norm
  have hm : MemLp (∑ i : Fin 4, q i) 3 μ := memLp_finsetSum' Finset.univ (fun i _ => hq i)
  have hlin (i : Fin 4) : lpNorm (q i) 3 μ = ‖a.2 i‖ := by
    have hrep : MemLp (direction F i) 3 μ := (Lp.memLp (a.2 i)).ae_eq (ha.2 i)
    rw [show lpNorm (q i) 3 μ = lpNorm (direction F i) 3 μ from lpNorm_norm hrep.aestronglyMeasurable _]
    unfold lpNorm
    rw [Lp.norm_def, eLpNorm_congr_ae (ha.2 i)]
  calc
    _ ≤ lpNorm (∑ i : Fin 4, q i) 3 μ := by
      apply lpNorm_mono_real hm
      intro x
      calc
        ‖(‖fderiv ℝ F x‖ : ℝ)‖ = ‖fderiv ℝ F x‖ :=
          Real.norm_of_nonneg (norm_nonneg (fderiv ℝ F x))
        _ ≤ (∑ i, q i) x := by
          simpa only [Finset.sum_apply, q, direction] using norm_derivative_coordinates (fderiv ℝ F x)
    _ ≤ ∑ i : Fin 4, lpNorm (q i) 3 μ := lpNorm_sum_le (fun i _ => hq i) (by norm_num)
    _ ≤ ∑ _ : Fin 4, ‖a‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [hlin]
      exact (norm_le_pi_norm a.2 i).trans (norm_snd_le a)
    _ = _ := by norm_num

private theorem integrable_norm_cube {W : Type*} [NormedAddCommGroup W] {f : E4 → W}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖ ^ 3) μ := by
  have hs : HasCompactSupport (fun x => ‖f x‖ ^ 3) :=
    hfc.comp_left (g := fun v : W => ‖v‖ ^ 3) (by simp)
  exact (hf.norm.pow 3).integrable_of_hasCompactSupport hs

private theorem smoothEnergy_eq (F : E4 → V) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    smoothEnergy F = lpNorm F 3 μ ^ 3 + lpNorm (fun x : E4 => ‖fderiv ℝ F x‖) 3 μ ^ 3 := by
  have hD := derivative_continuous hF
  have hjF := integrable_norm_cube (f := F) hF.continuous hFc
  have hjD := integrable_norm_cube (f := fderiv ℝ F) hD (hFc.fderiv (𝕜 := ℝ))
  have hNorm (x : E4) : ‖(‖fderiv ℝ F x‖ : ℝ)‖ = ‖fderiv ℝ F x‖ :=
    Real.norm_of_nonneg (norm_nonneg (fderiv ℝ F x))
  have hDcubed : (∫ x : E4, ‖fderiv ℝ F x‖ ^ 3 ∂μ) =
      lpNorm (fun x : E4 => ‖fderiv ℝ F x‖) 3 μ ^ 3 := by
    simpa only [hNorm] using
      integral_cube_eq_lpNorm μ (fun x : E4 => ‖fderiv ℝ F x‖) hD.norm.aestronglyMeasurable
  unfold smoothEnergy
  rw [integral_add hjF hjD, integral_cube_eq_lpNorm μ F hF.continuous.aestronglyMeasurable, hDcubed]

private theorem smoothEnergy_le (F : E4 → V) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (a : Bulk) (ha : reads F a) : smoothEnergy F ≤ 65 * ‖a‖ ^ 3 := by
  have hVal : lpNorm F 3 μ = ‖a.1‖ := by
    unfold lpNorm
    rw [Lp.norm_def, eLpNorm_congr_ae ha.1]
  rw [smoothEnergy_eq F hF hFc, hVal]
  calc
    _ ≤ ‖a‖ ^ 3 + (4 * ‖a‖) ^ 3 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg a.1) (norm_fst_le a) 3)
        (pow_le_pow_left₀ lpNorm_nonneg (derivativeLpNorm_le F hF hFc a ha) 3)
    _ = _ := by ring

private theorem norm_cube_trace (Trace : Submodule ℝ (B₀ × B₁)) (a : Trace) :
    ‖a‖ ^ 3 ≤ (∫ x : S, ‖a.val.1 x‖ ^ 3 ∂σ) + (∫ q : S × S, ‖a.val.2 q‖ ^ 3 ∂(σ.prod σ)) := by
  rw [integral_cube_eq_lpNorm _ _ (Lp.aestronglyMeasurable a.val.1),
    integral_cube_eq_lpNorm _ _ (Lp.aestronglyMeasurable a.val.2)]
  change (max ‖a.val.1‖ ‖a.val.2‖) ^ 3 ≤ ‖a.val.1‖ ^ 3 + ‖a.val.2‖ ^ 3
  rcases le_total ‖a.val.1‖ ‖a.val.2‖ with h | h
  · rw [max_eq_right h]
    linarith only [pow_nonneg (norm_nonneg a.val.1) 3]
  · rw [max_eq_left h]
    linarith only [pow_nonneg (norm_nonneg a.val.2) 3]


private theorem trace_boundary_norm_le (Trace : Submodule ℝ (B₀ × B₁)) (t : Trace)
    (C : ℝ) (hC : 0 < C) (F : E4 → V) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (a : Bulk) (ha : reads F a)
    (hBound : (∫ x : S, ‖t.val.1 x‖ ^ 3 ∂σ) + (∫ q : S × S, ‖t.val.2 q‖ ^ 3 ∂(σ.prod σ)) ≤
      C * smoothEnergy F) :
    ‖t‖ ≤ (65 * C + 1) * ‖a‖ := by
  let D := 65 * C + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hD3 : 65 * C ≤ D ^ 3 := by
    have h := pow_le_pow_right₀ hD1 (show (1 : ℕ) ≤ 3 by norm_num)
    rw [pow_one] at h
    exact (show 65 * C ≤ D by dsimp [D]; linarith).trans h
  have hpow : ‖t‖ ^ 3 ≤ (D * ‖a‖) ^ 3 := calc
    _ ≤ (∫ x : S, ‖t.val.1 x‖ ^ 3 ∂σ) + (∫ q : S × S, ‖t.val.2 q‖ ^ 3 ∂(σ.prod σ)) :=
      norm_cube_trace Trace t
    _ ≤ C * smoothEnergy F := hBound
    _ ≤ C * (65 * ‖a‖ ^ 3) := mul_le_mul_of_nonneg_left (smoothEnergy_le F hF hFc a ha) hC.le
    _ = (65 * C) * ‖a‖ ^ 3 := by ring
    _ ≤ D ^ 3 * ‖a‖ ^ 3 := mul_le_mul_of_nonneg_right hD3 (pow_nonneg (norm_nonneg a) 3)
    _ = _ := (mul_pow _ _ _).symm
  exact (pow_le_pow_iff_left₀ (norm_nonneg t) (mul_nonneg hD.le (norm_nonneg a))
    (by norm_num : (3 : ℕ) ≠ 0)).mp hpow

private theorem reads_add {F G : E4 → V} {a c : Bulk} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (ha : reads F a) (hc : reads G c) : reads (F + G) (a + c) := by
  constructor
  · change (fun x : E4 => (a.1 + c.1) x) =ᵐ[μ] (F + G)
    exact (Lp.coeFn_add a.1 c.1).trans (ha.1.add hc.1)
  · intro i
    change (fun x : E4 => (a.2 i + c.2 i) x) =ᵐ[μ] direction (F+G) i
    refine (Lp.coeFn_add (a.2 i) (c.2 i)).trans ?_
    filter_upwards [ha.2 i,hc.2 i] with x hx hx'
    change a.2 i x + c.2 i x = fderiv ℝ (F+G) x (b i)
    rw [hx, hx', fderiv_add (hF.differentiable (by simp) x) (hG.differentiable (by simp) x)]
    rfl

private theorem reads_smul {F : E4 → V} {a : Bulk} (hF : ContDiff ℝ ∞ F)
    (ha : reads F a) (r : ℝ) : reads (r • F) (r • a) := by
  constructor
  · change (fun x : E4 => (r • a.1) x) =ᵐ[μ] (r • F)
    refine (Lp.coeFn_smul r a.1).trans ?_
    filter_upwards [ha.1] with x hx
    change r • a.1 x = r • F x
    rw [hx]
  · intro i
    change (fun x : E4 => (r • a.2 i) x) =ᵐ[μ] direction (r • F) i
    refine (Lp.coeFn_smul r (a.2 i)).trans ?_
    filter_upwards [ha.2 i] with x hx
    change r • a.2 i x = fderiv ℝ (r • F) x (b i)
    rw [hx, fderiv_const_smul (hF.differentiable (by simp) x) r]
    rfl

private def smoothSpace : Submodule ℝ weakSpace where
  carrier := {a | ∃ F, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ reads F a.val}
  zero_mem' := by
    refine ⟨0, contDiff_const, ?_, ?_⟩
    · simp [HasCompactSupport, tsupport]
    · constructor
      · exact Lp.coeFn_zero V 3 μ
      · intro i
        change (fun x : E4 => (0 : U) x) =ᵐ[μ] direction 0 i
        have hz : direction (0 : E4 → V) i = 0 := by
          funext x
          change fderiv ℝ (Function.const E4 (0 : V)) x (b i) = 0
          simp only [fderiv_const]
          rfl
        rw [hz]
        exact Lp.coeFn_zero V 3 μ
  add_mem' := by
    rintro a c ⟨F,hF,hFc,ha⟩ ⟨G,hG,hGc,hc⟩
    exact ⟨F+G, hF.add hG, hFc.add hGc, reads_add hF hG ha hc⟩
  smul_mem' := by
    rintro r a ⟨F,hF,hFc,ha⟩
    exact ⟨r • F, hF.const_smul r, hFc.smul_left (f := fun _ : E4 => r), reads_smul hF ha r⟩

private theorem boundary_reads_unique {F G : E4 → V} {a : Bulk}
    (hF : Continuous F) (hG : Continuous G) (hFa : reads F a) (hGa : reads G a) :
    (fun x : S => F (x : E4)) = fun x : S => G (x : E4) := by
  have hB : EqOn F G B := Measure.eqOn_open_of_ae_eq (μ := volume)
    (hFa.1.symm.trans hGa.1) Metric.isOpen_ball hF.continuousOn hG.continuousOn
  have hc : EqOn F G (closure B) := hB.closure hF hG
  funext x
  apply hc
  rw [closure_ball (0 : E4) (by norm_num : (1 : ℝ) ≠ 0)]
  exact Metric.sphere_subset_closedBall x.property

private theorem gap_ae_congr {f g : S → V} (h : f =ᵐ[σ] g) : gap f =ᵐ[σ.prod σ] gap g := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h]
    with q h₁ h₂
  change f q.1 = g q.1 at h₁
  change f q.2 = g q.2 at h₂
  rw [gap, gap, h₁, h₂]

private def TraceGraph (Trace : Submodule ℝ (B₀ × B₁)) : Prop :=
  (Trace : Set (B₀ × B₁)) = {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)}

private def traceReads {Trace : Submodule ℝ (B₀ × B₁)} (a : Trace) (F : E4 → V) : Prop :=
  (fun x : S => a.val.1 x) =ᵐ[σ] (fun x : S => F (x : E4)) ∧
  (fun q : S × S => a.val.2 q) =ᵐ[σ.prod σ] gap (fun x : S => F (x : E4))

private theorem trace_eq_of_first {Trace : Submodule ℝ (B₀ × B₁)} (hT : TraceGraph Trace)
    (a c : Trace) (h : (fun x : S => a.val.1 x) =ᵐ[σ] fun x : S => c.val.1 x) : a = c := by
  have ha := a.property
  have hc := c.property
  change a.val ∈ (Trace : Set (B₀ × B₁)) at ha
  change c.val ∈ (Trace : Set (B₀ × B₁)) at hc
  rw [show (Trace : Set (B₀ × B₁)) = _ from hT] at ha hc
  change (fun q : S × S => a.val.2 q) =ᵐ[σ.prod σ] gap (fun x => a.val.1 x) at ha
  change (fun q : S × S => c.val.2 q) =ᵐ[σ.prod σ] gap (fun x => c.val.1 x) at hc
  exact Subtype.ext (Prod.ext (Lp.ext h) (Lp.ext (ha.trans ((gap_ae_congr h).trans hc.symm))))

private theorem trace_add_of_first {Trace : Submodule ℝ (B₀ × B₁)} (hT : TraceGraph Trace)
    {a c t : Trace} {f g : S → V}
    (ha : (fun x : S => a.val.1 x) =ᵐ[σ] f)
    (hc : (fun x : S => c.val.1 x) =ᵐ[σ] g)
    (ht : (fun x : S => t.val.1 x) =ᵐ[σ] (fun x => f x + g x)) :
    t = a + c := by
  apply trace_eq_of_first hT
  filter_upwards [ht, ha, hc, Lp.coeFn_add a.val.1 c.val.1] with x htₓ haₓ hcₓ hAdd
  change t.val.1 x = (a.val.1 + c.val.1) x
  change (a.val.1 + c.val.1) x = a.val.1 x + c.val.1 x at hAdd
  rw [htₓ, hAdd, haₓ, hcₓ]

private theorem trace_smul_of_first {Trace : Submodule ℝ (B₀ × B₁)} (hT : TraceGraph Trace)
    {a t : Trace} {f : S → V} (r : ℝ)
    (ha : (fun x : S => a.val.1 x) =ᵐ[σ] f)
    (ht : (fun x : S => t.val.1 x) =ᵐ[σ] (fun x => r • f x)) :
    t = r • a := by
  apply trace_eq_of_first hT
  filter_upwards [ht, ha, Lp.coeFn_smul r a.val.1] with x htₓ haₓ hMul
  change t.val.1 x = (r • a.val.1) x
  change (r • a.val.1) x = r • a.val.1 x at hMul
  rw [htₓ, hMul, haₓ]

private theorem smooth_trace_linear (Trace : Submodule ℝ (B₀ × B₁)) (hT : TraceGraph Trace)
    (C : ℝ) (hC : 0 < C)
    (hsmooth : ∀ F : E4 → V, ContDiff ℝ ∞ F →
      ∃ a : Trace, traceReads a F ∧
        (∫ x : S, ‖a.val.1 x‖ ^ 3 ∂σ) + (∫ q : S × S, ‖a.val.2 q‖ ^ 3 ∂(σ.prod σ)) ≤ C * smoothEnergy F) :
    ∃ (T : smoothSpace →L[ℝ] Trace) (D : ℝ), 0 < D ∧
      (∀ a, ‖T a‖ ≤ D * ‖a‖) ∧
      ∀ (F : E4 → V) (a : smoothSpace), ContDiff ℝ ∞ F → reads F a.val.val → traceReads (T a) F := by
  classical
  have hSelect (a : smoothSpace) : ∃ F, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ reads F a.val.val :=
    a.property
  let F (a : smoothSpace) : E4 → V := (hSelect a).choose
  have hF (a : smoothSpace) : ContDiff ℝ ∞ (F a) := (hSelect a).choose_spec.1
  have hFc (a : smoothSpace) : HasCompactSupport (F a) := (hSelect a).choose_spec.2.1
  have hFa (a : smoothSpace) : reads (F a) a.val.val := (hSelect a).choose_spec.2.2
  let T (a : smoothSpace) : Trace := (hsmooth (F a) (hF a)).choose
  have hTr (a : smoothSpace) : traceReads (T a) (F a) := (hsmooth (F a) (hF a)).choose_spec.1
  have hTbound (a : smoothSpace) :=
    (hsmooth (F a) (hF a)).choose_spec.2
  have hRead (G : E4 → V) (a : smoothSpace) (hG : ContDiff ℝ ∞ G)
      (hGa : reads G a.val.val) : traceReads (T a) G := by
    have heq := boundary_reads_unique (hF a).continuous hG.continuous (hFa a) hGa
    simpa only [traceReads, heq] using hTr a
  let linear : smoothSpace →ₗ[ℝ] Trace :=
    { toFun := T
      map_add' := fun a c =>
        trace_add_of_first hT (hTr a).1 (hTr c).1
          (hRead (F a + F c) (a+c) ((hF a).add (hF c))
            (reads_add (hF a) (hF c) (hFa a) (hFa c))).1
      map_smul' := fun r a =>
        trace_smul_of_first hT r (hTr a).1
          (hRead (r • F a) (r • a) ((hF a).const_smul r)
            (reads_smul (hF a) (hFa a) r)).1 }
  let D := 65 * C + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hBound (a : smoothSpace) : ‖linear a‖ ≤ D * ‖a‖ := by
    change ‖T a‖ ≤ (65 * C + 1) * ‖a.val.val‖
    exact trace_boundary_norm_le Trace (T a) C hC (F a) (hF a) (hFc a)
      a.val.val (hFa a) (hTbound a)
  let result : smoothSpace →L[ℝ] Trace :=
    { toLinearMap := linear
      cont := by
        exact AddMonoidHomClass.continuous_of_bound linear D hBound }
  have result_eq (a : smoothSpace) : result a = T a := rfl
  have result_bound (a : smoothSpace) : ‖result a‖ ≤ D * ‖a‖ := hBound a
  have result_reads (G : E4 → V) (a : smoothSpace) (hG : ContDiff ℝ ∞ G)
      (hGa : reads G a.val.val) : traceReads (result a) G := by
    rw [result_eq]
    exact hRead G a hG hGa
  exact ⟨result, D, hD, result_bound, result_reads⟩


private def ApproximationAt (p : ℝ≥0∞) : Prop :=
  ∀ (u : Lp V p μ) (g : Fin 4 → Lp V p μ),
    (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, ψ x • g i x ∂μ) = -(∫ x : E4, testDerivative ψ i x • u x ∂μ)) →
    ∃ F : ℕ → E4 → V,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      Tendsto (fun n => eLpNorm (fun x => F n x - u x) p μ) atTop (𝓝 0) ∧
      ∀ i : Fin 4, Tendsto (fun n => eLpNorm (fun x => direction (F n) i x - g i x) p μ) atTop (𝓝 0)

private theorem jet_convergence (a : weakSpace) (F : ℕ → E4 → V) (A : ℕ → weakSpace)
    (hRead : ∀ n, reads (F n) (A n).val)
    (hVal : Tendsto (fun n => eLpNorm (fun x => F n x - a.val.1 x) 3 μ) atTop (𝓝 0))
    (hDeriv : ∀ i : Fin 4, Tendsto (fun n => eLpNorm (fun x => direction (F n) i x - a.val.2 i x) 3 μ)
      atTop (𝓝 0)) :
    Tendsto A atTop (𝓝 a) := by
  have hv : Tendsto (fun n => (A n).val.1) atTop (𝓝 a.val.1) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    have hdist (n : ℕ) : edist (A n).val.1 a.val.1 = eLpNorm (fun x => F n x - a.val.1 x) 3 μ := by
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae ((hRead n).1.sub EventuallyEq.rfl)
    simpa only [hdist] using hVal
  have hd (i : Fin 4) : Tendsto (fun n => (A n).val.2 i) atTop (𝓝 (a.val.2 i)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    have hdist (n : ℕ) : edist ((A n).val.2 i) (a.val.2 i) =
        eLpNorm (fun x => direction (F n) i x - a.val.2 i x) 3 μ := by
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae (((hRead n).2 i).sub EventuallyEq.rfl)
    simpa only [hdist] using hDeriv i
  exact tendsto_subtype_rng.mpr (hv.prodMk_nhds (tendsto_pi_nhds.mpr hd))


private theorem bounded_linear_functions_extend {A B C : Type*}
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]
    (f : A → C) (j : A → B) (D : ℝ)
    (hfadd : ∀ a b, f (a + b) = f a + f b)
    (hfsmul : ∀ (r : ℝ) a, f (r • a) = r • f a)
    (hjadd : ∀ a b, j (a + b) = j a + j b)
    (hjsmul : ∀ (r : ℝ) a, j (r • a) = r • j a)
    (hDense : DenseRange j) (hBound : ∀ a, ‖f a‖ ≤ D * ‖j a‖) :
    ∃ g : B → C, Continuous g ∧
      (∀ x y, g (x + y) = g x + g y) ∧
      (∀ (r : ℝ) x, g (r • x) = r • g x) ∧
      (∀ x, ‖g x‖ ≤ D * ‖x‖) ∧ (∀ a, g (j a) = f a) := by
  let fₗ : A →ₗ[ℝ] C := { toFun := f, map_add' := hfadd, map_smul' := hfsmul }
  let jₗ : A →ₗ[ℝ] B := { toFun := j, map_add' := hjadd, map_smul' := hjsmul }
  let g : B →L[ℝ] C := fₗ.extendOfNorm jₗ
  have hDenseₗ : DenseRange jₗ := hDense
  have hBoundₗ (a : A) : ‖fₗ a‖ ≤ D * ‖jₗ a‖ := hBound a
  have hgBound (x : B) : ‖g x‖ ≤ D * ‖x‖ :=
    LinearMap.norm_extendOfNorm_apply_le (f := fₗ) (e := jₗ) hDenseₗ D hBoundₗ x
  have hgAt (a : A) : g (j a) = f a :=
    LinearMap.extendOfNorm_eq (f := fₗ) (e := jₗ) hDenseₗ ⟨D, hBoundₗ⟩ a
  exact ⟨g, g.continuous, g.map_add, g.map_smul, hgBound, hgAt⟩

theorem the_same_unit_ball_p3_weak_jets_have_their_actual_trace_extension :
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
  let weak := fun (a : U × (Fin 4 → U)) =>
    ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
        -(∫ x : E4, (fderiv ℝ ψ x (b i)) • a.1 x ∂μ)
  let agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  ∀ (Trace : Submodule ℝ (B₀ × B₁)),
    (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
    CompleteSpace Trace →
    ∃ X : Submodule ℝ (U × (Fin 4 → U)),
      (X : Set (U × (Fin 4 → U))) = {a | weak a} ∧
      ∃ (tr : X →L[ℝ] Trace) (C : ℝ), 0 < C ∧ ‖tr‖ ≤ C ∧
        (∀ F : E4 → V, ContDiff ℝ ∞ F → HasCompactSupport F →
          ∃ a : X, agrees F a.val) ∧
        (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
          (fun x : S => (tr a).val.1 x) =ᵐ[σ] (fun x : S => F (x : E4)) ∧
          (fun q : S × S => (tr a).val.2 q) =ᵐ[σ.prod σ] gap (fun x : S => F (x : E4))) ∧
        (∀ a : X, ∃ (F : ℕ → E4 → V) (approximants : ℕ → X),
          (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ agrees (F n) (approximants n).val) ∧
          Tendsto approximants atTop (nhds a) ∧ Tendsto (fun n => tr (approximants n)) atTop (nhds (tr a))) ∧
        ∀ tr' : X →L[ℝ] Trace,
          (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
            (fun x : S => (tr' a).val.1 x) =ᵐ[σ] (fun x : S => F (x : E4))) →
          tr' = tr := by
  dsimp only
  intro Trace hGraph hComplete
  let _ : CompleteSpace Trace := hComplete
  have hT : TraceGraph Trace := hGraph
  obtain ⟨C, hC, hS⟩ := OriginalUnitBallP3SmoothCoreHasItsActualGlobalTrace.the_same_unit_ball_p3_smooth_core_has_its_actual_global_trace V Trace hGraph
  have hsmooth (F : E4 → V) (hF : ContDiff ℝ ∞ F) :
      ∃ a : Trace, traceReads a F ∧
        (∫ x : S, ‖a.val.1 x‖ ^ 3 ∂σ) + (∫ q : S × S, ‖a.val.2 q‖ ^ 3 ∂(σ.prod σ)) ≤ C * smoothEnergy F := by
    have h₁ : ContDiff ℝ 1 F := hF.of_le (by simp)
    specialize hS F h₁
    dsimp only at hS
    obtain ⟨a, ha, _⟩ := hS.2.2
    exact ⟨a, ⟨ha.1, ha.2.1⟩, ha.2.2⟩
  obtain ⟨T, D, hD, hTbound, hTread⟩ := smooth_trace_linear Trace hT C hC hsmooth
  have hp₂ : (2 : ℝ) ≤ 3 := by norm_num
  have hp₄ : (3 : ℝ) < 4 := by norm_num
  have hDensity : ApproximationAt (ENNReal.ofReal 3) := by
    refine Exists.elim (OriginalCompactAdjointSobolevCoulombProduct.original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound (3 : ℝ) hp₂ hp₄) ?_
    intro C hC u g h
    exact (hC.2 u g h).2.2
  have hp : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
  rw [hp] at hDensity
  have hApprox (a : weakSpace) :
      ∃ (F : ℕ → E4 → V) (A : ℕ → weakSpace),
        (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ reads (F n) (A n).val) ∧
        Tendsto A atTop (𝓝 a) := by
    obtain ⟨F, hF, hv, hd⟩ := hDensity a.val.1 a.val.2 a.property
    choose A hA using (fun n => smooth_has_weak_jet (F n) (hF n).1 (hF n).2)
    exact ⟨F, A, fun n => ⟨(hF n).1, (hF n).2, hA n⟩, jet_convergence a F A hA hv hd⟩
  let e : smoothSpace →ₗ[ℝ] weakSpace := smoothSpace.subtype
  have heDense : DenseRange e := by
    intro a
    obtain ⟨F, A, hF, hA⟩ := hApprox a
    apply mem_closure_of_tendsto hA
    exact Eventually.of_forall fun n => ⟨⟨A n, ⟨F n, hF n⟩⟩, rfl⟩
  have hNorm (a : smoothSpace) : ‖T.toLinearMap a‖ ≤ D * ‖e a‖ := hTbound a
  have hExtension :
      ∃ g : weakSpace → Trace, Continuous g ∧
        (∀ x y, g (x + y) = g x + g y) ∧
        (∀ (r : ℝ) x, g (r • x) = r • g x) ∧
        (∀ x, ‖g x‖ ≤ D * ‖x‖) ∧ (∀ a : smoothSpace, g (e a) = T a) :=
    bounded_linear_functions_extend (fun a : smoothSpace => T a) (fun a : smoothSpace => e a) D
      T.map_add T.map_smul e.map_add e.map_smul heDense hNorm
  obtain ⟨g, hgCont, hgAdd, hgSmul, hgBound, hgAt⟩ := hExtension
  let tr : weakSpace →L[ℝ] Trace :=
    { toFun := g, map_add' := hgAdd, map_smul' := hgSmul, cont := hgCont }
  have hTrAt (a : smoothSpace) : tr (e a) = T a := hgAt a
  have hTrnorm : ‖tr‖ ≤ D :=
    ContinuousLinearMap.opNorm_le_bound tr hD.le hgBound
  have hTrRead (F : E4 → V) (a : weakSpace) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
      (ha : reads F a.val) : traceReads (tr a) F := by
    let u : smoothSpace := ⟨a, ⟨F, hF, hFc, ha⟩⟩
    have h : tr a = T u := hTrAt u
    rw [h]
    exact hTread F u hF ha
  refine ⟨weakSpace, rfl, tr, D, hD, hTrnorm, smooth_has_weak_jet, hTrRead, ?_, ?_⟩
  · intro a
    obtain ⟨F, A, hF, hA⟩ := hApprox a
    exact ⟨F, A, hF, hA, (tr.continuous.tendsto a).comp hA⟩
  · intro tr' htr'
    have heq : (fun a : weakSpace => tr' a) = fun a => tr a := by
      apply heDense.equalizer tr'.continuous tr.continuous
      funext a
      change tr' a.val = tr (e a)
      rw [hTrAt a]
      obtain ⟨F, hF, hFc, ha⟩ := a.property
      apply trace_eq_of_first hT
      exact (htr' F a.val hF hFc ha).trans (hTread F a hF ha).1.symm
    exact ContinuousLinearMap.ext (congrFun heq)

#print axioms the_same_unit_ball_p3_weak_jets_have_their_actual_trace_extension

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension

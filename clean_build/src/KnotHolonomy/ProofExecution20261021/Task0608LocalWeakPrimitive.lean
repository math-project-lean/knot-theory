import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
Shared local weak primitive implementation draft for original Phi.
The fixed closed private WL1 and public WL2 propositions have candidate proof
bodies below. All construction/body/API bindings remain TC UNKNOWN pending
the Root whole-source model/contract gate and registered strict validation.
The copied C1/homotopy blocks come from the unregistered Phi draft and retain
TC UNKNOWN. They are not accepted parent proofs.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000
open Set MeasureTheory Metric Filter Function
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace Convolution Interval

namespace KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive

abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
abbrev HSU2 : Type :=
  KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2

noncomputable def ballMean (r : ℝ) (q : R3 → HSU2) : HSU2 :=
  ((volume (ball (0 : R3) r)).toReal)⁻¹ • ∫ x in ball (0 : R3) r, q x

private theorem R3_actual_rfl : R3 = EuclideanSpace ℝ (Fin 3) := rfl
private theorem HSU2_actual_rfl : HSU2 =
    KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2 := rfl
private theorem ballMean_actual_rfl (r : ℝ) (q : R3 → HSU2) :
    ballMean r q =
      ((volume (Metric.ball (0 : R3) r)).toReal)⁻¹ •
        ∫ x in Metric.ball (0 : R3) r, q x := rfl

namespace KPhiLocalPrimitive
open Set MeasureTheory Metric
open scoped Topology ContDiff

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

private abbrev HSU2 : Type :=
  KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2

private abbrev OneForm : Type := R3 → R3 →L[ℝ] HSU2

/-- The actual straight-segment homotopy expression, with the genuine target. -/
private noncomputable def segmentPrimitive («ω» : OneForm) (c : R3) : R3 → HSU2 :=
  fun b => curveIntegral «ω» (Path.segment c b)

/-- The segment expression is the pointwise radial interval integral. -/
private theorem segmentPrimitive_eq_intervalIntegral («ω» : OneForm) (c b : R3) :
    segmentPrimitive «ω» c b =
      ∫ t in (0 : ℝ)..1, «ω» (AffineMap.lineMap c b t) (b - c) := by
  exact curveIntegral_segment «ω» c b

/--
A closed smooth-intermediate helper for the explicit segment primitive.
The smoothness and symmetry inputs belong to the mollified intermediate form;
they are not added to the original weak L² theorem.
-/
private theorem segmentPrimitive_hasFDerivAt_on_ball
    («ω» : OneForm) (dω : R3 → R3 →L[ℝ] R3 →L[ℝ] HSU2)
    (c : R3) (R : ℝ) (hR : 0 < R)
    (hω : ∀ x ∈ ball c R, HasFDerivAt «ω» (dω x) x)
    (hdω : ∀ x ∈ ball c R, ∀ v w : R3, dω x v w = dω x w v)
    {b : R3} (hb : b ∈ ball c R) :
    HasFDerivAt (segmentPrimitive «ω» c) («ω» b) b := by
  have hc : c ∈ ball c R := by
    simpa only [mem_ball, dist_self] using hR
  have hwithin :
      HasFDerivWithinAt (segmentPrimitive «ω» c) («ω» b) (ball c R) b := by
    exact (convex_ball c R).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
        (fun x hx => (hω x hx).hasFDerivWithinAt)
        (fun x hx v _ w _ => hdω x hx v w) hc hb
  exact hwithin.hasFDerivAt (isOpen_ball.mem_nhds hb)

/-- Direct consumption of the pinned public smooth Poincare API. -/
private theorem smoothClosed_exists_primitive_on_ball
    («ω» : OneForm) (c : R3) (R : ℝ)
    (hω : DifferentiableOn ℝ «ω» (ball c R))
    (hdω : ∀ x ∈ ball c R, ∀ v w : R3,
      fderiv ℝ «ω» x v w = fderiv ℝ «ω» x w v) :
    ∃ q : R3 → HSU2, ∀ x ∈ ball c R, HasFDerivAt q («ω» x) x := by
  exact (convex_ball c R).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_ball hω hdω

/--
The literal ball mean. Its definition alone asserts neither integrability nor
an L² estimate.
-/
private noncomputable def ballMean (r : ℝ) (q : R3 → HSU2) : HSU2 :=
  ((volume (ball (0 : R3) r)).toReal)⁻¹ •
    ∫ x in ball (0 : R3) r, q x

/-- The fixed mean normalization of the genuine segment primitive. -/
private noncomputable def meanNormalizedSegmentPrimitive («ω» : OneForm) (r : ℝ) :
    R3 → HSU2 :=
  fun x => segmentPrimitive «ω» 0 x - ballMean r (segmentPrimitive «ω» 0)
end KPhiLocalPrimitive

namespace KPhiMeanPoincare
open Set MeasureTheory

private theorem meanPoincare_integral_norm_sq
    {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} [IsFiniteMeasure μ]
    (a : α → E) (ha : Integrable a μ)
    (haSq : Integrable (fun x => ‖a x‖ ^ 2) μ) :
    ‖∫ x, a x ∂μ‖ ^ 2 ≤
      (μ Set.univ).toReal * ∫ x, ‖a x‖ ^ 2 ∂μ := by
  let I : ℝ := ∫ x, ‖a x‖ ^ 2 ∂μ
  let V : ℝ := (μ Set.univ).toReal
  have hI : 0 ≤ I := integral_nonneg (fun x => sq_nonneg ‖a x‖)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have ham : AEStronglyMeasurable (fun x => ‖a x‖) μ :=
    ha.aestronglyMeasurable.norm
  have ha2 : MemLp (fun x => ‖a x‖) 2 μ :=
    (memLp_two_iff_integrable_sq ham).2 haSq
  have hone2 : MemLp (fun _ : α => (1 : ℝ)) 2 μ := memLp_const 1
  have h22 : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have hCS :
      (∫ x, ‖a x‖ ∂μ) ≤
        (∫ x, ‖a x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ _ : α, (1 : ℝ) ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
    simpa only [Real.rpow_two, mul_one] using
      (integral_mul_le_Lp_mul_Lq_of_nonneg h22
        (Filter.Eventually.of_forall (fun x => norm_nonneg (a x)))
        (Filter.Eventually.of_forall (fun _ : α => zero_le_one))
        (by simpa using ha2) (by simpa using hone2))
  have honeIntegral : (∫ _ : α, (1 : ℝ) ^ 2 ∂μ) = V := by
    simp [V, Measure.real]
  rw [honeIntegral] at hCS
  have hCSroot : (∫ x, ‖a x‖ ∂μ) ≤ Real.sqrt I * Real.sqrt V := by
    calc
      (∫ x, ‖a x‖ ∂μ) ≤ I ^ (1 / (2 : ℝ)) * V ^ (1 / (2 : ℝ)) := hCS
      _ = Real.sqrt I * Real.sqrt V :=
        congrArg₂ (fun x y : ℝ => x * y)
          (Real.sqrt_eq_rpow I).symm (Real.sqrt_eq_rpow V).symm
  have hN : ‖∫ x, a x ∂μ‖ ≤ Real.sqrt I * Real.sqrt V :=
    (MeasureTheory.norm_integral_le_integral_norm a).trans hCSroot
  have hroot : 0 ≤ Real.sqrt I * Real.sqrt V :=
    mul_nonneg (Real.sqrt_nonneg I) (Real.sqrt_nonneg V)
  have hfactor :
      0 ≤ (Real.sqrt I * Real.sqrt V - ‖∫ x, a x ∂μ‖) *
        (Real.sqrt I * Real.sqrt V + ‖∫ x, a x ∂μ‖) :=
    mul_nonneg (sub_nonneg.mpr hN) (add_nonneg hroot (norm_nonneg _))
  calc
    ‖∫ x, a x ∂μ‖ ^ 2 ≤ (Real.sqrt I * Real.sqrt V) ^ 2 := by
      nlinarith [hfactor]
    _ = I * V := by rw [mul_pow, Real.sq_sqrt hI, Real.sq_sqrt hV]
    _ = (μ Set.univ).toReal * ∫ x, ‖a x‖ ^ 2 ∂μ := by
      dsimp [I, V]
      ring

private theorem meanPoincare_pointwise_mean_sq
    {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} [IsFiniteMeasure μ]
    (q : α → E) (x : α) (hV : 0 < (μ Set.univ).toReal)
    (hq : Integrable q μ)
    (hSq : Integrable (fun y => ‖q x - q y‖ ^ 2) μ) :
    ‖q x - (μ Set.univ).toReal⁻¹ • (∫ y, q y ∂μ)‖ ^ 2 ≤
      (μ Set.univ).toReal⁻¹ * ∫ y, ‖q x - q y‖ ^ 2 ∂μ := by
  let V : ℝ := (μ Set.univ).toReal
  let I : ℝ := ∫ y, ‖q x - q y‖ ^ 2 ∂μ
  let a : α → E := fun y => q x - q y
  have hVpos : 0 < V := hV
  have hVne : V ≠ 0 := ne_of_gt hVpos
  have hconst : Integrable (fun _ : α => q x) μ := integrable_const _
  have ha : Integrable a μ := hconst.sub hq
  have hIntegral : (∫ y, a y ∂μ) = V • q x - ∫ y, q y ∂μ := by
    change (∫ y, q x - q y ∂μ) = V • q x - ∫ y, q y ∂μ
    rw [integral_sub hconst hq, integral_const]
    simp only [V, Measure.real]
  have hMean : q x - V⁻¹ • (∫ y, q y ∂μ) = V⁻¹ • (∫ y, a y ∂μ) := by
    rw [hIntegral, smul_sub, ← mul_smul, inv_mul_cancel₀ hVne, one_smul]
  have hCS : ‖∫ y, a y ∂μ‖ ^ 2 ≤ V * I :=
    meanPoincare_integral_norm_sq a ha hSq
  calc
    ‖q x - V⁻¹ • (∫ y, q y ∂μ)‖ ^ 2 =
        (V⁻¹) ^ 2 * ‖∫ y, a y ∂μ‖ ^ 2 := by
      rw [hMean, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hVpos), mul_pow]
    _ ≤ (V⁻¹) ^ 2 * (V * I) :=
      mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ = V⁻¹ * I := by
      field_simp [hVne] <;> ring

private theorem meanPoincare_c1_ball_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : ℝ) (q : EuclideanSpace ℝ (Fin 3) → E) (hq : ContDiff ℝ 1 q) :
    IntegrableOn q (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume ∧
      IntegrableOn (fun x => ‖q x‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume := by
  have hqClosed :
      IntegrableOn q (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) volume :=
    hq.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hSqClosed :
      IntegrableOn (fun x => ‖q x‖ ^ 2)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) volume :=
    (hq.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  exact ⟨hqClosed.mono_set Metric.ball_subset_closedBall,
    hSqClosed.mono_set Metric.ball_subset_closedBall⟩

private theorem meanPoincare_geometry_constants (R : ℝ) (hR : 0 < R) :
    (∀ x y : EuclideanSpace ℝ (Fin 3),
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R →
      y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R →
      ‖x - y‖ ^ 2 ≤ 4 * R ^ 2) ∧
    (∀ t : ℝ, (1 / 2 : ℝ) ≤ t → (t ^ 3)⁻¹ ≤ 8) ∧
    (∀ t : ℝ, t ≤ (1 / 2 : ℝ) → ((1 - t) ^ 3)⁻¹ ≤ 8) ∧
    0 ≤ 32 * R ^ 2 := by
  have hJac : ∀ s : ℝ, (1 / 2 : ℝ) ≤ s → (s ^ 3)⁻¹ ≤ 8 := by
    intro s hs
    have hspos : 0 < s := by linarith
    have hpoly : 0 ≤ s * s + s / 2 + 1 / 4 := by
      nlinarith [sq_nonneg s]
    have hfactor : 0 ≤ (s - 1 / 2) * (s * s + s / 2 + 1 / 4) :=
      mul_nonneg (sub_nonneg.mpr hs) hpoly
    have hcube : (1 / 8 : ℝ) ≤ s ^ 3 := by nlinarith [hfactor]
    have hInv : 0 ≤ (s ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg hspos.le 3)
    have hscaled := mul_le_mul_of_nonneg_right hcube hInv
    rw [mul_inv_cancel₀ (ne_of_gt (pow_pos hspos 3))] at hscaled
    nlinarith [hscaled]
  refine ⟨?_, hJac, ?_, mul_nonneg (by norm_num) (sq_nonneg R)⟩
  · intro x y hx hy
    have hxNorm : ‖x‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hyNorm : ‖y‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    have hxy : ‖x - y‖ ≤ 2 * R := by
      calc
        ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ R + R := add_le_add hxNorm.le hyNorm.le
        _ = 2 * R := by ring
    have hfactor : 0 ≤ (2 * R - ‖x - y‖) * (2 * R + ‖x - y‖) :=
      mul_nonneg (sub_nonneg.mpr hxy)
        (add_nonneg (mul_nonneg (by norm_num) hR.le) (norm_nonneg _))
    nlinarith [hfactor]
  · intro t ht
    apply hJac (1 - t)
    linarith


private theorem meanFTC_segment_of_global_C1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : EuclideanSpace ℝ (Fin 3) → E) (hq : ContDiff ℝ 1 q)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    (Continuous (fun t : ℝ =>
      (fderiv ℝ q ((1 - t) • x + t • y)) (y - x))) ∧
    IntervalIntegrable (fun t : ℝ =>
      (fderiv ℝ q ((1 - t) • x + t • y)) (y - x)) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1,
      (fderiv ℝ q ((1 - t) • x + t • y)) (y - x)) = q y - q x := by
  have hgammaC : Continuous (fun t : ℝ => (1 - t) • x + t • y) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hgammaD (t : ℝ) :
      HasDerivAt (fun s : ℝ => (1 - s) • x + s • y) (y - x) t := by
    simpa only [zero_sub, zero_add, one_smul, neg_one_smul, sub_eq_add_neg, add_comm] using
      ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).smul_const x).fun_add
        ((hasDerivAt_id' t).smul_const y))
  have hqDiff : Differentiable ℝ q := hq.differentiable (by norm_num)
  have hlineD (t : ℝ) :
      HasDerivAt (fun s : ℝ => q ((1 - s) • x + s • y))
        ((fderiv ℝ q ((1 - t) • x + t • y)) (y - x)) t :=
    (hqDiff ((1 - t) • x + t • y)).hasFDerivAt.comp_hasDerivAt t (hgammaD t)
  have hDerivativeC : Continuous (fun t : ℝ =>
      (fderiv ℝ q ((1 - t) • x + t • y)) (y - x)) :=
    (hq.continuous_fderiv_apply (by norm_num)).comp
      (hgammaC.prodMk continuous_const)
  have hDerivativeInt : IntervalIntegrable (fun t : ℝ =>
      (fderiv ℝ q ((1 - t) • x + t • y)) (y - x)) volume 0 1 :=
    hDerivativeC.intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1)
    (hq.continuous.comp hgammaC).continuousOn
    (fun t _ => hlineD t) hDerivativeInt
  refine ⟨hDerivativeC, hDerivativeInt, ?_⟩
  simpa only [Function.comp_apply, sub_zero, sub_self, one_smul, zero_smul,
    zero_add, add_zero] using hFTC

private theorem meanFTC_line_energy_closed_box
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : ℝ) (q : EuclideanSpace ℝ (Fin 3) → E) (hq : ContDiff ℝ 1 q) :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R
    let μB : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict B
    let μT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc (0 : ℝ) 1)
    let energy := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ =>
      ‖fderiv ℝ q ((1 - p.2.2) • p.1 + p.2.2 • p.2.1)‖ ^ 2
    Continuous energy ∧
      (∃ C : ℝ, 0 ≤ C ∧
        Integrable (fun _ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ => C)
          (μB.prod (μB.prod μT)) ∧
        ∀ p ∈ S, energy p ≤ C) ∧
      IntegrableOn energy S (μB.prod (μB.prod μT)) := by
  dsimp only
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R
  let μB : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict B
  let μT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ Icc (0 : ℝ) 1)
  let energy := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ =>
    ‖fderiv ℝ q ((1 - p.2.2) • p.1 + p.2.2 • p.2.1)‖ ^ 2
  let ρ := μB.prod (μB.prod μT)
  change Continuous energy ∧
    (∃ C : ℝ, 0 ≤ C ∧ Integrable (fun _ => C) ρ ∧ ∀ p ∈ S, energy p ≤ C) ∧
      IntegrableOn energy S ρ
  have hclosedFinite :
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).measure_lt_top
  have hballFinite : (volume : Measure (EuclideanSpace ℝ (Fin 3))) B < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) hclosedFinite
  letI : IsFiniteMeasure μB := ⟨by simpa [μB] using hballFinite⟩
  letI : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  letI : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
  have hx : Continuous
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ => p.1) :=
    continuous_fst
  have hy : Continuous
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ => p.2.1) :=
    continuous_fst.comp continuous_snd
  have ht : Continuous
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hpoint : Continuous
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ =>
        (1 - p.2.2) • p.1 + p.2.2 • p.2.1) :=
    ((continuous_const.sub ht).smul hx).add (ht.smul hy)
  have hEnergy : Continuous energy :=
    ((hq.continuous_fderiv (by norm_num)).comp hpoint).norm.pow 2
  have hS : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).prod
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hEnergy.continuousOn
  have hOn : IntegrableOn energy S ρ :=
    hEnergy.continuousOn.integrableOn_compact hS
  refine ⟨hEnergy, ?_, hOn⟩
  refine ⟨max C 0, le_max_right C 0, integrable_const _, ?_⟩
  intro p hp
  have hreal : energy p ≤ ‖energy p‖ := by
    simpa only [Real.norm_eq_abs] using le_abs_self (energy p)
  exact hreal.trans ((hC p hp).trans (le_max_left C 0))



/-- The compact box contains the support of the actual restricted product measure. -/
private theorem meanFTC_line_energy_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : ℝ) (q : EuclideanSpace ℝ (Fin 3) → E) (hq : ContDiff ℝ 1 q) :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R
    let muB : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict B
    let muT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ =>
      ‖fderiv ℝ q ((1 - p.2.2) • p.1 + p.2.2 • p.2.1)‖ ^ 2)
      (muB.prod (muB.prod muT)) := by
  dsimp only
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R
  let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
  let muB : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict B
  let muT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let rho := muB.prod (muB.prod muT)
  let S := A ×ˢ (A ×ˢ Icc (0 : ℝ) 1)
  have hballFinite : (volume : Measure (EuclideanSpace ℝ (Fin 3))) B < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).measure_lt_top)
  letI : IsFiniteMeasure muB := ⟨by simpa [muB] using hballFinite⟩
  letI : IsFiniteMeasure muT := ⟨by simp [muT]⟩
  have hBr : muB.restrict A = muB := by
    dsimp [muB, A, B]
    rw [Measure.restrict_restrict isClosed_closedBall.measurableSet,
      Set.inter_eq_right.mpr Metric.ball_subset_closedBall]
  have hTr : muT.restrict (Icc (0 : ℝ) 1) = muT := by
    dsimp [muT]
    rw [Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_right.mpr (show Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 from
        fun _ h => ⟨h.1.le, h.2⟩)]
  have hSupport : rho.restrict S = rho := by
    dsimp [rho, S]
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, hBr, hTr]
  have hOn := (meanFTC_line_energy_closed_box R q hq).2.2
  change IntegrableOn
    (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ =>
      ‖fderiv ℝ q ((1 - p.2.2) • p.1 + p.2.2 • p.2.1)‖ ^ 2) S rho at hOn
  change Integrable
    (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ =>
      ‖fderiv ℝ q ((1 - p.2.2) • p.1 + p.2.2 • p.2.1)‖ ^ 2) (rho.restrict S) at hOn
  rwa [hSupport] at hOn

/-- Segment FTC plus finite-interval Cauchy, before the ball diameter estimate. -/
private theorem meanFTC_pair_square_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : EuclideanSpace ℝ (Fin 3) → E) (hq : ContDiff ℝ 1 q)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖q x - q y‖ ^ 2 ≤ ‖x - y‖ ^ 2 *
      ∫ t in (Ioc (0 : ℝ) 1),
        ‖fderiv ℝ q ((1 - t) • x + t • y)‖ ^ 2 := by
  let muT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let gamma : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (1 - t) • x + t • y
  let a : ℝ → E := fun t => (fderiv ℝ q (gamma t)) (y - x)
  let G : ℝ → ℝ := fun t => ‖fderiv ℝ q (gamma t)‖ ^ 2
  have hgamma : Continuous gamma :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hD : Continuous (fun t => fderiv ℝ q (gamma t)) :=
    (hq.continuous_fderiv (by norm_num)).comp hgamma
  have haC : Continuous a := (meanFTC_segment_of_global_C1 q hq x y).1
  have hGC : Continuous G := hD.norm.pow 2
  have ha : Integrable a muT :=
    (haC.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (show Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 from fun _ h => ⟨h.1.le, h.2⟩)
  have ha2 : Integrable (fun t => ‖a t‖ ^ 2) muT :=
    ((haC.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (show Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 from fun _ h => ⟨h.1.le, h.2⟩)
  have hG : Integrable G muT :=
    (hGC.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (show Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 from fun _ h => ⟨h.1.le, h.2⟩)
  letI : IsFiniteMeasure muT := ⟨by simp [muT]⟩
  have hmass : (muT Set.univ).toReal = 1 := by simp [muT]
  have hFTC : (∫ t, a t ∂muT) = q y - q x := by
    have h := (meanFTC_segment_of_global_C1 q hq x y).2.2
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  have hCS : ‖q y - q x‖ ^ 2 ≤ ∫ t, ‖a t‖ ^ 2 ∂muT := by
    have h := meanPoincare_integral_norm_sq a ha ha2
    rwa [hmass, one_mul, hFTC] at h
  have hpoint (t : ℝ) : ‖a t‖ ^ 2 ≤ G t * ‖y - x‖ ^ 2 := by
    have hApply : ‖a t‖ ≤ ‖fderiv ℝ q (gamma t)‖ * ‖y - x‖ :=
      (fderiv ℝ q (gamma t)).le_opNorm (y - x)
    have hprod : 0 ≤ ‖fderiv ℝ q (gamma t)‖ * ‖y - x‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hfactor : 0 ≤
        (‖fderiv ℝ q (gamma t)‖ * ‖y - x‖ - ‖a t‖) *
          (‖fderiv ℝ q (gamma t)‖ * ‖y - x‖ + ‖a t‖) :=
      mul_nonneg (sub_nonneg.mpr hApply) (add_nonneg hprod (norm_nonneg _))
    dsimp only [G]
    nlinarith [hfactor]
  have hInt : (∫ t, ‖a t‖ ^ 2 ∂muT) ≤
      (∫ t, G t * ‖y - x‖ ^ 2 ∂muT) :=
    integral_mono_ae ha2 (hG.mul_const _) (Filter.Eventually.of_forall hpoint)
  calc
    ‖q x - q y‖ ^ 2 = ‖q y - q x‖ ^ 2 := by rw [norm_sub_rev]
    _ ≤ ∫ t, ‖a t‖ ^ 2 ∂muT := hCS
    _ ≤ ∫ t, G t * ‖y - x‖ ^ 2 ∂muT := hInt
    _ = ‖x - y‖ ^ 2 * ∫ t in (Ioc (0 : ℝ) 1),
          ‖fderiv ℝ q ((1 - t) • x + t • y)‖ ^ 2 := by
      rw [integral_mul_const, norm_sub_rev]
      dsimp only [muT, G, gamma]
      ring

/-- The fixed ball geometry converts the pair estimate to the diameter constant 4R². -/
private theorem meanFTC_ball_pair_square_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : ℝ) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3) → E) (hq : ContDiff ℝ 1 q)
    (x y : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) :
    ‖q x - q y‖ ^ 2 ≤ (4 * R ^ 2) *
      ∫ t in (Ioc (0 : ℝ) 1),
        ‖fderiv ℝ q ((1 - t) • x + t • y)‖ ^ 2 := by
  have hG : 0 ≤ ∫ t in (Ioc (0 : ℝ) 1),
      ‖fderiv ℝ q ((1 - t) • x + t • y)‖ ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  exact (meanFTC_pair_square_bound q hq x y).trans
    (mul_le_mul_of_nonneg_right
      ((meanPoincare_geometry_constants R hR).1 x y hx hy) hG)

/-- The actual line segment stays in the same Euclidean ball, including both endpoints. -/
private theorem meanPoincare_segment_mem_ball
    (R : ℝ) (x y : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • x + t • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
  have hxN : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hyN : ‖y‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hmt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hgap : 0 < (1 - t) * (R - ‖x‖) + t * (R - ‖y‖) := by
    by_cases ht0 : t = 0
    · simpa only [ht0, sub_zero, one_mul, zero_mul, add_zero] using sub_pos.mpr hxN
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hfirst : 0 ≤ (1 - t) * (R - ‖x‖) :=
        mul_nonneg hmt (sub_nonneg.mpr hxN.le)
      exact add_pos_of_nonneg_of_pos hfirst (mul_pos htp (sub_pos.mpr hyN))
  have hnorm : ‖(1 - t) • x + t • y‖ ≤ (1 - t) * ‖x‖ + t * ‖y‖ := by
    calc
      ‖(1 - t) • x + t • y‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hmt, abs_of_nonneg ht.1]
  have hlt : ‖(1 - t) • x + t • y‖ < R := by nlinarith [hgap]
  simpa only [Metric.mem_ball, dist_zero_right] using hlt

private theorem mean_affine_ball_lintegral
    (R : ℝ) (hR : 0 < R) (a : ℝ) (ha : (1 / 2 : ℝ) ≤ a)
    (b : EuclideanSpace ℝ (Fin 3))
    (hAB :
      (fun x : EuclideanSpace ℝ (Fin 3) => b + a • x) ''
          Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)
    (G : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hG : Measurable G) :
    ((∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        G (b + a • x) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3)))) ≤
      ENNReal.ofReal (a ^ (-3 : ℤ)) *
        ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
          G x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3)))) ∧
    ((∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        G (b + a • x) ∂(volume : Measure (EuclideanSpace ℝ (Fin 3)))) ≤
      8 * ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        G x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  let X : Type := EuclideanSpace ℝ (Fin 3)
  let B : Set X := Metric.ball (0 : X) R
  let A : X → X := fun x => b + a • x
  let c : ℝ≥0∞ := ENNReal.ofReal (a ^ (-3 : ℤ))
  have hapos : 0 < a := by linarith
  have ha0 : a ≠ 0 := hapos.ne'
  have hdim : Module.finrank ℝ X = 3 := by simp [X]
  have habs : |(a ^ (3 : ℕ))⁻¹| = a ^ (-3 : ℤ) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hapos 3))]
    simp only [zpow_neg, zpow_natCast] <;> rfl
  have hscale :
      Measure.map (fun x : X => a • x) (volume : Measure X) =
        c • (volume : Measure X) := by
    have hs :=
      Measure.map_addHaar_smul (E := X) (volume : Measure X) (r := a) ha0
    simpa only [hdim, habs] using hs
  have hS : Measurable (fun x : X => a • x) :=
    (continuous_const_smul (T := X) a).measurable
  have hT : Measurable (fun x : X => b + x) :=
    (continuous_const.add continuous_id).measurable
  have hA : Measurable A := hT.comp hS
  have hmap :
      Measure.map A (volume : Measure X) = c • (volume : Measure X) := by
    calc
      Measure.map A (volume : Measure X) =
          Measure.map (fun x : X => b + x)
            (Measure.map (fun x : X => a • x) (volume : Measure X)) := by
        symm
        exact Measure.map_map hT hS
      _ = Measure.map (fun x : X => b + x) (c • (volume : Measure X)) := by
        rw [hscale]
      _ = c • (volume : Measure X) :=
        MeasureTheory.map_add_left_eq_self (c • (volume : Measure X)) b
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hAB' : A '' B ⊆ B := hAB
  have hGI : Measurable (B.indicator G) := hG.indicator hB
  have hfirst :
      (∫⁻ x in B, G (A x) ∂(volume : Measure X)) ≤
        c * ∫⁻ x in B, G x ∂(volume : Measure X) := by
    calc
      (∫⁻ x in B, G (A x) ∂(volume : Measure X)) =
          ∫⁻ x : X, B.indicator (fun y => G (A y)) x ∂(volume : Measure X) :=
        (lintegral_indicator hB (fun y => G (A y))).symm
      _ ≤ ∫⁻ x : X, B.indicator G (A x) ∂(volume : Measure X) := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ B
        · have hAx : A x ∈ B := hAB' ⟨x, hx, rfl⟩
          simpa only [Set.indicator_of_mem hx, Set.indicator_of_mem hAx] using
            (le_rfl : G (A x) ≤ G (A x))
        · rw [Set.indicator_of_notMem hx]
          exact bot_le
      _ = ∫⁻ y : X, B.indicator G y ∂(Measure.map A (volume : Measure X)) :=
        (lintegral_map hGI hA).symm
      _ = c * ∫⁻ y : X, B.indicator G y ∂(volume : Measure X) := by
        simp only [hmap, lintegral_smul_measure, smul_eq_mul]
      _ = c * ∫⁻ y in B, G y ∂(volume : Measure X) := by
        rw [lintegral_indicator hB]
  have hcube : (1 / 8 : ℝ) ≤ a ^ (3 : ℕ) := by
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) ha 3
    norm_num at hp
    exact hp
  have hreal : a ^ (-3 : ℤ) ≤ (8 : ℝ) := by
    have hi : 1 / (a ^ (3 : ℕ)) ≤ (8 : ℝ) :=
      (div_le_iff₀ (pow_pos hapos 3)).2 (by nlinarith [hcube])
    calc
      a ^ (-3 : ℤ) = |(a ^ (3 : ℕ))⁻¹| := habs.symm
      _ = (a ^ (3 : ℕ))⁻¹ :=
        abs_of_pos (inv_pos.mpr (pow_pos hapos 3))
      _ ≤ 8 := by simpa only [one_div] using hi
  have hcle : c ≤ (8 : ℝ≥0∞) := by
    simpa [c] using (ENNReal.ofReal_le_ofReal hreal)
  change
    ((∫⁻ x in B, G (A x) ∂(volume : Measure X)) ≤
      c * ∫⁻ x in B, G x ∂(volume : Measure X)) ∧
    ((∫⁻ x in B, G (A x) ∂(volume : Measure X)) ≤
      8 * ∫⁻ x in B, G x ∂(volume : Measure X))
  refine ⟨hfirst, hfirst.trans ?_⟩
  exact mul_le_mul_left hcle _


private theorem meanPoincare_ball_jensen_of_global_C1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : ℝ) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3) → E) (hq : ContDiff ℝ 1 q) :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R
    let μ : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict B
    let V : ℝ := (volume B).toReal
    0 < V ∧ Integrable q μ ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        ‖q p.1 - q p.2‖ ^ 2) (μ.prod μ) ∧
      Integrable (fun x => ∫ y, ‖q x - q y‖ ^ 2 ∂μ) μ ∧
      Integrable (fun x => ‖q x - V⁻¹ • (∫ y, q y ∂μ)‖ ^ 2) μ ∧
      (∫ x, ‖q x - V⁻¹ • (∫ y, q y ∂μ)‖ ^ 2 ∂μ) ≤
        V⁻¹ * ∫ x, ∫ y, ‖q x - q y‖ ^ 2 ∂μ ∂μ := by
  dsimp only
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict B
  let V : ℝ := (volume B).toReal
  change 0 < V ∧ Integrable q μ ∧
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ‖q p.1 - q p.2‖ ^ 2) (μ.prod μ) ∧
    Integrable (fun x => ∫ y, ‖q x - q y‖ ^ 2 ∂μ) μ ∧
    Integrable (fun x => ‖q x - V⁻¹ • (∫ y, q y ∂μ)‖ ^ 2) μ ∧
    (∫ x, ‖q x - V⁻¹ • (∫ y, q y ∂μ)‖ ^ 2 ∂μ) ≤
      V⁻¹ * ∫ x, ∫ y, ‖q x - q y‖ ^ 2 ∂μ ∂μ
  have hCB : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
    isCompact_closedBall _ _
  have hClosedFinite :
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) < ⊤ :=
    hCB.measure_lt_top
  have hBallFinite : (volume : Measure (EuclideanSpace ℝ (Fin 3))) B < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) hClosedFinite
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hBallFinite⟩
  have hNonempty : B.Nonempty := by
    refine ⟨0, ?_⟩
    simpa only [B, Metric.mem_ball, dist_self] using hR
  have hBallPos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))) B :=
    isOpen_ball.measure_pos (volume : Measure (EuclideanSpace ℝ (Fin 3))) hNonempty
  have hVpos : 0 < V :=
    ENNReal.toReal_pos (ne_of_gt hBallPos) (ne_of_lt hBallFinite)
  have hMass : (μ Set.univ).toReal = V := by simp [μ, V]
  have hVμ : 0 < (μ Set.univ).toReal := by simpa only [hMass] using hVpos
  have hqInt : Integrable q μ :=
    (meanPoincare_c1_ball_integrable R q hq).1
  have hPairC : Continuous
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        ‖q p.1 - q p.2‖ ^ 2) :=
    ((hq.continuous.comp continuous_fst).sub
      (hq.continuous.comp continuous_snd)).norm.pow 2
  have hPairClosed :
      IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
          ‖q p.1 - q p.2‖ ^ 2)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume) :=
    hPairC.continuousOn.integrableOn_compact (hCB.prod hCB)
  have hPairBall :
      IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
          ‖q p.1 - q p.2‖ ^ 2) (B ×ˢ B)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod volume) :=
    hPairClosed.mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hPairInt :
      Integrable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
          ‖q p.1 - q p.2‖ ^ 2) (μ.prod μ) := by
    change Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        ‖q p.1 - q p.2‖ ^ 2)
      (((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict B).prod
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict B))
    rw [Measure.prod_restrict]
    exact hPairBall
  have hInnerInt : Integrable (fun x => ∫ y, ‖q x - q y‖ ^ 2 ∂μ) μ :=
    hPairInt.integral_prod_left
  have hSlice (x : EuclideanSpace ℝ (Fin 3)) :
      Integrable (fun y => ‖q x - q y‖ ^ 2) μ := by
    have hc : Continuous (fun y => ‖q x - q y‖ ^ 2) :=
      (continuous_const.sub hq.continuous).norm.pow 2
    exact (hc.continuousOn.integrableOn_compact hCB).mono_set
      Metric.ball_subset_closedBall
  have hMeanInt : Integrable
      (fun x => ‖q x - V⁻¹ • (∫ y, q y ∂μ)‖ ^ 2) μ := by
    have hc : Continuous (fun x => ‖q x - V⁻¹ • (∫ y, q y ∂μ)‖ ^ 2) :=
      (hq.continuous.sub continuous_const).norm.pow 2
    exact (hc.continuousOn.integrableOn_compact hCB).mono_set
      Metric.ball_subset_closedBall
  have hPoint (x : EuclideanSpace ℝ (Fin 3)) :
      ‖q x - V⁻¹ • (∫ y, q y ∂μ)‖ ^ 2 ≤
        V⁻¹ * ∫ y, ‖q x - q y‖ ^ 2 ∂μ := by
    have hp := meanPoincare_pointwise_mean_sq q x hVμ hqInt (hSlice x)
    simpa only [hMass] using hp
  have hRightInt : Integrable
      (fun x => V⁻¹ * ∫ y, ‖q x - q y‖ ^ 2 ∂μ) μ :=
    hInnerInt.const_mul _
  refine ⟨hVpos, hqInt, hPairInt, hInnerInt, hMeanInt, ?_⟩
  have hJ := integral_mono_ae hMeanInt hRightInt (Filter.Eventually.of_forall hPoint)
  simpa only [integral_const_mul] using hJ


/-- The nonnegative Haar estimate is transported to the same real Bochner integral. -/
private theorem meanPoincare_affine_ball_integral
    (R : ℝ) (hR : 0 < R) (a : ℝ) (ha : (1 / 2 : ℝ) ≤ a)
    (b : EuclideanSpace ℝ (Fin 3))
    (hAB : (fun x : EuclideanSpace ℝ (Fin 3) => b + a • x) ''
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)
    (G : EuclideanSpace ℝ (Fin 3) → ℝ) (hGC : Continuous G)
    (hGn : ∀ x, 0 ≤ G x) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      G (b + a • x)) ≤
      8 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, G x := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R
  let muB : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict B
  have hA : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => b + a • x) :=
    (continuous_const :
      Continuous (fun _ : EuclideanSpace ℝ (Fin 3) => b)).add
        (continuous_const_smul (T := EuclideanSpace ℝ (Fin 3)) a)
  have hGI : Integrable G muB :=
    (hGC.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have hGAI : Integrable (fun x => G (b + a • x)) muB :=
    ((hGC.comp hA).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have hE := (mean_affine_ball_lintegral R hR a ha b hAB
    (fun x => ENNReal.ofReal (G x))
    (ENNReal.continuous_ofReal.comp hGC).measurable).2
  change (∫⁻ x, ENNReal.ofReal (G (b + a • x)) ∂muB) ≤
    8 * ∫⁻ x, ENNReal.ofReal (G x) ∂muB at hE
  rw [← ofReal_integral_eq_lintegral_ofReal hGAI
      (Filter.Eventually.of_forall (fun x => hGn _)),
    ← ofReal_integral_eq_lintegral_ofReal hGI
      (Filter.Eventually.of_forall hGn)] at hE
  have hL : 0 ≤ ∫ x, G (b + a • x) ∂muB := integral_nonneg (fun x => hGn _)
  have hRight : 0 ≤ ∫ x, G x ∂muB := integral_nonneg hGn
  have hRhsFinite :
      (8 : ℝ≥0∞) * ENNReal.ofReal (∫ x, G x ∂muB) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hReal := ENNReal.toReal_mono hRhsFinite hE
  change (∫ x, G (b + a • x) ∂muB) ≤ 8 * ∫ x, G x ∂muB
  simpa [ENNReal.toReal_ofReal hL, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hRight] using hReal

/-- At each time, integrate in the variable with affine Jacobian at least 1/8. -/
private theorem meanPoincare_time_slice_bound
    (R : ℝ) (hR : 0 < R)
    (G : EuclideanSpace ℝ (Fin 3) → ℝ) (hGC : Continuous G)
    (hGn : ∀ x, 0 ≤ G x) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R,
        G ((1 - t) • x + t • y)) ≤
      8 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)).toReal *
        ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, G z := by
  let X : Type := EuclideanSpace ℝ (Fin 3)
  let B : Set X := Metric.ball (0 : X) R
  let muB : Measure X := volume.restrict B
  let V : ℝ := (volume B).toReal
  let I : ℝ := ∫ z, G z ∂muB
  let e : X × X → ℝ := fun p => G ((1 - t) • p.1 + t • p.2)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hfinite : (volume : Measure X) B < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : X) R).measure_lt_top)
  letI : IsFiniteMeasure muB := ⟨by simpa [muB] using hfinite⟩
  have hmass : (muB Set.univ).toReal = V := by simp [muB, V]
  have hEC : Continuous e := hGC.comp
    (((continuous_fst : Continuous (fun p : X × X => p.1)).const_smul (1 - t)).add
      ((continuous_snd : Continuous (fun p : X × X => p.2)).const_smul t))
  have hEI : Integrable e (muB.prod muB) := by
    have hc : IntegrableOn e
        (Metric.closedBall (0 : X) R ×ˢ Metric.closedBall (0 : X) R)
        ((volume : Measure X).prod (volume : Measure X)) :=
      hEC.continuousOn.integrableOn_compact
        ((isCompact_closedBall (0 : X) R).prod (isCompact_closedBall (0 : X) R))
    dsimp only [muB]
    rw [Measure.prod_restrict]
    exact hc.mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hconst : Integrable (fun _ : X => 8 * I) muB := integrable_const _
  have hconstValue : (∫ _ : X, (8 * I) ∂muB) = 8 * V * I := by
    rw [integral_const, Measure.real, hmass]
    simp only [smul_eq_mul]
    ring
  change (∫ x, ∫ y, e (x, y) ∂muB ∂muB) ≤ 8 * V * I
  by_cases hearly : t ≤ (1 / 2 : ℝ)
  · have ha : (1 / 2 : ℝ) ≤ 1 - t := by linarith
    have hinner (y : X) (hy : y ∈ B) :
        (∫ x, e (x, y) ∂muB) ≤ 8 * I := by
      have hAB : (fun x : X => t • y + (1 - t) • x) '' B ⊆ B := by
        rintro _ ⟨x, hx, rfl⟩
        simpa only [add_comm] using meanPoincare_segment_mem_ball R x y hx hy t ht
      have h := meanPoincare_affine_ball_integral R hR (1 - t) ha (t • y)
        hAB G hGC hGn
      simpa only [e, muB, B, I, add_comm] using h
    have hAE : (fun y => ∫ x, e (x, y) ∂muB) ≤ᵐ[muB] fun _ => 8 * I := by
      filter_upwards [ae_restrict_mem hB] with y hy
      exact hinner y hy
    calc
      (∫ x, ∫ y, e (x, y) ∂muB ∂muB) =
          ∫ y, ∫ x, e (x, y) ∂muB ∂muB := integral_integral_swap hEI
      _ ≤ ∫ _ : X, (8 * I) ∂muB :=
        integral_mono_ae hEI.integral_prod_right hconst hAE
      _ = 8 * V * I := hconstValue
  · have ha : (1 / 2 : ℝ) ≤ t := (lt_of_not_ge hearly).le
    have hinner (x : X) (hx : x ∈ B) :
        (∫ y, e (x, y) ∂muB) ≤ 8 * I := by
      have hAB : (fun y : X => (1 - t) • x + t • y) '' B ⊆ B := by
        rintro _ ⟨y, hy, rfl⟩
        exact meanPoincare_segment_mem_ball R x y hx hy t ht
      have h := meanPoincare_affine_ball_integral R hR t ha ((1 - t) • x)
        hAB G hGC hGn
      exact h
    have hAE : (fun x => ∫ y, e (x, y) ∂muB) ≤ᵐ[muB] fun _ => 8 * I := by
      filter_upwards [ae_restrict_mem hB] with x hx
      exact hinner x hx
    calc
      (∫ x, ∫ y, e (x, y) ∂muB ∂muB) ≤ ∫ _ : X, (8 * I) ∂muB :=
        integral_mono_ae hEI.integral_prod_left hconst hAE
      _ = 8 * V * I := hconstValue

/-- Tonelli/Fubini is applied to an actually integrable C1 line-energy function. -/
private theorem meanPoincare_line_energy_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : ℝ) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3) → E) (hq : ContDiff ℝ 1 q) :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R
    let muB : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict B
    let muT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let f := fun p : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ =>
      ‖fderiv ℝ q ((1 - p.2) • p.1.1 + p.2 • p.1.2)‖ ^ 2
    Integrable f ((muB.prod muB).prod muT) ∧
      (∫ x, ∫ y, ∫ t, ‖fderiv ℝ q ((1 - t) • x + t • y)‖ ^ 2
        ∂muT ∂muB ∂muB) ≤
      8 * (volume B).toReal * ∫ z, ‖fderiv ℝ q z‖ ^ 2 ∂muB := by
  dsimp only
  let X : Type := EuclideanSpace ℝ (Fin 3)
  let B : Set X := Metric.ball (0 : X) R
  let muB : Measure X := volume.restrict B
  let muT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let V : ℝ := (volume B).toReal
  let G : X → ℝ := fun z => ‖fderiv ℝ q z‖ ^ 2
  let I : ℝ := ∫ z, G z ∂muB
  let f : (X × X) × ℝ → ℝ := fun p => G ((1 - p.2) • p.1.1 + p.2 • p.1.2)
  let A : Set X := Metric.closedBall (0 : X) R
  have hfinite : (volume : Measure X) B < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : X) R).measure_lt_top)
  letI : IsFiniteMeasure muB := ⟨by simpa [muB] using hfinite⟩
  letI : IsFiniteMeasure muT := ⟨by simp [muT]⟩
  have hGC : Continuous G := (hq.continuous_fderiv (by norm_num)).norm.pow 2
  have hGCn : ∀ z, 0 ≤ G z := fun z => sq_nonneg _
  have hpoint : Continuous (fun p : (X × X) × ℝ =>
      (1 - p.2) • p.1.1 + p.2 • p.1.2) :=
    ((continuous_const.sub continuous_snd).smul (continuous_fst.comp continuous_fst)).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))
  have hFC : Continuous f := hGC.comp hpoint
  have hFull : IntegrableOn f ((A ×ˢ A) ×ˢ Icc (0 : ℝ) 1)
      (((volume : Measure X).prod (volume : Measure X)).prod (volume : Measure ℝ)) :=
    hFC.continuousOn.integrableOn_compact
      (((isCompact_closedBall (0 : X) R).prod
        (isCompact_closedBall (0 : X) R)).prod isCompact_Icc)
  have hFI : Integrable f ((muB.prod muB).prod muT) := by
    dsimp only [muB, muT]
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact hFull.mono_set
      (Set.prod_mono
        (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
        (show Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 from fun _ h => ⟨h.1.le, h.2⟩))
  have hSliceI (t : ℝ) : Integrable (fun p : X × X => f (p, t)) (muB.prod muB) := by
    have hc : Continuous (fun p : X × X => f (p, t)) :=
      hFC.comp (continuous_id.prodMk continuous_const)
    have hh : IntegrableOn (fun p : X × X => f (p, t)) (A ×ˢ A)
        ((volume : Measure X).prod (volume : Measure X)) :=
      hc.continuousOn.integrableOn_compact
        ((isCompact_closedBall (0 : X) R).prod (isCompact_closedBall (0 : X) R))
    dsimp only [muB]
    rw [Measure.prod_restrict]
    exact hh.mono_set (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
  have hTime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ p : X × X, f (p, t) ∂muB.prod muB) ≤ 8 * V * I := by
    rw [integral_prod _ (hSliceI t)]
    exact meanPoincare_time_slice_bound R hR G hGC hGCn t ht
  have hTimeAE : (fun t => ∫ p : X × X, f (p, t) ∂muB.prod muB)
      ≤ᵐ[muT] fun _ => 8 * V * I := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hTime t ⟨ht.1.le, ht.2⟩
  have hBound : (∫ t, ∫ p : X × X, f (p, t) ∂muB.prod muB ∂muT) ≤
      ∫ _ : ℝ, (8 * V * I) ∂muT :=
    integral_mono_ae hFI.integral_prod_right (integrable_const _) hTimeAE
  change Integrable f ((muB.prod muB).prod muT) ∧
    (∫ x, ∫ y, ∫ t, G ((1 - t) • x + t • y) ∂muT ∂muB ∂muB) ≤ 8 * V * I
  refine ⟨hFI, ?_⟩
  calc
    (∫ x, ∫ y, ∫ t, G ((1 - t) • x + t • y) ∂muT ∂muB ∂muB) =
        ∫ p : X × X, ∫ t, f (p, t) ∂muT ∂muB.prod muB :=
      (integral_prod _ hFI.integral_prod_left).symm
    _ = ∫ t, ∫ p : X × X, f (p, t) ∂muB.prod muB ∂muT :=
      integral_integral_swap hFI
    _ ≤ ∫ _ : ℝ, (8 * V * I) ∂muT := hBound
    _ = 8 * V * I := by simp [muT]

/-- The fixed non-sharp mean-zero Poincare estimate; no Sobolev model is replaced. -/
private theorem meanPoincare_ball_sq_32_of_global_C1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R : ℝ) (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin 3) → E) (hq : ContDiff ℝ 1 q) :
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R
    let muB : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict B
    let V : ℝ := (volume B).toReal
    Integrable (fun x => ‖q x - V⁻¹ • (∫ y, q y ∂muB)‖ ^ 2) muB ∧
      (∫ x, ‖q x - V⁻¹ • (∫ y, q y ∂muB)‖ ^ 2 ∂muB) ≤
      32 * R ^ 2 * ∫ x, ‖fderiv ℝ q x‖ ^ 2 ∂muB := by
  dsimp only
  let X : Type := EuclideanSpace ℝ (Fin 3)
  let B : Set X := Metric.ball (0 : X) R
  let muB : Measure X := volume.restrict B
  let muT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let V : ℝ := (volume B).toReal
  let Eint : ℝ := ∫ x, ‖fderiv ℝ q x‖ ^ 2 ∂muB
  let pair : X × X → ℝ := fun p => ‖q p.1 - q p.2‖ ^ 2
  let energy : (X × X) × ℝ → ℝ := fun p =>
    ‖fderiv ℝ q ((1 - p.2) • p.1.1 + p.2 • p.1.2)‖ ^ 2
  have hJ := meanPoincare_ball_jensen_of_global_C1 R hR q hq
  have hV : 0 < V := hJ.1
  have hfinite : (volume : Measure X) B < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : X) R).measure_lt_top)
  letI : IsFiniteMeasure muB := ⟨by simpa [muB] using hfinite⟩
  letI : IsFiniteMeasure muT := ⟨by simp [muT]⟩
  have hPairI : Integrable pair (muB.prod muB) := hJ.2.2.1
  have hLine := meanPoincare_line_energy_bound R hR q hq
  have hEnergyI : Integrable energy ((muB.prod muB).prod muT) := hLine.1
  have hInBall : ∀ᵐ p : X × X ∂muB.prod muB, p.1 ∈ B ∧ p.2 ∈ B := by
    dsimp only [muB]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod
      Metric.isOpen_ball.measurableSet)
  have hPointAE : pair ≤ᵐ[muB.prod muB]
      fun p => (4 * R ^ 2) * ∫ t, energy (p, t) ∂muT := by
    filter_upwards [hInBall] with p hp
    exact meanFTC_ball_pair_square_bound R hR q hq p.1 p.2 hp.1 hp.2
  have hPairBound : (∫ x, ∫ y, ‖q x - q y‖ ^ 2 ∂muB ∂muB) ≤
      (4 * R ^ 2) *
        ∫ x, ∫ y, ∫ t, ‖fderiv ℝ q ((1 - t) • x + t • y)‖ ^ 2
          ∂muT ∂muB ∂muB := by
    calc
      (∫ x, ∫ y, ‖q x - q y‖ ^ 2 ∂muB ∂muB) =
          ∫ p : X × X, pair p ∂muB.prod muB := (integral_prod _ hPairI).symm
      _ ≤ ∫ p : X × X, (4 * R ^ 2) * (∫ t, energy (p, t) ∂muT)
            ∂muB.prod muB :=
        integral_mono_ae hPairI (hEnergyI.integral_prod_left.const_mul _) hPointAE
      _ = (4 * R ^ 2) * ∫ p : X × X, ∫ t, energy (p, t) ∂muT
            ∂muB.prod muB := integral_const_mul _ _
      _ = (4 * R ^ 2) *
          ∫ x, ∫ y, ∫ t, ‖fderiv ℝ q ((1 - t) • x + t • y)‖ ^ 2
            ∂muT ∂muB ∂muB := by
        rw [integral_prod _ hEnergyI.integral_prod_left]
  have h4 : 0 ≤ 4 * R ^ 2 := mul_nonneg (by norm_num) (sq_nonneg R)
  have hPairFinal : (∫ x, ∫ y, ‖q x - q y‖ ^ 2 ∂muB ∂muB) ≤
      (4 * R ^ 2) * (8 * V * Eint) :=
    hPairBound.trans (mul_le_mul_of_nonneg_left hLine.2 h4)
  change Integrable (fun x => ‖q x - V⁻¹ • (∫ y, q y ∂muB)‖ ^ 2) muB ∧
    (∫ x, ‖q x - V⁻¹ • (∫ y, q y ∂muB)‖ ^ 2 ∂muB) ≤ 32 * R ^ 2 * Eint
  refine ⟨hJ.2.2.2.2.1, ?_⟩
  calc
    (∫ x, ‖q x - V⁻¹ • (∫ y, q y ∂muB)‖ ^ 2 ∂muB) ≤
        V⁻¹ * ∫ x, ∫ y, ‖q x - q y‖ ^ 2 ∂muB ∂muB := hJ.2.2.2.2.2
    _ ≤ V⁻¹ * ((4 * R ^ 2) * (8 * V * Eint)) :=
      mul_le_mul_of_nonneg_left hPairFinal (inv_nonneg.mpr hV.le)
    _ = 32 * R ^ 2 * Eint := by field_simp [ne_of_gt hV] <;> ring

end KPhiMeanPoincare


/-- Mean normalization preserves the actual global C1 intermediate class. -/
private theorem globalC1_meanNormalized (r : ℝ) (q : R3 → HSU2)
    (hq : ContDiff ℝ 1 q) :
    ContDiff ℝ 1 (fun x => q x - ballMean r q) :=
  hq.sub contDiff_const

/-- Actual finite-measure Bochner normalization, independent of any provider. -/
private theorem integral_meanNormalized
    {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) [IsFiniteMeasure μ]
    (hV : (μ Set.univ).toReal ≠ 0)
    (q : α → E) (hq : Integrable q μ) :
    (∫ x, q x - (μ Set.univ).toReal⁻¹ • (∫ y, q y ∂μ) ∂μ) = 0 := by
  rw [integral_sub hq (integrable_const _), integral_const]
  simp only [Measure.real]
  rw [smul_smul, mul_inv_cancel₀ hV, one_smul, sub_self]

/-
WL1 is the private exact 1172-byte contract in WP V3. Its candidate construction
uses actual mollification/strong L2, local weakcurl, global C1 radial homotopy,
and quantitative same-Lp Cauchy. No sequence or Cauchy provider is an original input.
WL2 is separately authored as a fragment and is merged only by this owner.
-/


/-- The actual zero extension, with no global closedness assertion. -/
private noncomputable def zeroExtend (R : ℝ) (f : R3 → HSU2) : R3 → HSU2 := by
  classical
  exact (Metric.ball (0 : R3) R).indicator f

private theorem zeroExtend_memLp (R : ℝ) (f : R3 → HSU2)
    (ha : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : R3) R)))
    (ha2 : Integrable (fun x => ‖f x‖ ^ 2)
      (volume.restrict (Metric.ball (0 : R3) R))) :
    MemLp (zeroExtend R f) 2 (volume : Measure R3) := by
  have h2 : MemLp f 2 (volume.restrict (Metric.ball (0 : R3) R)) :=
    (memLp_two_iff_integrable_sq_norm ha).2 ha2
  exact (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).2 h2

private theorem zeroExtend_integrable (R : ℝ) (f : R3 → HSU2)
    (ha : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : R3) R)))
    (ha2 : Integrable (fun x => ‖f x‖ ^ 2)
      (volume.restrict (Metric.ball (0 : R3) R))) :
    Integrable (zeroExtend R f) (volume : Measure R3) := by
  let B : Set R3 := Metric.ball (0 : R3) R
  let μB : Measure R3 := volume.restrict B
  have hfinite : (volume : Measure R3) B < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : R3) R).measure_lt_top)
  letI : IsFiniteMeasure μB := ⟨by simpa [μB] using hfinite⟩
  have h2 : MemLp f 2 μB := (memLp_two_iff_integrable_sq_norm ha).2 ha2
  have h1 : Integrable f μB := MemLp.integrable (by norm_num) h2
  exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 h1

/-- A fixed shrinking geometric margin; no extra intermediate radius. -/
private def mollifierRadius (R r : ℝ) (n : ℕ) : ℝ :=
  (R - r) / ((n : ℝ) + 2)

private theorem mollifierRadius_pos (R r : ℝ) (hrR : r < R) (n : ℕ) :
    0 < mollifierRadius R r n := by
  exact div_pos (sub_pos.mpr hrR) (by positivity)

private theorem mollifierRadius_lt_margin (R r : ℝ) (hrR : r < R) (n : ℕ) :
    mollifierRadius R r n < R - r := by
  apply div_lt_self (sub_pos.mpr hrR)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Actual smooth-bump Data in the genuine Euclidean space. -/
private noncomputable def mollifierBump (R r : ℝ) (hrR : r < R) (n : ℕ) :
    ContDiffBump (0 : R3) where
  rIn := mollifierRadius R r n / 2
  rOut := mollifierRadius R r n
  rIn_pos := half_pos (mollifierRadius_pos R r hrR n)
  rIn_lt_rOut := half_lt_self (mollifierRadius_pos R r hrR n)

private noncomputable def mollifierKernel (R r : ℝ) (hrR : r < R) (n : ℕ) :
    R3 → ℝ := (mollifierBump R r hrR n).normed volume

private theorem mollifierKernel_nonneg (R r : ℝ) (hrR : r < R) (n : ℕ)
    (x : R3) : 0 ≤ mollifierKernel R r hrR n x :=
  (mollifierBump R r hrR n).nonneg_normed (μ := volume) x

private theorem mollifierKernel_mass (R r : ℝ) (hrR : r < R) (n : ℕ) :
    (∫ x, mollifierKernel R r hrR n x) = 1 :=
  (mollifierBump R r hrR n).integral_normed (μ := volume)

private theorem mollifierKernel_integrable (R r : ℝ) (hrR : r < R) (n : ℕ) :
    Integrable (mollifierKernel R r hrR n) (volume : Measure R3) :=
  (mollifierBump R r hrR n).integrable_normed

private theorem mollifierKernel_contDiff (R r : ℝ) (hrR : r < R)
    (n : ℕ) (k : ℕ∞) : ContDiff ℝ k (mollifierKernel R r hrR n) :=
  (mollifierBump R r hrR n).contDiff_normed

private theorem mollifierKernel_hasCompactSupport (R r : ℝ) (hrR : r < R)
    (n : ℕ) : HasCompactSupport (mollifierKernel R r hrR n) :=
  (mollifierBump R r hrR n).hasCompactSupport_normed (μ := volume)

private theorem mollifierKernel_tsupport (R r : ℝ) (hrR : r < R) (n : ℕ) :
    tsupport (mollifierKernel R r hrR n) =
      Metric.closedBall (0 : R3) (mollifierRadius R r n) :=
  (mollifierBump R r hrR n).tsupport_normed_eq (μ := volume)

/-- Genuine Bochner convolution, not an AE pointwise convergence substitute. -/
private noncomputable def mollifiedCoefficient (R r : ℝ) (hrR : r < R)
    (f : R3 → HSU2) (n : ℕ) : R3 → HSU2 :=
  mollifierKernel R r hrR n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    zeroExtend R f

private theorem mollifiedCoefficient_contDiff (R r : ℝ) (hrR : r < R)
    (f : R3 → HSU2)
    (ha : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : R3) R)))
    (ha2 : Integrable (fun x => ‖f x‖ ^ 2)
      (volume.restrict (Metric.ball (0 : R3) R)))
    (n : ℕ) (k : ℕ∞) : ContDiff ℝ k (mollifiedCoefficient R r hrR f n) := by
  exact (mollifierKernel_hasCompactSupport R r hrR n).contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (mollifierKernel_contDiff R r hrR n k)
    (zeroExtend_integrable R f ha ha2).locallyIntegrable

/-- Translation acts on the same original L2 space with its Haar volume. -/
private noncomputable def globalL2Translate (h : R3)
    (U : Lp HSU2 2 (volume : Measure R3)) : Lp HSU2 2 (volume : Measure R3) :=
  (DomAddAct.mk (-h) : DomAddAct R3) +ᵥ U

private theorem globalL2Translate_continuous
    (U : Lp HSU2 2 (volume : Measure R3)) :
    Continuous (fun h : R3 => globalL2Translate h U) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  dsimp only [globalL2Translate]
  exact (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const

private theorem globalL2Translate_norm_sub_tendsto
    (U : Lp HSU2 2 (volume : Measure R3)) :
    Tendsto (fun h : R3 => ‖globalL2Translate h U - U‖)
      (𝓝 (0 : R3)) (𝓝 (0 : ℝ)) := by
  have hcont : Continuous (fun h : R3 => ‖globalL2Translate h U - U‖) :=
    ((globalL2Translate_continuous U).sub continuous_const).norm
  simpa [globalL2Translate] using hcont.tendsto (0 : R3)



/-- A global C1 parameter integral on the actual compact time interval. -/
private theorem globalC1_intervalIntegral
    (F : R3 × ℝ → HSU2) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun x : R3 => ∫ t in (0 : ℝ)..1, F (x, t)) := by
  let inc : R3 →L[ℝ] R3 × ℝ :=
    (ContinuousLinearMap.id ℝ R3).prod (0 : R3 →L[ℝ] ℝ)
  let G : R3 × ℝ → R3 →L[ℝ] HSU2 :=
    fun p => (fderiv ℝ F p).comp inc
  have hGC : Continuous G :=
    (hF.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hFD : ∀ (x : R3) (t : ℝ),
      HasFDerivAt (fun y : R3 => F (y, t)) (G (x, t)) x := by
    intro x t
    have hi : HasFDerivAt (fun y : R3 => (y, t)) inc x := by
      exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact (hF.differentiable (by norm_num) (x, t)).hasFDerivAt.comp x hi
  have hGI : Continuous
      (fun x : R3 => ∫ t in (0 : ℝ)..1, G (x, t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hGC 0 1
  apply contDiff_one_iff_hasFDerivAt.2
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, G (x, t), hGI, ?_⟩
  intro x₀
  let K : Set (R3 × ℝ) := Metric.closedBall x₀ 1 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hGC.continuousOn
  have hFm : ∀ᶠ x : R3 in 𝓝 x₀,
      AEStronglyMeasurable (fun t : ℝ => F (x, t))
        (volume.restrict (Ι (0 : ℝ) 1)) := by
    exact Filter.Eventually.of_forall (fun x =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  have hFi : IntervalIntegrable (fun t : ℝ => F (x₀, t)) volume 0 1 :=
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hGm : AEStronglyMeasurable (fun t : ℝ => G (x₀, t))
      (volume.restrict (Ι (0 : ℝ) 1)) :=
    (hGC.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hBd : ∀ᵐ t : ℝ ∂volume.restrict (Ι (0 : ℝ) 1),
      ∀ x ∈ Metric.ball x₀ 1, ‖G (x, t)‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have ht' : t ∈ Ioc (0 : ℝ) 1 := by
      simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    intro x hx
    exact hC (x, t) ⟨Metric.ball_subset_closedBall hx, ht'.1.le, ht'.2⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (s := Metric.ball x₀ 1) (bound := fun _ : ℝ => C)
    (Metric.ball_mem_nhds x₀ (by norm_num)) hFm hFi hGm hBd
    (intervalIntegrable_const) (Filter.Eventually.of_forall (fun t x _ => hFD x t))

/-- The existing actual segment primitive is global C1 for a global C1 form.
Closedness is deliberately absent here and is used only for local exactness. -/
private theorem globalC1_segmentPrimitive
    («ω» : R3 → R3 →L[ℝ] HSU2) (hω : ContDiff ℝ 1 «ω») :
    ContDiff ℝ 1 (KPhiLocalPrimitive.segmentPrimitive «ω» 0) := by
  let F : R3 × ℝ → HSU2 := fun p => «ω» (p.2 • p.1) p.1
  have hF : ContDiff ℝ 1 F :=
    (hω.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst
  have hI := globalC1_intervalIntegral F hF
  have hEq : KPhiLocalPrimitive.segmentPrimitive «ω» 0 =
      (fun x : R3 => ∫ t in (0 : ℝ)..1, F (x, t)) := by
    funext x
    simpa [F, AffineMap.lineMap_apply] using
      KPhiLocalPrimitive.segmentPrimitive_eq_intervalIntegral «ω» 0 x
  rw [hEq]
  exact hI

/-- The actual support radii shrink; no AE convergence statement is used. -/
private theorem mollifierRadius_tendsto (R r : ℝ) (hrR : r < R) :
    Tendsto (mollifierRadius R r) atTop (𝓝 (0 : ℝ)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((R - r) / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) + 2 := by positivity
  have hquot : (R - r) / ε < (n : ℝ) + 2 := by linarith
  have hscaled := (div_lt_iff₀ hε).1 hquot
  have hpos := mollifierRadius_pos R r hrR n
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  exact (div_lt_iff₀ hden).2 (by nlinarith)


/-- The fixed canonical basis of the original Euclidean chart. -/
private noncomputable def basisVector (i : Fin 3) : R3 :=
  (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i

private theorem basisVector_norm (i : Fin 3) : ‖basisVector i‖ = 1 := by
  exact (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)).orthonormal.norm_eq_one i

private theorem basisVector_sum_repr (x : R3) :
    (∑ i : Fin 3, inner ℝ (basisVector i) x • basisVector i) = x :=
  (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)).sum_repr' x

/-- The actual coefficient form, built from bounded rank-one operators. -/
private noncomputable def coefficientForm (b : Fin 3 → HSU2) : R3 →L[ℝ] HSU2 :=
  ∑ i : Fin 3,
    ContinuousLinearMap.smulRightL ℝ R3 HSU2 (innerSL ℝ (basisVector i)) (b i)

private theorem coefficientForm_apply (b : Fin 3 → HSU2) (x : R3) :
    coefficientForm b x = ∑ i : Fin 3, inner ℝ (basisVector i) x • b i := by
  simp [coefficientForm, ContinuousLinearMap.smulRightL]

private theorem coefficientForm_basis (b : Fin 3 → HSU2) (j : Fin 3) :
    coefficientForm b (basisVector j) = b j := by
  rw [coefficientForm_apply]
  simp only [basisVector, OrthonormalBasis.inner_eq_ite]
  simp

private theorem coefficientForm_contDiff
    (b : Fin 3 → R3 → HSU2) (hb : ∀ i : Fin 3, ContDiff ℝ 1 (b i)) :
    ContDiff ℝ 1 (fun x : R3 => coefficientForm (fun i => b i x)) := by
  change ContDiff ℝ 1 (fun x : R3 => ∑ i : Fin 3,
    (ContinuousLinearMap.smulRightL ℝ R3 HSU2
      (innerSL ℝ (basisVector i))) (b i x))
  apply ContDiff.sum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ R3 HSU2
    (innerSL ℝ (basisVector i))).contDiff.comp (hb i)

/-- A safe finite-basis estimate in the unchanged Frechet operator norm. -/
private theorem operator_norm_le_basis_sum (L : R3 →L[ℝ] HSU2) :
    ‖L‖ ≤ ∑ i : Fin 3, ‖L (basisVector i)‖ := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have hrepr : L x = ∑ i : Fin 3, inner ℝ (basisVector i) x • L (basisVector i) := by
    calc
      L x = L (∑ i : Fin 3, inner ℝ (basisVector i) x • basisVector i) :=
        congrArg L (basisVector_sum_repr x).symm
      _ = ∑ i : Fin 3, inner ℝ (basisVector i) x • L (basisVector i) := by
        simp only [map_sum, map_smul]
  rw [hrepr]
  calc
    ‖∑ i : Fin 3, inner ℝ (basisVector i) x • L (basisVector i)‖ ≤
        ∑ i : Fin 3, ‖inner ℝ (basisVector i) x • L (basisVector i)‖ :=
      norm_sum_le _ _
    _ = ∑ i : Fin 3, |inner ℝ (basisVector i) x| * ‖L (basisVector i)‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin 3, ‖x‖ * ‖L (basisVector i)‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [basisVector_norm, one_mul] using
        abs_real_inner_le_norm (basisVector i) x
    _ = (∑ i : Fin 3, ‖L (basisVector i)‖) * ‖x‖ := by
      simp only [Finset.sum_mul, mul_comm ‖x‖]

private theorem operator_norm_sq_le_three_basis (L : R3 →L[ℝ] HSU2) :
    ‖L‖ ^ 2 ≤ 3 * ∑ i : Fin 3, ‖L (basisVector i)‖ ^ 2 := by
  let a : ℝ := ‖L (basisVector 0)‖
  let b : ℝ := ‖L (basisVector 1)‖
  let c : ℝ := ‖L (basisVector 2)‖
  have hsum := operator_norm_le_basis_sum L
  have hsum' : ‖L‖ ≤ a + b + c := by
    simpa [a, b, c, Fin.sum_univ_succ, add_assoc] using hsum
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have hnum : ‖L‖ ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [norm_nonneg L, sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  simpa [a, b, c, Fin.sum_univ_succ, add_assoc] using hnum

/-- Reuse 32r2 with the safe basis factor3; all norms/measures remain actual. -/
private theorem meanPoincare_component_sq_96
    (r : ℝ) (hr : 0 < r) (q : R3 → HSU2) (hq : ContDiff ℝ 1 q) :
    let μr : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
    Integrable (fun x => ‖q x - ballMean r q‖ ^ 2) μr ∧
      (∫ x, ‖q x - ballMean r q‖ ^ 2 ∂μr) ≤
        96 * r ^ 2 * ∑ i : Fin 3,
          ∫ x, ‖fderiv ℝ q x (basisVector i)‖ ^ 2 ∂μr := by
  dsimp only
  let μr : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
  have h32 := KPhiMeanPoincare.meanPoincare_ball_sq_32_of_global_C1 r hr q hq
  dsimp only at h32
  have hDf : Continuous (fderiv ℝ q) := hq.continuous_fderiv (by norm_num)
  have hDI : Integrable (fun x => ‖fderiv ℝ q x‖ ^ 2) μr :=
    ((hDf.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : R3) r)).mono_set Metric.ball_subset_closedBall
  have hBi : ∀ i : Fin 3,
      Integrable (fun x => ‖fderiv ℝ q x (basisVector i)‖ ^ 2) μr := by
    intro i
    exact (((hDf.clm_apply continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : R3) r)).mono_set Metric.ball_subset_closedBall
  have hSI : Integrable
      (fun x => ∑ i : Fin 3, ‖fderiv ℝ q x (basisVector i)‖ ^ 2) μr := by
    exact integrable_finset_sum _ (fun i _ => hBi i)
  have hDom : (∫ x, ‖fderiv ℝ q x‖ ^ 2 ∂μr) ≤
      3 * ∑ i : Fin 3, ∫ x, ‖fderiv ℝ q x (basisVector i)‖ ^ 2 ∂μr := by
    calc
      (∫ x, ‖fderiv ℝ q x‖ ^ 2 ∂μr) ≤
          ∫ x, 3 * (∑ i : Fin 3, ‖fderiv ℝ q x (basisVector i)‖ ^ 2) ∂μr :=
        integral_mono hDI (hSI.const_mul 3) (fun x => operator_norm_sq_le_three_basis _)
      _ = 3 * ∑ i : Fin 3, ∫ x, ‖fderiv ℝ q x (basisVector i)‖ ^ 2 ∂μr := by
        rw [integral_const_mul, integral_finset_sum _ (fun i _ => hBi i)]
  refine ⟨h32.1, ?_⟩
  calc
    (∫ x, ‖q x - ballMean r q‖ ^ 2 ∂μr) ≤
        (32 * r ^ 2) * ∫ x, ‖fderiv ℝ q x‖ ^ 2 ∂μr := h32.2
    _ ≤ (32 * r ^ 2) *
        (3 * ∑ i : Fin 3, ∫ x, ‖fderiv ℝ q x (basisVector i)‖ ^ 2 ∂μr) :=
      mul_le_mul_of_nonneg_left hDom (by positivity)
    _ = 96 * r ^ 2 * ∑ i : Fin 3,
        ∫ x, ‖fderiv ℝ q x (basisVector i)‖ ^ 2 ∂μr := by ring

/-- The same actual smooth component form and its target-ball normalization. -/
private noncomputable def mollifiedForm (R r : ℝ) (hrR : r < R)
    (a : Fin 3 → R3 → HSU2) (n : ℕ) : R3 → R3 →L[ℝ] HSU2 :=
  fun x => coefficientForm (fun i => mollifiedCoefficient R r hrR (a i) n x)

private noncomputable def normalizedPrimitive (R r : ℝ) (hrR : r < R)
    (a : Fin 3 → R3 → HSU2) (n : ℕ) : R3 → HSU2 :=
  fun x => KPhiLocalPrimitive.segmentPrimitive (mollifiedForm R r hrR a n) 0 x -
    ballMean r (KPhiLocalPrimitive.segmentPrimitive (mollifiedForm R r hrR a n) 0)

private theorem mollifiedForm_globalC1 (R r : ℝ) (hrR : r < R)
    (a : Fin 3 → R3 → HSU2)
    (ha : ∀ i : Fin 3,
      AEStronglyMeasurable (a i) (volume.restrict (Metric.ball (0 : R3) R)) ∧
      Integrable (fun x => ‖a i x‖ ^ 2)
        (volume.restrict (Metric.ball (0 : R3) R))) (n : ℕ) :
    ContDiff ℝ 1 (mollifiedForm R r hrR a n) :=
  coefficientForm_contDiff _ (fun i =>
    mollifiedCoefficient_contDiff R r hrR (a i) (ha i).1 (ha i).2 n 1)

private theorem normalizedPrimitive_globalC1 (R r : ℝ) (hrR : r < R)
    (a : Fin 3 → R3 → HSU2)
    (ha : ∀ i : Fin 3,
      AEStronglyMeasurable (a i) (volume.restrict (Metric.ball (0 : R3) R)) ∧
      Integrable (fun x => ‖a i x‖ ^ 2)
        (volume.restrict (Metric.ball (0 : R3) R))) (n : ℕ) :
    ContDiff ℝ 1 (normalizedPrimitive R r hrR a n) := by
  exact globalC1_meanNormalized r _
    (globalC1_segmentPrimitive _ (mollifiedForm_globalC1 R r hrR a ha n))

/- Actual local-Br weakcurl candidate, frozen private insertion. -/
/-- The translated actual mollifier is an admissible original scalar test only
inside the original ball. No assertion of global closedness is used. -/
private theorem curl_shiftedKernel_test
    (R r : ℝ) (hrR : r < R) (n : ℕ) (x : R3)
    (hx : x ∈ Metric.ball (0 : R3) r) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) (fun y : R3 => mollifierKernel R r hrR n (x - y)) ∧
    HasCompactSupport (fun y : R3 => mollifierKernel R r hrR n (x - y)) ∧
    tsupport (fun y : R3 => mollifierKernel R r hrR n (x - y)) ⊆
      Metric.ball (0 : R3) R ∧
    ∀ y d : R3,
      fderiv ℝ (fun z : R3 => mollifierKernel R r hrR n (x - z)) y d =
        -(fderiv ℝ (mollifierKernel R r hrR n) (x - y) d) := by
  let κ : R3 → ℝ := mollifierKernel R r hrR n
  let φ : R3 → ℝ := fun y => κ (x - y)
  let ε : ℝ := mollifierRadius R r n
  have hκs : tsupport κ = Metric.closedBall (0 : R3) ε :=
    mollifierKernel_tsupport R r hrR n
  have hsupport : Function.support φ ⊆ Metric.closedBall x ε := by
    intro y hy
    have hz : x - y ∈ tsupport κ := by
      apply subset_closure
      exact hy
    rw [hκs] at hz
    have hn : ‖x - y‖ ≤ ε := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hz
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact hn
  have htsupport : tsupport φ ⊆ Metric.closedBall x ε :=
    closure_minimal hsupport isClosed_closedBall
  have hcompact : HasCompactSupport φ :=
    (isCompact_closedBall x ε).of_isClosed_subset isClosed_closure htsupport
  have hinside : tsupport φ ⊆ Metric.ball (0 : R3) R := by
    intro y hy
    have hyx : ‖y - x‖ ≤ ε := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using htsupport hy
    have hx0 : ‖x‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hmargin : ε < R - r := mollifierRadius_lt_margin R r hrR n
    have htriangle : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - x) x
    have hy0 : ‖y‖ < R := by linarith
    simpa [Metric.mem_ball, dist_eq_norm] using hy0
  have hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ :=
    (mollifierKernel_contDiff R r hrR n ⊤).comp
      (contDiff_const.sub contDiff_id)
  have hderiv : ∀ y d : R3,
      fderiv ℝ φ y d = -(fderiv ℝ κ (x - y) d) := by
    intro y d
    have hκ1 : ContDiff ℝ 1 κ := mollifierKernel_contDiff R r hrR n 1
    have hk : HasFDerivAt κ (fderiv ℝ κ (x - y)) (x - y) :=
      (hκ1.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have hd := hk.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    simpa only [φ, κ, Function.comp_def, ContinuousLinearMap.comp_apply,
      sub_apply, zero_apply, ContinuousLinearMap.id_apply,
      zero_sub, neg_apply, map_neg] using
      congrArg (fun T : R3 →L[ℝ] ℝ => T d) hd.fderiv
  exact ⟨hsmooth, hcompact, hinside, hderiv⟩

/-- Scalarize the actual Bochner convolution derivative, then remove the
actual zero-extension indicator. The Haar measure here is global volume;
the right side is exactly the original restricted-ball integral. -/
private theorem curl_inner_mollifiedDerivative
    (R r : ℝ) (hrR : r < R) (f : R3 → HSU2)
    (ha : AEStronglyMeasurable f
      (volume.restrict (Metric.ball (0 : R3) R)))
    (ha2 : Integrable (fun y => ‖f y‖ ^ 2)
      (volume.restrict (Metric.ball (0 : R3) R)))
    (n : ℕ) (x d : R3) (v : HSU2) :
    inner ℝ (fderiv ℝ (mollifiedCoefficient R r hrR f n) x d) v =
      ∫ y, inner ℝ (f y) v *
        (fderiv ℝ (mollifierKernel R r hrR n) (x - y) d)
          ∂volume.restrict (Metric.ball (0 : R3) R) := by
  let κ : R3 → ℝ := mollifierKernel R r hrR n
  let A : R3 → HSU2 := zeroExtend R f
  let L : ℝ →L[ℝ] HSU2 →L[ℝ] HSU2 := ContinuousLinearMap.lsmul ℝ ℝ
  let L' : (R3 →L[ℝ] ℝ) →L[ℝ] HSU2 →L[ℝ] R3 →L[ℝ] HSU2 :=
    L.precompL R3
  let D : R3 → R3 →L[ℝ] HSU2 :=
    fun y => L' (fderiv ℝ κ (x - y)) (A y)
  have hκc : HasCompactSupport κ := mollifierKernel_hasCompactSupport R r hrR n
  have hκ1 : ContDiff ℝ 1 κ := mollifierKernel_contDiff R r hrR n 1
  have hA : Integrable A (volume : Measure R3) :=
    zeroExtend_integrable R f ha ha2
  have hExists : ConvolutionExists (fderiv ℝ κ) A L' volume :=
    (hκc.fderiv ℝ).convolutionExists_left (L := L')
      (hκ1.continuous_fderiv one_ne_zero) hA.locallyIntegrable
  have hD : Integrable D (volume : Measure R3) :=
    (hExists x).integrable_swap
  have hd : fderiv ℝ (mollifiedCoefficient R r hrR f n) x =
      ∫ y, D y := by
    have h := hκc.hasFDerivAt_convolution_left (L := L)
      hκ1 hA.locallyIntegrable x
    change fderiv ℝ (κ ⋆[L, volume] A) x = _
    rw [h.fderiv]
    change ((fderiv ℝ κ) ⋆[L', volume] A) x = _
    exact convolution_eq_swap (L := L')
  let T : (R3 →L[ℝ] HSU2) →L[ℝ] ℝ :=
    (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ HSU2 d)
  calc
    inner ℝ (fderiv ℝ (mollifiedCoefficient R r hrR f n) x d) v =
        T (∫ y, D y) := by
      rw [hd]
      change inner ℝ ((∫ y, D y) d) v = inner ℝ v ((∫ y, D y) d)
      exact real_inner_comm _ _
    _ = ∫ y, T (D y) := (T.integral_comp_comm hD).symm
    _ = ∫ y, inner ℝ (A y) v * (fderiv ℝ κ (x - y) d) := by
      apply integral_congr_ae
      filter_upwards with y
      change inner ℝ v ((fderiv ℝ κ (x - y) d) • A y) =
        inner ℝ (A y) v * (fderiv ℝ κ (x - y) d)
      simp only [real_inner_smul_right, real_inner_comm, mul_comm]
    _ = ∫ y, inner ℝ (f y) v * (fderiv ℝ κ (x - y) d)
          ∂volume.restrict (Metric.ball (0 : R3) R) := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ Metric.ball (0 : R3) R <;>
        simp [A, zeroExtend, hy]

/-- Weak closedness is transported to the actual mollification only on Br.
Both scalar-test minus signs cancel before inner-product separation. -/
private theorem mollifiedCoefficient_weakcurl :
∀ (R r : ℝ) (hr : 0 < r) (hrR : r < R) (a : Fin 3 → R3 → HSU2),
  let μR : Measure R3 := volume.restrict (Metric.ball (0 : R3) R)
  let e : Fin 3 → R3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  (∀ i : Fin 3,
    AEStronglyMeasurable (a i) μR ∧
      Integrable (fun x => ‖a i x‖ ^ 2) μR) →
  (∀ (i j : Fin 3) (φ : R3 → ℝ) (v : HSU2),
    ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball (0 : R3) R →
    (∫ x, inner ℝ (a j x) v * (fderiv ℝ φ x (e i)) ∂μR) =
      (∫ x, inner ℝ (a i x) v * (fderiv ℝ φ x (e j)) ∂μR)) →
  ∀ (n : ℕ) (x : R3), x ∈ Metric.ball (0 : R3) r →
    ∀ i j : Fin 3,
      fderiv ℝ (mollifiedCoefficient R r hrR (a j) n) x (e i) =
        fderiv ℝ (mollifiedCoefficient R r hrR (a i) n) x (e j) := by
  intro R r hr hrR a
  dsimp only
  intro ha hcurl n x hx i j
  let μR : Measure R3 := volume.restrict (Metric.ball (0 : R3) R)
  let e : Fin 3 → R3 := fun k =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
  let φ : R3 → ℝ := fun y => mollifierKernel R r hrR n (x - y)
  have ht : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Metric.ball (0 : R3) R ∧
      ∀ y d : R3,
        fderiv ℝ φ y d =
          -(fderiv ℝ (mollifierKernel R r hrR n) (x - y) d) :=
    curl_shiftedKernel_test R r hrR n x hx
  apply ext_inner_right ℝ
  intro v
  have hc := hcurl i j φ v ht.1 ht.2.1 ht.2.2.1
  have hneg :
      -(∫ y, inner ℝ (a j y) v *
        (fderiv ℝ (mollifierKernel R r hrR n) (x - y) (e i)) ∂μR) =
      -(∫ y, inner ℝ (a i y) v *
        (fderiv ℝ (mollifierKernel R r hrR n) (x - y) (e j)) ∂μR) := by
    simpa only [ht.2.2.2, mul_neg, integral_neg] using hc
  have heq := neg_injective hneg
  calc
    inner ℝ (fderiv ℝ (mollifiedCoefficient R r hrR (a j) n) x (e i)) v =
        ∫ y, inner ℝ (a j y) v *
          (fderiv ℝ (mollifierKernel R r hrR n) (x - y) (e i)) ∂μR :=
      curl_inner_mollifiedDerivative R r hrR (a j) (ha j).1 (ha j).2 n x (e i) v
    _ = ∫ y, inner ℝ (a i y) v *
          (fderiv ℝ (mollifierKernel R r hrR n) (x - y) (e j)) ∂μR := heq
    _ = inner ℝ (fderiv ℝ (mollifiedCoefficient R r hrR (a i) n) x (e j)) v :=
      (curl_inner_mollifiedDerivative R r hrR (a i) (ha i).1 (ha i).2 n x (e j) v).symm


private theorem globalC1_memLp_ball (r : ℝ) (q : R3 → HSU2)
    (hq : ContDiff ℝ 1 q) :
    MemLp q 2 (volume.restrict (Metric.ball (0 : R3) r)) := by
  exact (memLp_two_iff_integrable_sq_norm hq.continuous.aestronglyMeasurable).2
    (KPhiMeanPoincare.meanPoincare_c1_ball_integrable r q hq).2

private theorem globalC1_derivative_memLp_ball (r : ℝ) (q : R3 → HSU2)
    (hq : ContDiff ℝ 1 q) (i : Fin 3) :
    MemLp (fun x => fderiv ℝ q x (basisVector i)) 2
      (volume.restrict (Metric.ball (0 : R3) r)) := by
  have hc : Continuous (fun x => fderiv ℝ q x (basisVector i)) :=
    (hq.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  exact ((hc.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : R3) r)).mono_set Metric.ball_subset_closedBall

private theorem targetBallVolume_pos (r : ℝ) (hr : 0 < r) :
    0 < (volume (Metric.ball (0 : R3) r)).toReal := by
  exact (KPhiMeanPoincare.meanPoincare_ball_jensen_of_global_C1
    r hr (fun _ : R3 => (0 : HSU2)) contDiff_const).1

private theorem normalizedPrimitive_mean_zero (R r : ℝ) (hr : 0 < r)
    (hrR : r < R) (a : Fin 3 → R3 → HSU2)
    (ha : ∀ i : Fin 3,
      AEStronglyMeasurable (a i) (volume.restrict (Metric.ball (0 : R3) R)) ∧
      Integrable (fun x => ‖a i x‖ ^ 2)
        (volume.restrict (Metric.ball (0 : R3) R))) (n : ℕ) :
    ballMean r (normalizedPrimitive R r hrR a n) = 0 := by
  let μr : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
  let p : R3 → HSU2 := KPhiLocalPrimitive.segmentPrimitive (mollifiedForm R r hrR a n) 0
  have hp : ContDiff ℝ 1 p :=
    globalC1_segmentPrimitive _ (mollifiedForm_globalC1 R r hrR a ha n)
  have hfinite : (volume : Measure R3) (Metric.ball (0 : R3) r) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : R3) r).measure_lt_top)
  letI : IsFiniteMeasure μr := ⟨by simpa [μr] using hfinite⟩
  have hV : (μr Set.univ).toReal ≠ 0 := by
    simpa [μr] using (targetBallVolume_pos r hr).ne'
  have hpI : Integrable p μr :=
    (KPhiMeanPoincare.meanPoincare_c1_ball_integrable r p hp).1
  have hInt : (∫ x, normalizedPrimitive R r hrR a n x ∂μr) = 0 := by
    simpa [normalizedPrimitive, ballMean, p, μr] using
      integral_meanNormalized μr hV p hpI
  change ((volume (Metric.ball (0 : R3) r)).toReal)⁻¹ •
    (∫ x, normalizedPrimitive R r hrR a n x ∂μr) = 0
  rw [hInt, smul_zero]

/-- An auxiliary coefficient-array CLM, with no change to the chart/fiber norm. -/
private noncomputable def coefficientAssembler :
    (Fin 3 → HSU2) →L[ℝ] (R3 →L[ℝ] HSU2) :=
  ∑ i : Fin 3,
    (ContinuousLinearMap.smulRightL ℝ R3 HSU2 (innerSL ℝ (basisVector i))).comp
      (show (Fin 3 → HSU2) →L[ℝ] HSU2 from ContinuousLinearMap.proj i)

private theorem coefficientAssembler_apply (b : Fin 3 → HSU2) :
    coefficientAssembler b = coefficientForm b := by
  simp [coefficientAssembler, coefficientForm]

private theorem coefficientForm_fderiv_apply
    (b : Fin 3 → R3 → HSU2) (x : R3)
    (hb : ∀ i : Fin 3, DifferentiableAt ℝ (b i) x) (v w : R3) :
    fderiv ℝ (fun y => coefficientForm (fun i => b i y)) x v w =
      ∑ i : Fin 3, inner ℝ (basisVector i) w • fderiv ℝ (b i) x v := by
  let Db : R3 →L[ℝ] (Fin 3 → HSU2) :=
    ContinuousLinearMap.pi (fun i => fderiv ℝ (b i) x)
  have hDb : HasFDerivAt (fun y => fun i : Fin 3 => b i y) Db x :=
    hasFDerivAt_pi.2 (fun i => (hb i).hasFDerivAt)
  have hA : HasFDerivAt
      (coefficientAssembler ∘ fun y : R3 => fun i : Fin 3 => b i y)
      (coefficientAssembler.comp Db) x :=
    coefficientAssembler.hasFDerivAt.comp x hDb
  have hfun :
      (fun y : R3 => coefficientForm (fun i : Fin 3 => b i y)) =ᶠ[𝓝 x]
      (coefficientAssembler ∘ fun y : R3 => fun i : Fin 3 => b i y) :=
    Filter.Eventually.of_forall fun y =>
      (coefficientAssembler_apply (fun i : Fin 3 => b i y)).symm
  have hF : HasFDerivAt (fun y => coefficientForm (fun i => b i y))
      (coefficientAssembler.comp Db) x :=
    hA.congr_of_eventuallyEq hfun
  rw [hF.fderiv]
  change coefficientAssembler (Db v) w = _
  rw [coefficientAssembler_apply, coefficientForm_apply]
  rfl

private theorem clm_apply_basis_sum (L : R3 →L[ℝ] HSU2) (x : R3) :
    L x = ∑ i : Fin 3, inner ℝ (basisVector i) x • L (basisVector i) := by
  calc
    L x = L (∑ i : Fin 3, inner ℝ (basisVector i) x • basisVector i) :=
      congrArg L (basisVector_sum_repr x).symm
    _ = ∑ i : Fin 3, inner ℝ (basisVector i) x • L (basisVector i) := by
      simp only [map_sum, map_smul]

private theorem coefficientForm_fderiv_symmetric
    (b : Fin 3 → R3 → HSU2) (x : R3)
    (hb : ∀ i : Fin 3, DifferentiableAt ℝ (b i) x)
    (hij : ∀ i j : Fin 3,
      fderiv ℝ (b j) x (basisVector i) = fderiv ℝ (b i) x (basisVector j))
    (v w : R3) :
    fderiv ℝ (fun y => coefficientForm (fun i => b i y)) x v w =
      fderiv ℝ (fun y => coefficientForm (fun i => b i y)) x w v := by
  rw [coefficientForm_fderiv_apply b x hb v w,
    coefficientForm_fderiv_apply b x hb w v]
  calc
    (∑ i : Fin 3, inner ℝ (basisVector i) w • fderiv ℝ (b i) x v) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          inner ℝ (basisVector i) w •
            (inner ℝ (basisVector j) v • fderiv ℝ (b i) x (basisVector j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [clm_apply_basis_sum (fderiv ℝ (b i) x) v, Finset.smul_sum]
    _ = ∑ j : Fin 3, ∑ i : Fin 3,
          inner ℝ (basisVector j) v •
            (inner ℝ (basisVector i) w • fderiv ℝ (b j) x (basisVector i)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [hij j i]
      simp only [smul_smul, mul_comm]
    _ = ∑ j : Fin 3, inner ℝ (basisVector j) v • fderiv ℝ (b j) x w := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.smul_sum, ← clm_apply_basis_sum (fderiv ℝ (b j) x) w]

private theorem normalizedPrimitive_gradient
    (R r : ℝ) (hr : 0 < r) (hrR : r < R) (a : Fin 3 → R3 → HSU2)
    (ha : ∀ i : Fin 3,
      AEStronglyMeasurable (a i) (volume.restrict (Metric.ball (0 : R3) R)) ∧
      Integrable (fun x => ‖a i x‖ ^ 2)
        (volume.restrict (Metric.ball (0 : R3) R)))
    (hsym : ∀ (n : ℕ) (x : R3), x ∈ Metric.ball (0 : R3) r →
      ∀ i j : Fin 3,
        fderiv ℝ (mollifiedCoefficient R r hrR (a j) n) x (basisVector i) =
          fderiv ℝ (mollifiedCoefficient R r hrR (a i) n) x (basisVector j))
    (n : ℕ) (x : R3) (hx : x ∈ Metric.ball (0 : R3) r) (i : Fin 3) :
    fderiv ℝ (normalizedPrimitive R r hrR a n) x (basisVector i) =
      mollifiedCoefficient R r hrR (a i) n x := by
  have hω := mollifiedForm_globalC1 R r hrR a ha n
  have hD : ∀ y ∈ Metric.ball (0 : R3) r,
      HasFDerivAt (mollifiedForm R r hrR a n)
        (fderiv ℝ (mollifiedForm R r hrR a n) y) y :=
    fun y _ => (hω.differentiable (by norm_num) y).hasFDerivAt
  have hS : ∀ y ∈ Metric.ball (0 : R3) r, ∀ v w : R3,
      fderiv ℝ (mollifiedForm R r hrR a n) y v w =
        fderiv ℝ (mollifiedForm R r hrR a n) y w v := by
    intro y hy v w
    exact coefficientForm_fderiv_symmetric
      (fun j => mollifiedCoefficient R r hrR (a j) n) y
      (fun j => ((mollifiedCoefficient_contDiff R r hrR (a j)
        (ha j).1 (ha j).2 n 1).differentiable (by norm_num) y))
      (hsym n y hy) v w
  have hRaw := KPhiLocalPrimitive.segmentPrimitive_hasFDerivAt_on_ball
    (mollifiedForm R r hrR a n) (fderiv ℝ (mollifiedForm R r hrR a n))
    0 r hr hD hS hx
  have hNorm : HasFDerivAt (normalizedPrimitive R r hrR a n)
      (mollifiedForm R r hrR a n x) x :=
    hRaw.sub_const (ballMean r
      (KPhiLocalPrimitive.segmentPrimitive (mollifiedForm R r hrR a n) 0))
  rw [hNorm.fderiv]
  exact coefficientForm_basis _ i

/- Actual strong-L2 Jensen/Tonelli candidate, private LF insertion. -/
/-
CP125 private strong-L2 insertion fragment.
Insert after mollifierRadius_tendsto in the existing canonical namespace.
All declarations below are draft bodies; native type checking has not run.
-/

private theorem strongL2_zeroExtend_hasCompactSupport (R : ℝ) (f : R3 → HSU2) :
    HasCompactSupport (zeroExtend R f) := by
  classical
  have hs : Function.support (zeroExtend R f) ⊆ Metric.ball (0 : R3) R := by
    intro x hx
    by_contra hxb
    have hz : zeroExtend R f x = 0 := by
      change (if x ∈ Metric.ball (0 : R3) R then f x else 0) = 0
      exact if_neg hxb
    exact hx hz
  change IsCompact (tsupport (zeroExtend R f))
  apply (isCompact_closedBall (0 : R3) R).of_isClosed_subset
    (isClosed_tsupport (zeroExtend R f))
  change closure (Function.support (zeroExtend R f)) ⊆ Metric.closedBall (0 : R3) R
  exact closure_minimal (hs.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall

private theorem strongL2_mollified_memLp
    (R r : ℝ) (hrR : r < R) (f : R3 → HSU2)
    (ha : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : R3) R)))
    (ha2 : Integrable (fun x => ‖f x‖ ^ 2)
      (volume.restrict (Metric.ball (0 : R3) R))) (n : ℕ) :
    MemLp (mollifiedCoefficient R r hrR f n) 2 (volume : Measure R3) := by
  have hc := (mollifiedCoefficient_contDiff R r hrR f ha ha2 n ⊤).continuous
  have hs : HasCompactSupport (mollifiedCoefficient R r hrR f n) := by
    exact (mollifierKernel_hasCompactSupport R r hrR n).convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (strongL2_zeroExtend_hasCompactSupport R f)
  exact hc.memLp_of_hasCompactSupport hs

private theorem strongL2_weighted_jensen
    (k : R3 → ℝ) (hk : Continuous k) (hknn : ∀ x, 0 ≤ k x)
    (hki : Integrable k (volume : Measure R3)) (hkm : (∫ x, k x) = 1)
    (g : R3 → HSU2)
    (hkg : Integrable (fun x => k x • g x) (volume : Measure R3))
    (hkg2 : Integrable (fun x => k x * ‖g x‖ ^ 2) (volume : Measure R3)) :
    ‖∫ x, k x • g x‖ ^ 2 ≤ ∫ x, k x * ‖g x‖ ^ 2 := by
  letI : NormedAddCommGroup HSU2 := WithLp.instProdNormedAddCommGroup 2 ℝ ℂ
  let s : R3 → ℝ := fun x => Real.sqrt (k x)
  let w : R3 → ℝ := fun x => s x * ‖g x‖
  have hsnonneg (x : R3) : 0 ≤ s x := Real.sqrt_nonneg _
  have hsq (x : R3) : s x ^ 2 = k x := Real.sq_sqrt (hknn x)
  have hsm : AEStronglyMeasurable s (volume : Measure R3) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hki.aestronglyMeasurable
  have hwm_eq (x : R3) : w x = ‖k x • g x‖ / s x := by
    by_cases hx : k x = 0
    · simp [s, w, hx]
    · have hsne : s x ≠ 0 := by
        intro hz
        have hh := hsq x
        rw [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
        exact hx hh.symm
      apply (eq_div_iff hsne).2
      rw [norm_smul, Real.norm_of_nonneg (hknn x)]
      dsimp only [w]
      calc
        s x * ‖g x‖ * s x = s x ^ 2 * ‖g x‖ := by ring
        _ = k x * ‖g x‖ := by rw [hsq x]
  have hwm : AEStronglyMeasurable w (volume : Measure R3) := by
    have hm : AEMeasurable (fun x => ‖k x • g x‖ / s x)
        (volume : Measure R3) :=
      hkg.aestronglyMeasurable.norm.aemeasurable.div hsm.aemeasurable
    exact hm.aestronglyMeasurable.congr
      (Filter.Eventually.of_forall (fun x => (hwm_eq x).symm))
  have hwq (x : R3) : w x ^ 2 = k x * ‖g x‖ ^ 2 := by
    dsimp only [w]
    rw [mul_pow, hsq x]
  have hsi : Integrable (fun x => s x ^ 2) (volume : Measure R3) :=
    hki.congr (Filter.Eventually.of_forall (fun x => (hsq x).symm))
  have hwi : Integrable (fun x => w x ^ 2) (volume : Measure R3) :=
    hkg2.congr (Filter.Eventually.of_forall (fun x => (hwq x).symm))
  have hs2 : MemLp s 2 (volume : Measure R3) :=
    (memLp_two_iff_integrable_sq hsm).2 hsi
  have hw2 : MemLp w 2 (volume : Measure R3) :=
    (memLp_two_iff_integrable_sq hwm).2 hwi
  have h22 : (2 : ℝ).HolderConjugate 2 := by
    norm_num [Real.holderConjugate_iff]
  have hCS : (∫ x, s x * w x) ≤
      (∫ x, s x ^ 2) ^ (1 / (2 : ℝ)) *
        (∫ x, w x ^ 2) ^ (1 / (2 : ℝ)) := by
    simpa only [Real.rpow_two] using
      (integral_mul_le_Lp_mul_Lq_of_nonneg h22
        (Filter.Eventually.of_forall hsnonneg)
        (Filter.Eventually.of_forall
          (fun x => mul_nonneg (hsnonneg x) (norm_nonneg (g x))))
        (by simpa using hs2) (by simpa using hw2))
  have hSi : (∫ x, s x ^ 2) = 1 := by
    calc
      (∫ x, s x ^ 2) = ∫ x, k x :=
        integral_congr_ae (Filter.Eventually.of_forall hsq)
      _ = 1 := hkm
  have hWi : (∫ x, w x ^ 2) = ∫ x, k x * ‖g x‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall hwq)
  have hSW (x : R3) : s x * w x = k x * ‖g x‖ := by
    dsimp only [w]
    calc
      s x * (s x * ‖g x‖) = s x ^ 2 * ‖g x‖ := by ring
      _ = k x * ‖g x‖ := by rw [hsq x]
  have hCS' : (∫ x, k x * ‖g x‖) ≤
      Real.sqrt (∫ x, k x * ‖g x‖ ^ 2) := by
    calc
      (∫ x, k x * ‖g x‖) = ∫ x, s x * w x :=
        integral_congr_ae (Filter.Eventually.of_forall (fun x => (hSW x).symm))
      _ ≤ (∫ x, s x ^ 2) ^ (1 / (2 : ℝ)) *
          (∫ x, w x ^ 2) ^ (1 / (2 : ℝ)) := hCS
      _ = Real.sqrt (∫ x, k x * ‖g x‖ ^ 2) := by
        rw [hSi, hWi]
        simp [Real.sqrt_eq_rpow]
  have hnorm : ‖∫ x, k x • g x‖ ≤ ∫ x, k x * ‖g x‖ := by
    calc
      ‖∫ x, k x • g x‖ ≤ ∫ x, ‖k x • g x‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ x, k x * ‖g x‖ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [norm_smul, Real.norm_of_nonneg (hknn x)]
  have hI : 0 ≤ ∫ x, k x * ‖g x‖ ^ 2 :=
    integral_nonneg (fun x => mul_nonneg (hknn x) (sq_nonneg _))
  have hroot := hnorm.trans hCS'
  have hm := mul_nonneg (sub_nonneg.mpr hroot)
    (add_nonneg (Real.sqrt_nonneg (∫ x, k x * ‖g x‖ ^ 2))
      (norm_nonneg (∫ x, k x • g x)))
  nlinarith [Real.sq_sqrt hI]

private theorem strongL2_norm_sub_sq_le (u v : HSU2) :
    ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h := norm_sub_le u v
  have hm := mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v)) (norm_nonneg (u - v)))
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private theorem strongL2_sqnorm_toLp (g : R3 → HSU2)
    (hg : MemLp g 2 (volume : Measure R3)) :
    (∫ x, ‖g x‖ ^ 2) = ‖hg.toLp g‖ ^ 2 := by
  calc
    (∫ x, ‖g x‖ ^ 2) = ∫ x, ‖(hg.toLp g) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
    _ = ‖hg.toLp g‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using
        (MeasureTheory.L2.inner_def (𝕜 := ℝ) (hg.toLp g) (hg.toLp g)).symm

private theorem strongL2_translation_sq_integral
    (F : R3 → HSU2) (hF : MemLp F 2 (volume : Measure R3)) (h : R3) :
    (∫ x, ‖F (x - h) - F x‖ ^ 2) =
      ‖globalL2Translate h (hF.toLp F) - hF.toLp F‖ ^ 2 := by
  let U : Lp HSU2 2 (volume : Measure R3) := hF.toLp F
  have htr : (globalL2Translate h U : R3 → HSU2) =ᵐ[volume]
      (fun x => F (x - h)) := by
    have hLp : globalL2Translate h U =
        (hF.comp_measurePreserving
          (measurePreserving_vadd (-h) (volume : Measure R3))).toLp
            (fun x => F ((-h) + x)) := by
      change (DomAddAct.mk (-h) : DomAddAct R3) +ᵥ hF.toLp F = _
      simpa only [vadd_eq_add] using (DomAddAct.mk_vadd_toLp (-h) hF)
    rw [hLp]
    filter_upwards
      [(hF.comp_measurePreserving
        (measurePreserving_vadd (-h) (volume : Measure R3))).coeFn_toLp] with x hx
    simpa only [Function.comp_def, vadd_eq_add, sub_eq_add_neg, add_comm] using hx
  have hU : (U : R3 → HSU2) =ᵐ[volume] F := hF.coeFn_toLp
  have hdiff : (globalL2Translate h U - U : Lp HSU2 2 (volume : Measure R3)) =ᵐ[volume]
      (fun x => F (x - h) - F x) :=
    (Lp.coeFn_sub _ _).trans (htr.sub hU)
  calc
    (∫ x, ‖F (x - h) - F x‖ ^ 2) =
        ∫ x, ‖(globalL2Translate h U - U) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hdiff] with x hx
      rw [hx]
    _ = ‖globalL2Translate h U - U‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using
        (MeasureTheory.L2.inner_def (𝕜 := ℝ) (globalL2Translate h U - U)
          (globalL2Translate h U - U)).symm

private theorem strongL2_jensen_tonelli
    (R r : ℝ) (hrR : r < R) (f : R3 → HSU2)
    (ha : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : R3) R)))
    (ha2 : Integrable (fun x => ‖f x‖ ^ 2)
      (volume.restrict (Metric.ball (0 : R3) R))) (n : ℕ) :
    let hF : MemLp (zeroExtend R f) 2 (volume : Measure R3) := zeroExtend_memLp R f ha ha2
    let U : Lp HSU2 2 (volume : Measure R3) := hF.toLp (zeroExtend R f)
    Integrable (fun t => mollifierKernel R r hrR n t *
      ‖globalL2Translate t U - U‖ ^ 2) (volume : Measure R3) ∧
    (∫ x, ‖mollifiedCoefficient R r hrR f n x - zeroExtend R f x‖ ^ 2) ≤
      ∫ t, mollifierKernel R r hrR n t * ‖globalL2Translate t U - U‖ ^ 2 := by
  dsimp only
  let F := zeroExtend R f
  let k := mollifierKernel R r hrR n
  have hF := zeroExtend_memLp R f ha ha2
  have hFi : Integrable F (volume : Measure R3) := zeroExtend_integrable R f ha ha2
  have hF2 : Integrable (fun x => ‖F x‖ ^ 2) (volume : Measure R3) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hki : Integrable k (volume : Measure R3) := mollifierKernel_integrable R r hrR n
  have hkc : Continuous k := (mollifierKernel_contDiff R r hrR n ⊤).continuous
  have hknn : ∀ t, 0 ≤ k t := mollifierKernel_nonneg R r hrR n
  let J : R3 × R3 → ℝ := fun p => k p.2 * ‖F (p.1 - p.2) - F p.1‖ ^ 2
  have hshift : AEStronglyMeasurable (fun p : R3 × R3 => F (p.1 - p.2))
      ((volume : Measure R3).prod volume) := by
    simpa only [ContinuousLinearMap.lsmul_apply, one_smul] using
      ((aestronglyMeasurable_const :
        AEStronglyMeasurable (fun _ : R3 => (1 : ℝ)) volume).convolution_integrand
          (ContinuousLinearMap.lsmul ℝ ℝ) hF.aestronglyMeasurable)
  have hJm : AEStronglyMeasurable J ((volume : Measure R3).prod volume) :=
    hkc.aestronglyMeasurable.comp_snd.mul
      ((hshift.sub hF.aestronglyMeasurable.comp_fst).norm.pow 2)
  have hJ1 : Integrable (fun p : R3 × R3 => k p.2 * ‖F (p.1 - p.2)‖ ^ 2)
      ((volume : Measure R3).prod volume) := by
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      hki.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hF2
  have hJ2 : Integrable (fun p : R3 × R3 => ‖F p.1‖ ^ 2 * k p.2)
      ((volume : Measure R3).prod volume) := hF2.mul_prod hki
  have hJi : Integrable J ((volume : Measure R3).prod volume) := by
    apply ((hJ1.add hJ2).const_mul 2).mono' hJm
    filter_upwards with p
    rw [Real.norm_of_nonneg (mul_nonneg (hknn p.2) (sq_nonneg _))]
    calc
      k p.2 * ‖F (p.1 - p.2) - F p.1‖ ^ 2 ≤
          k p.2 * (2 * (‖F (p.1 - p.2)‖ ^ 2 + ‖F p.1‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (strongL2_norm_sub_sq_le _ _) (hknn p.2)
      _ = 2 * (k p.2 * ‖F (p.1 - p.2)‖ ^ 2 + ‖F p.1‖ ^ 2 * k p.2) := by ring
  have hsec : ∀ᵐ x ∂(volume : Measure R3),
      Integrable (fun t => J (x, t)) (volume : Measure R3) :=
    ((integrable_prod_iff hJm).1 hJi).1
  have hcsec : ∀ᵐ x ∂(volume : Measure R3),
      ConvolutionExistsAt k F x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hki.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hFi
  have hJensen : ∀ᵐ x ∂(volume : Measure R3),
      ‖mollifiedCoefficient R r hrR f n x - F x‖ ^ 2 ≤ ∫ t, J (x, t) := by
    filter_upwards [hsec, hcsec] with x hx hc
    have hcint : Integrable (fun t => k t • F (x - t)) (volume : Measure R3) := by
      simpa only [ContinuousLinearMap.lsmul_apply] using hc.integrable
    have hconst : Integrable (fun t => k t • F x) (volume : Measure R3) :=
      hki.smul_const (F x)
    have hdiff : Integrable (fun t => k t • (F (x - t) - F x))
        (volume : Measure R3) := by
      letI : NormedAddCommGroup HSU2 := WithLp.instProdNormedAddCommGroup 2 ℝ ℂ
      have hsub : Integrable
          ((fun t : R3 => k t • F (x - t)) - (fun t : R3 => k t • F x))
          (volume : Measure R3) := hcint.sub hconst
      refine hsub.congr (Filter.Eventually.of_forall ?_)
      intro t
      change k t • F (x - t) - k t • F x = k t • (F (x - t) - F x)
      exact (smul_sub (k t) (F (x - t)) (F x)).symm
    have hEq : (∫ t, k t • (F (x - t) - F x)) =
        mollifiedCoefficient R r hrR f n x - F x := by
      calc
        (∫ t, k t • (F (x - t) - F x)) =
            (∫ t, k t • F (x - t)) - ∫ t, k t • F x := by
          simpa only [smul_sub] using integral_sub hcint hconst
        _ = (∫ t, k t • F (x - t)) - F x := by
          rw [integral_smul_const, mollifierKernel_mass R r hrR n, one_smul]
        _ = mollifiedCoefficient R r hrR f n x - F x := rfl
    have hj := strongL2_weighted_jensen k hkc hknn hki
      (mollifierKernel_mass R r hrR n) (fun t => F (x - t) - F x) hdiff hx
    rw [hEq] at hj
    exact hj
  have hInner (t : R3) : (∫ x, J (x, t)) =
      k t * ‖globalL2Translate t (hF.toLp F) - hF.toLp F‖ ^ 2 := by
    change (∫ x, k t * ‖F (x - t) - F x‖ ^ 2) = _
    rw [integral_const_mul, strongL2_translation_sq_integral F hF t]
  constructor
  · exact hJi.integral_prod_right.congr (Filter.Eventually.of_forall hInner)
  · have he := (strongL2_mollified_memLp R r hrR f ha ha2 n).sub hF
    have hei : Integrable (fun x =>
        ‖mollifiedCoefficient R r hrR f n x - F x‖ ^ 2) (volume : Measure R3) :=
      (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).1 he
    calc
      (∫ x, ‖mollifiedCoefficient R r hrR f n x - F x‖ ^ 2) ≤
          ∫ x, ∫ t, J (x, t) :=
        integral_mono_ae hei hJi.integral_prod_left hJensen
      _ = ∫ t, ∫ x, J (x, t) := integral_integral_swap hJi
      _ = ∫ t, k t * ‖globalL2Translate t (hF.toLp F) - hF.toLp F‖ ^ 2 := by
        exact integral_congr_ae (Filter.Eventually.of_forall hInner)

private theorem mollifiedCoefficient_strongL2 :
∀ (R r : ℝ) (hr : 0 < r) (hrR : r < R) (f : R3 → HSU2),
  AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : R3) R)) →
  Integrable (fun x => ‖f x‖ ^ 2)
    (volume.restrict (Metric.ball (0 : R3) R)) →
  (∀ n : ℕ, MemLp (mollifiedCoefficient R r hrR f n) 2
    (volume : Measure R3)) ∧
  Tendsto
    (fun n : ℕ => eLpNorm
      (fun x => mollifiedCoefficient R r hrR f n x - zeroExtend R f x)
      2 (volume : Measure R3))
    atTop (𝓝 (0 : ℝ≥0∞)) := by
  intro R r hr hrR f ha ha2
  have hm (n : ℕ) := strongL2_mollified_memLp R r hrR f ha ha2 n
  have hF := zeroExtend_memLp R f ha ha2
  let F := zeroExtend R f
  let U : Lp HSU2 2 (volume : Measure R3) := hF.toLp F
  have hbound (n : ℕ) := strongL2_jensen_tonelli R r hrR f ha ha2 n
  have hGzero : Tendsto (fun t : R3 => ‖globalL2Translate t U - U‖ ^ 2)
      (𝓝 (0 : R3)) (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (globalL2Translate_norm_sub_tendsto U).pow 2
  have hG : Tendsto
      (fun n : ℕ => ∫ t, mollifierKernel R r hrR n t *
        ‖globalL2Translate t U - U‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    have hsmall : ∀ᶠ t : R3 in 𝓝 (0 : R3),
        ‖globalL2Translate t U - U‖ ^ 2 < ε / 2 :=
      hGzero.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
    obtain ⟨δ, hδ, hδsmall⟩ := Metric.mem_nhds_iff.1 hsmall
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((mollifierRadius_tendsto R r hrR).eventually (Iio_mem_nhds hδ))
    refine ⟨N, ?_⟩
    intro n hn
    have hrad : mollifierRadius R r n < δ := hN n hn
    have hint := (hbound n).1
    have hnonneg : 0 ≤ ∫ t, mollifierKernel R r hrR n t *
        ‖globalL2Translate t U - U‖ ^ 2 :=
      integral_nonneg (fun t => mul_nonneg
        (mollifierKernel_nonneg R r hrR n t) (sq_nonneg _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    calc
      (∫ t, mollifierKernel R r hrR n t * ‖globalL2Translate t U - U‖ ^ 2) ≤
          ∫ t, mollifierKernel R r hrR n t * (ε / 2) := by
        apply integral_mono hint ((mollifierKernel_integrable R r hrR n).mul_const (ε / 2))
        intro t
        by_cases hkt : mollifierKernel R r hrR n t = 0
        · simp only [hkt, zero_mul, le_refl]
        · have hts : t ∈ tsupport (mollifierKernel R r hrR n) :=
            subset_closure hkt
          rw [mollifierKernel_tsupport R r hrR n] at hts
          have htd : t ∈ Metric.ball (0 : R3) δ :=
            (Metric.mem_closedBall.1 hts).trans_lt hrad
          exact mul_le_mul_of_nonneg_left (hδsmall htd).le
            (mollifierKernel_nonneg R r hrR n t)
      _ = ε / 2 := by
        rw [integral_mul_const, mollifierKernel_mass R r hrR n, one_mul]
      _ < ε := by linarith
  have he (n : ℕ) : MemLp
      (fun x => mollifiedCoefficient R r hrR f n x - F x) 2
      (volume : Measure R3) := (hm n).sub hF
  let V (n : ℕ) : Lp HSU2 2 (volume : Measure R3) :=
    (he n).toLp (fun x => mollifiedCoefficient R r hrR f n x - F x)
  have hsq : Tendsto (fun n : ℕ => ‖V n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hG
    rw [← strongL2_sqnorm_toLp
      (fun x => mollifiedCoefficient R r hrR f n x - F x) (he n)]
    exact (hbound n).2
  have hnorm : Tendsto (fun n : ℕ => ‖V n‖) atTop (𝓝 (0 : ℝ)) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht
  refine ⟨hm, ?_⟩
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  convert ht using 1
  · funext n
    change eLpNorm (fun x => mollifiedCoefficient R r hrR f n x - F x) 2 volume =
      ENNReal.ofReal ‖V n‖
    rw [Lp.norm_toLp]
    exact (ENNReal.ofReal_toReal (he n).eLpNorm_ne_top).symm
  · simp


private theorem L2_norm_sq_toLp (μ : Measure R3) (f : R3 → HSU2)
    (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    ‖hf.toLp f‖ ^ 2 = inner ℝ (hf.toLp f) (hf.toLp f) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, inner ℝ (hf.toLp f x) (hf.toLp f x) ∂μ :=
      MeasureTheory.L2.inner_def _ _
    _ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      simp only [hx, real_inner_self_eq_norm_sq]

/-- Finite quantitative control proves Cauchy; it is not an input to WL1. -/
private theorem cauchySeq_of_three_sq_control (μ : Measure R3)
    (C : ℝ) (hC : 0 ≤ C)
    (U : ℕ → Lp HSU2 2 μ) (G : Fin 3 → ℕ → Lp HSU2 2 μ)
    (hG : ∀ i : Fin 3, CauchySeq (G i))
    (hcontrol : ∀ m n : ℕ,
      ‖U m - U n‖ ^ 2 ≤ C * ∑ i : Fin 3, ‖G i m - G i n‖ ^ 2) :
    CauchySeq U := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  let D : ℝ := 3 * C + 1
  let δ : ℝ := ε / D
  have hD : 0 < D := by dsimp [D]; positivity
  have hδ : 0 < δ := div_pos hε hD
  obtain ⟨N₀, hN₀⟩ := (Metric.cauchySeq_iff.1 (hG 0)) δ hδ
  obtain ⟨N₁, hN₁⟩ := (Metric.cauchySeq_iff.1 (hG 1)) δ hδ
  obtain ⟨N₂, hN₂⟩ := (Metric.cauchySeq_iff.1 (hG 2)) δ hδ
  let N : ℕ := max N₀ (max N₁ N₂)
  have h₀ : N₀ ≤ N := Nat.le_max_left _ _
  have h₁ : N₁ ≤ N := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have h₂ : N₂ ≤ N := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hdist : ∀ i : Fin 3, ‖G i m - G i n‖ < δ := by
    intro i
    fin_cases i
    · have hbound : ‖G (0 : Fin 3) m - G (0 : Fin 3) n‖ < δ := by
        simpa only [dist_eq_norm] using hN₀ m (h₀.trans hm) n (h₀.trans hn)
      have hindex : (0 : Fin 3) = (⟨0, by decide⟩ : Fin 3) := by decide
      exact Eq.mp (congrArg (fun j : Fin 3 => ‖G j m - G j n‖ < δ) hindex) hbound
    · have hbound : ‖G (1 : Fin 3) m - G (1 : Fin 3) n‖ < δ := by
        simpa only [dist_eq_norm] using hN₁ m (h₁.trans hm) n (h₁.trans hn)
      have hindex : (1 : Fin 3) = (⟨1, by decide⟩ : Fin 3) := by decide
      exact Eq.mp (congrArg (fun j : Fin 3 => ‖G j m - G j n‖ < δ) hindex) hbound
    · have hbound : ‖G (2 : Fin 3) m - G (2 : Fin 3) n‖ < δ := by
        simpa only [dist_eq_norm] using hN₂ m (h₂.trans hm) n (h₂.trans hn)
      have hindex : (2 : Fin 3) = (⟨2, by decide⟩ : Fin 3) := by decide
      exact Eq.mp (congrArg (fun j : Fin 3 => ‖G j m - G j n‖ < δ) hindex) hbound
  have hsq : ∀ i : Fin 3, ‖G i m - G i n‖ ^ 2 ≤ δ ^ 2 := by
    intro i
    exact le_of_lt ((sq_lt_sq₀ (norm_nonneg _) hδ.le).2 (hdist i))
  have hsum : (∑ i : Fin 3, ‖G i m - G i n‖ ^ 2) ≤ 3 * δ ^ 2 := by
    simpa using (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hsq i))
  have hDδ : D * δ = ε := by
    dsimp only [δ]
    field_simp [hD.ne']
  have hgap : 3 * C < D ^ 2 := by
    dsimp [D]
    nlinarith [sq_nonneg (3 * C)]
  have hscaled : (3 * C) * δ ^ 2 < D ^ 2 * δ ^ 2 :=
    mul_lt_mul_of_pos_right hgap (pow_pos hδ 2)
  have hlast : C * (3 * δ ^ 2) < ε ^ 2 := by
    calc
      C * (3 * δ ^ 2) = (3 * C) * δ ^ 2 := by ring
      _ < D ^ 2 * δ ^ 2 := hscaled
      _ = (D * δ) ^ 2 := (mul_pow D δ 2).symm
      _ = ε ^ 2 := by rw [hDδ]
  have hnormsq : ‖U m - U n‖ ^ 2 < ε ^ 2 :=
    (hcontrol m n).trans_lt ((mul_le_mul_of_nonneg_left hsum hC).trans_lt hlast)
  have hnorm : ‖U m - U n‖ < ε :=
    (sq_lt_sq₀ (norm_nonneg _) hε.le).1 hnormsq
  simpa only [dist_eq_norm] using hnorm

private theorem normalized_pair_L2_sq_control
    (r : ℝ) (hr : 0 < r) (q p : R3 → HSU2)
    (hq : ContDiff ℝ 1 q) (hp : ContDiff ℝ 1 p)
    (hmq : ballMean r q = 0) (hmp : ballMean r p = 0)
    (hqL : MemLp q 2 (volume.restrict (Metric.ball (0 : R3) r)))
    (hpL : MemLp p 2 (volume.restrict (Metric.ball (0 : R3) r)))
    (hdq : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ q x (basisVector i)) 2
      (volume.restrict (Metric.ball (0 : R3) r)))
    (hdp : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ p x (basisVector i)) 2
      (volume.restrict (Metric.ball (0 : R3) r))) :
    ‖hqL.toLp q - hpL.toLp p‖ ^ 2 ≤
      (96 * r ^ 2) * ∑ i : Fin 3,
        ‖(hdq i).toLp (fun x => fderiv ℝ q x (basisVector i)) -
          (hdp i).toLp (fun x => fderiv ℝ p x (basisVector i))‖ ^ 2 := by
  let μr : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
  have hfinite : (volume : Measure R3) (Metric.ball (0 : R3) r) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : R3) r).measure_lt_top)
  letI : IsFiniteMeasure μr := ⟨by simpa [μr] using hfinite⟩
  have hmean : ballMean r (q - p) = 0 := by
    change ((volume (Metric.ball (0 : R3) r)).toReal)⁻¹ •
      (∫ x, q x - p x ∂μr) = 0
    rw [integral_sub (MemLp.integrable (by norm_num) hqL)
      (MemLp.integrable (by norm_num) hpL), smul_sub]
    change ballMean r q - ballMean r p = 0
    rw [hmq, hmp, sub_self]
  have hDf : ∀ x : R3,
      fderiv ℝ (q - p) x = fderiv ℝ q x - fderiv ℝ p x := by
    intro x
    exact ((hq.differentiable (by norm_num) x).hasFDerivAt.sub
      (hp.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have h96 := (meanPoincare_component_sq_96 r hr (q - p) (hq.sub hp)).2
  have h96' : (∫ x, ‖q x - p x‖ ^ 2 ∂μr) ≤
      (96 * r ^ 2) * ∑ i : Fin 3,
        ∫ x, ‖fderiv ℝ q x (basisVector i) - fderiv ℝ p x (basisVector i)‖ ^ 2 ∂μr := by
    simpa only [hmean, sub_zero, Pi.sub_apply, hDf, ContinuousLinearMap.sub_apply] using h96
  have hU : ‖hqL.toLp q - hpL.toLp p‖ ^ 2 =
      ∫ x, ‖q x - p x‖ ^ 2 ∂μr := by
    rw [← MemLp.toLp_sub hqL hpL]
    exact L2_norm_sq_toLp μr (q - p) (hqL.sub hpL)
  have hGi : ∀ i : Fin 3,
      ‖(hdq i).toLp (fun x => fderiv ℝ q x (basisVector i)) -
        (hdp i).toLp (fun x => fderiv ℝ p x (basisVector i))‖ ^ 2 =
        ∫ x, ‖fderiv ℝ q x (basisVector i) - fderiv ℝ p x (basisVector i)‖ ^ 2 ∂μr := by
    intro i
    rw [← MemLp.toLp_sub (hdq i) (hdp i)]
    exact L2_norm_sq_toLp μr _ ((hdq i).sub (hdp i))
  rw [hU]
  simp_rw [hGi]
  exact h96'

/-- Fixed closed WL1: actual normalized approximants and proved Cauchy. -/
private theorem local_normalized_approximants :
∀ (R r : ℝ) (a : Fin 3 → R3 → HSU2),
  0 < r → r < R →
  let μR : Measure R3 := volume.restrict (Metric.ball (0 : R3) R)
  let μr : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
  let e : Fin 3 → R3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  (∀ i : Fin 3,
    AEStronglyMeasurable (a i) μR ∧
      Integrable (fun x => ‖a i x‖ ^ 2) μR) →
  (∀ (i j : Fin 3) (φ : R3 → ℝ) (v : HSU2),
    ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball (0 : R3) R →
    (∫ x, inner ℝ (a j x) v * (fderiv ℝ φ x (e i)) ∂μR) =
      (∫ x, inner ℝ (a i x) v * (fderiv ℝ φ x (e j)) ∂μR)) →
  ∃ (q : ℕ → R3 → HSU2)
      (hq : ∀ n : ℕ, MemLp (q n) 2 μr),
    (∀ n : ℕ, ContDiff ℝ 1 (q n)) ∧
    (∀ n : ℕ, ballMean r (q n) = 0) ∧
    (∀ (n : ℕ) (i : Fin 3),
      MemLp (fun x => fderiv ℝ (q n) x (e i)) 2 μr) ∧
    (∀ i : Fin 3,
      Tendsto
        (fun n : ℕ => eLpNorm
          (fun x => fderiv ℝ (q n) x (e i) - a i x) 2 μr)
        atTop (𝓝 (0 : ℝ≥0∞))) ∧
    CauchySeq (fun n : ℕ => (hq n).toLp (q n)) := by
  intro R r a hr hrR
  dsimp only
  intro ha hcurl
  let μr : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
  let q : ℕ → R3 → HSU2 := normalizedPrimitive R r hrR a
  have hqC1 : ∀ n : ℕ, ContDiff ℝ 1 (q n) :=
    normalizedPrimitive_globalC1 R r hrR a ha
  have hq : ∀ n : ℕ, MemLp (q n) 2 μr :=
    fun n => globalC1_memLp_ball r (q n) (hqC1 n)
  have hqmean : ∀ n : ℕ, ballMean r (q n) = 0 :=
    normalizedPrimitive_mean_zero R r hr hrR a ha
  have hdq : ∀ (n : ℕ) (i : Fin 3),
      MemLp (fun x => fderiv ℝ (q n) x (basisVector i)) 2 μr :=
    fun n i => globalC1_derivative_memLp_ball r (q n) (hqC1 n) i
  have hsym : ∀ (n : ℕ) (x : R3), x ∈ Metric.ball (0 : R3) r →
      ∀ i j : Fin 3,
        fderiv ℝ (mollifiedCoefficient R r hrR (a j) n) x (basisVector i) =
          fderiv ℝ (mollifiedCoefficient R r hrR (a i) n) x (basisVector j) := by
    exact mollifiedCoefficient_weakcurl R r hr hrR a ha hcurl
  have hD : ∀ (n : ℕ) (x : R3), x ∈ Metric.ball (0 : R3) r →
      ∀ i : Fin 3,
        fderiv ℝ (q n) x (basisVector i) =
          mollifiedCoefficient R r hrR (a i) n x :=
    fun n x hx i => normalizedPrimitive_gradient R r hr hrR a ha hsym n x hx i
  have hgrad : ∀ i : Fin 3,
      Tendsto
        (fun n : ℕ => eLpNorm
          (fun x => fderiv ℝ (q n) x (basisVector i) - a i x) 2 μr)
        atTop (𝓝 (0 : ℝ≥0∞)) := by
    intro i
    have hStrong := (mollifiedCoefficient_strongL2 R r hr hrR (a i)
      (ha i).1 (ha i).2).2
    have hUpper : ∀ n : ℕ,
        eLpNorm (fun x => fderiv ℝ (q n) x (basisVector i) - a i x) 2 μr ≤
          eLpNorm (fun x => mollifiedCoefficient R r hrR (a i) n x -
            zeroExtend R (a i) x) 2 (volume : Measure R3) := by
      intro n
      have hAe : (fun x => fderiv ℝ (q n) x (basisVector i) - a i x) =ᵐ[μr]
          (fun x => mollifiedCoefficient R r hrR (a i) n x - zeroExtend R (a i) x) := by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
        have hxR : x ∈ Metric.ball (0 : R3) R :=
          Metric.ball_subset_ball hrR.le hx
        rw [hD n x hx i]
        simp only [zeroExtend, Set.indicator_of_mem hxR]
      rw [eLpNorm_congr_ae hAe]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) from tendsto_const_nhds)
      hStrong (fun _ => bot_le) hUpper
  have hmemA (i : Fin 3) : MemLp (a i) 2 μr := by
    have hA : MemLp (a i) 2 (volume.restrict (Metric.ball (0 : R3) R)) :=
      (memLp_two_iff_integrable_sq_norm (ha i).1).2 (ha i).2
    exact MemLp.mono_measure
      (Measure.restrict_mono_set volume (Metric.ball_subset_ball hrR.le)) hA
  let U : ℕ → Lp HSU2 2 μr := fun n => (hq n).toLp (q n)
  let G : Fin 3 → ℕ → Lp HSU2 2 μr := fun i n =>
    (hdq n i).toLp (fun x => fderiv ℝ (q n) x (basisVector i))
  have hG : ∀ i : Fin 3, CauchySeq (G i) := by
    intro i
    have hT : Tendsto (G i) atTop (𝓝 ((hmemA i).toLp (a i))) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
        (fun n x => fderiv ℝ (q n) x (basisVector i))
        (fun n => hdq n i) (a i) (hmemA i)).2 (hgrad i)
    exact hT.cauchySeq
  have hControl : ∀ m n : ℕ,
      ‖U m - U n‖ ^ 2 ≤ (96 * r ^ 2) * ∑ i : Fin 3, ‖G i m - G i n‖ ^ 2 := by
    intro m n
    exact normalized_pair_L2_sq_control r hr (q m) (q n)
      (hqC1 m) (hqC1 n) (hqmean m) (hqmean n) (hq m) (hq n)
      (hdq m) (hdq n)
  have hC : CauchySeq U :=
    cauchySeq_of_three_sq_control μr (96 * r ^ 2) (by positivity) U G hG hControl
  exact ⟨q, hq, hqC1, hqmean, hdq, hgrad, hC⟩

/-
Frozen WL2 candidate-body insertion; exact closed public1102 is retained.
The exact private WL1 construction above is consumed internally, not as a new premise.
This entire module remains unregistered and TC UNKNOWN.
-/
/-
CP125 WL2 insertion fragment only. Insert inside the canonical namespace
KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive, after
its actual R3/HSU2/ballMean definitions and private local_normalized_approximants.
No imports, namespace, section, context, model, or public premises are added here.
The public whole type below is literal 1102 bytes / 35cfa3cf... .
Source draft: no Lean/parser/probe/Native was run; TC/kernel remain UNKNOWN.
Required imports and original input pins are recorded in STATUS.json.
-/

private theorem kphi_L2_limit_with_tests
    {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure α) (u_n : ℕ → Lp E 2 μ) (hC : CauchySeq u_n) :
    ∃ u : Lp E 2 μ,
      Tendsto u_n atTop (𝓝 u) ∧
        ∀ L : (Lp E 2 μ) →L[ℝ] F,
          Tendsto (fun n => L (u_n n)) atTop (𝓝 (L u)) := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  rcases cauchySeq_tendsto_of_complete hC with ⟨u, hu⟩
  refine ⟨u, hu, ?_⟩
  intro L
  exact (L.continuous.tendsto u).comp hu

/-- The genuine scalarized L2 test, with the original scalar product and measure. -/
private theorem wl2_scalar_smul_memLp
    (μ : Measure R3) [IsFiniteMeasure μ]
    (k : R3 → ℝ) (hk : Continuous k) (hkc : HasCompactSupport k)
    (v : HSU2) : MemLp (fun x => k x • v) 2 μ := by
  have hcompact : HasCompactSupport (fun x : R3 => k x • v) :=
    hkc.smul_right
  exact (hk.smul continuous_const).memLp_of_hasCompactSupport hcompact

/-- An actual L2 innerSL test is the desired integral on a fixed representative.
Only the test's single AE representative equality is used for this fixed test. -/
private theorem wl2_inner_test_rep
    (μ : Measure R3) (U : Lp HSU2 2 μ)
    (k : R3 → ℝ) (v : HSU2)
    (hk : MemLp (fun x => k x • v) 2 μ) :
    inner ℝ (hk.toLp (fun x => k x • v)) U =
      ∫ x, inner ℝ (U x) v * k x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.coeFn_toLp] with x hx
  rw [hx]
  simp only [real_inner_smul_left, real_inner_comm, mul_comm]

/-- The same test on a toLp approximant, transported only by its actual AE equality. -/
private theorem wl2_inner_test_toLp
    (μ : Measure R3) (f : R3 → HSU2) (hf : MemLp f 2 μ)
    (k : R3 → ℝ) (v : HSU2)
    (hk : MemLp (fun x => k x • v) 2 μ) :
    inner ℝ (hk.toLp (fun x => k x • v)) (hf.toLp f) =
      ∫ x, inner ℝ (f x) v * k x ∂μ := by
  rw [wl2_inner_test_rep]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- Classical compact-test IBP, first on genuine global volume and then restricted.
The restricted ball measure is never treated as a Haar measure. -/
private theorem wl2_coordinate_ibp
    (r : ℝ) (q : R3 → HSU2) (φ : R3 → ℝ)
    (e : R3) (v : HSU2)
    (hq : ContDiff ℝ 1 q) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ)
    (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ Metric.ball (0 : R3) r) :
    (∫ x, inner ℝ (q x) v * fderiv ℝ φ x e
      ∂(volume.restrict (Metric.ball (0 : R3) r))) =
      -(∫ x, inner ℝ (fderiv ℝ q x e) v * φ x
        ∂(volume.restrict (Metric.ball (0 : R3) r))) := by
  let B : HSU2 →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).comp (innerSL ℝ v)
  have hB (w : HSU2) (t : ℝ) : B w t = inner ℝ w v * t := by
    change inner ℝ v w * t = inner ℝ w v * t
    rw [real_inner_comm]
  have cq : Continuous (fun x => inner ℝ (q x) v) :=
    hq.continuous.inner continuous_const
  have cdq : Continuous (fun x => inner ℝ (fderiv ℝ q x e) v) :=
    ((hq.continuous_fderiv (by norm_num)).clm_apply continuous_const).inner
      continuous_const
  have cdφ : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcφ' : HasCompactSupport (fun x => fderiv ℝ φ x e) :=
    hcφ.fderiv_apply ℝ e
  have hprod : Integrable (fun x => inner ℝ (q x) v * φ x) volume :=
    (cq.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hleft : Integrable
      (fun x => inner ℝ (q x) v * fderiv ℝ φ x e) volume :=
    (cq.mul cdφ).integrable_of_hasCompactSupport hcφ'.mul_left
  have hright : Integrable
      (fun x => inner ℝ (fderiv ℝ q x e) v * φ x) volume :=
    (cdq.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hglobal := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure R3)) (f := q) (g := φ) (v := e) (B := B)
    (by simpa only [hB] using hright)
    (by simpa only [hB] using hleft)
    (by simpa only [hB] using hprod)
    (fun x _ => hq.differentiable_one x)
    (fun x _ => hφ1.differentiable_one x)
  have hφzero (x : R3) (hx : x ∉ Metric.ball (0 : R3) r) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hsφ h))
  have hdφzero (x : R3) (hx : x ∉ Metric.ball (0 : R3) r) :
      fderiv ℝ φ x e = 0 := by
    have hxφ : x ∉ tsupport φ := fun h => hx (hsφ h)
    rw [fderiv_of_notMem_tsupport ℝ hxφ]
    rfl
  have hrestrictL := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := (volume : Measure R3)) (s := Metric.ball (0 : R3) r)
    (f := fun x => inner ℝ (q x) v * fderiv ℝ φ x e)
    (fun x hx => by rw [hdφzero x hx, mul_zero])
  have hrestrictR := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := (volume : Measure R3)) (s := Metric.ball (0 : R3) r)
    (f := fun x => inner ℝ (fderiv ℝ q x e) v * φ x)
    (fun x hx => by rw [hφzero x hx, mul_zero])
  rw [hrestrictL, hrestrictR]
  simpa only [hB] using hglobal

/-- One local weak primitive on each fixed smaller ball. The normalized sequence
and its Cauchy witness are constructed by WL1 inside this proof. -/
theorem local_weak_primitive :
∀ (R r : ℝ) (a : Fin 3 → R3 → HSU2),
  0 < r → r < R →
  let μR : Measure R3 := volume.restrict (Metric.ball (0 : R3) R)
  let μr : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
  let e : Fin 3 → R3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  (∀ i : Fin 3,
    AEStronglyMeasurable (a i) μR ∧
      Integrable (fun x => ‖a i x‖ ^ 2) μR) →
  (∀ (i j : Fin 3) (φ : R3 → ℝ) (v : HSU2),
    ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball (0 : R3) R →
    (∫ x, inner ℝ (a j x) v * (fderiv ℝ φ x (e i)) ∂μR) =
      (∫ x, inner ℝ (a i x) v * (fderiv ℝ φ x (e j)) ∂μR)) →
  ∃ u : R3 → HSU2,
    AEStronglyMeasurable u μr ∧
    Integrable (fun x => ‖u x‖ ^ 2) μr ∧
    ballMean r u = 0 ∧
    ∀ (i : Fin 3) (φ : R3 → ℝ) (v : HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) r →
      (∫ x, inner ℝ (u x) v * (fderiv ℝ φ x (e i)) ∂μr) =
        -(∫ x, inner ℝ (a i x) v * φ x ∂μr) := by
  intro R r a hr hrR
  dsimp only
  intro ha hcurl
  let μR : Measure R3 := volume.restrict (Metric.ball (0 : R3) R)
  let μ : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
  let e : Fin 3 → R3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  letI : IsFiniteMeasure μ :=
    (isFiniteMeasure_restrict (μ := (volume : Measure R3))
      (s := Metric.ball (0 : R3) r)).2 measure_ball_ne_top
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rcases local_normalized_approximants R r a hr hrR ha hcurl with
    ⟨q, hq, hqC1, hqmean, hdq, hgrad, hC⟩
  have hmemA (i : Fin 3) : MemLp (a i) 2 μ := by
    have hA : MemLp (a i) 2 μR :=
      (memLp_two_iff_integrable_sq_norm (ha i).1).2 (ha i).2
    exact MemLp.mono_measure
      (Measure.restrict_mono_set volume (Metric.ball_subset_ball hrR.le)) hA
  rcases kphi_L2_limit_with_tests (F := ℝ) μ
      (fun n => (hq n).toLp (q n)) hC with ⟨U, hU, htest⟩
  -- Select this one usual Lp representative before introducing arbitrary tests.
  let u : R3 → HSU2 := fun x => U x
  have hu : MemLp u 2 μ := MeasureTheory.Lp.memLp U
  have huL1 : Integrable u μ := MemLp.integrable (by norm_num) hu
  have hpair (k : R3 → ℝ) (v : HSU2)
      (hk : MemLp (fun x => k x • v) 2 μ) :
      Tendsto (fun n => ∫ x, inner ℝ (q n x) v * k x ∂μ)
        atTop (𝓝 (∫ x, inner ℝ (u x) v * k x ∂μ)) := by
    have ht := htest (innerSL ℝ (hk.toLp (fun x => k x • v)))
    change Tendsto
      (fun n => inner ℝ (hk.toLp (fun x => k x • v)) ((hq n).toLp (q n)))
      atTop (𝓝 (inner ℝ (hk.toLp (fun x => k x • v)) U)) at ht
    have hleft_test (n : ℕ) :
        inner ℝ (hk.toLp (fun x => k x • v)) ((hq n).toLp (q n)) =
          ∫ x, inner ℝ (q n x) v * k x ∂μ :=
      wl2_inner_test_toLp μ (q n) (hq n) k v hk
    have hright_test :
        inner ℝ (hk.toLp (fun x => k x • v)) U =
          ∫ x, inner ℝ (u x) v * k x ∂μ :=
      wl2_inner_test_rep μ U k v hk
    simpa only [hleft_test, hright_test] using ht
  have hvol : (volume (Metric.ball (0 : R3) r)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume (0 : R3) hr).ne'
      measure_ball_ne_top).ne'
  have hqIntZero (n : ℕ) : (∫ x, q n x ∂μ) = 0 := by
    have hz := hqmean n
    change ((volume (Metric.ball (0 : R3) r)).toReal)⁻¹ •
      (∫ x, q n x ∂μ) = 0 at hz
    exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero hvol)
  have huIntZero : (∫ x, u x ∂μ) = 0 := by
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ u huL1
    intro v
    have hk : MemLp (fun _ : R3 => (1 : ℝ) • v) 2 μ := by
      simpa only [one_smul] using (memLp_const v : MemLp (fun _ : R3 => v) 2 μ)
    have hzero (n : ℕ) : (∫ x, inner ℝ (q n x) v * (1 : ℝ) ∂μ) = 0 := by
      calc
        (∫ x, inner ℝ (q n x) v * (1 : ℝ) ∂μ) =
            ∫ x, inner ℝ v (q n x) ∂μ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun x => by
            change inner ℝ (q n x) v * (1 : ℝ) = inner ℝ v (q n x)
            rw [mul_one, real_inner_comm])
        _ = inner ℝ v (∫ x, q n x ∂μ) :=
          integral_inner (MemLp.integrable (by norm_num) (hq n)) v
        _ = 0 := by rw [hqIntZero n, inner_zero_right]
    have hscalar : (∫ x, inner ℝ (u x) v * (1 : ℝ) ∂μ) = 0 :=
      tendsto_nhds_unique (hpair (fun _ => (1 : ℝ)) v hk)
        (by simpa only [hzero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    calc
      (∫ x, inner ℝ v (u x) ∂μ) =
          ∫ x, inner ℝ (u x) v * (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by
          change inner ℝ v (u x) = inner ℝ (u x) v * (1 : ℝ)
          rw [mul_one, real_inner_comm])
      _ = 0 := hscalar
  have hmean : ballMean r u = 0 := by
    change ((volume (Metric.ball (0 : R3) r)).toReal)⁻¹ •
      (∫ x, u x ∂μ) = 0
    rw [huIntZero, smul_zero]
  refine ⟨u, hu.aestronglyMeasurable,
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu, hmean, ?_⟩
  intro i φ v hφ hcφ hsφ
  let k : R3 → ℝ := fun x => fderiv ℝ φ x (e i)
  have ck : Continuous k :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hck : HasCompactSupport k := hcφ.fderiv_apply ℝ (e i)
  have hki : MemLp (fun x => k x • v) 2 μ :=
    wl2_scalar_smul_memLp μ k ck hck v
  have hk0 : MemLp (fun x => φ x • v) 2 μ :=
    wl2_scalar_smul_memLp μ φ hφ.continuous hcφ v
  have hleft := hpair k v hki
  have hAconv : Tendsto
      (fun n => (hdq n i).toLp (fun x => fderiv ℝ (q n) x (e i)))
      atTop (𝓝 ((hmemA i).toLp (a i))) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n x => fderiv ℝ (q n) x (e i)) (fun n => hdq n i)
      (a i) (hmemA i)).2 (hgrad i)
  have hright : Tendsto
      (fun n => ∫ x, inner ℝ (fderiv ℝ (q n) x (e i)) v * φ x ∂μ)
      atTop (𝓝 (∫ x, inner ℝ (a i x) v * φ x ∂μ)) := by
    have ht := ((innerSL ℝ (hk0.toLp (fun x => φ x • v))).continuous.tendsto
      ((hmemA i).toLp (a i))).comp hAconv
    change Tendsto
      (fun n => inner ℝ (hk0.toLp (fun x => φ x • v))
        ((hdq n i).toLp (fun x => fderiv ℝ (q n) x (e i))))
      atTop (𝓝 (inner ℝ (hk0.toLp (fun x => φ x • v))
        ((hmemA i).toLp (a i)))) at ht
    simpa only [wl2_inner_test_toLp] using ht
  have hbyParts (n : ℕ) :
      (∫ x, inner ℝ (q n x) v * k x ∂μ) =
        -(∫ x, inner ℝ (fderiv ℝ (q n) x (e i)) v * φ x ∂μ) :=
    wl2_coordinate_ibp r (q n) φ (e i) v (hqC1 n) hφ hcφ hsφ
  have hleftNeg : Tendsto
      (fun n => ∫ x, inner ℝ (q n x) v * k x ∂μ)
      atTop (𝓝 (-(∫ x, inner ℝ (a i x) v * φ x ∂μ))) := by
    simpa only [hbyParts] using hright.neg
  exact tendsto_nhds_unique hleft hleftNeg

end KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive

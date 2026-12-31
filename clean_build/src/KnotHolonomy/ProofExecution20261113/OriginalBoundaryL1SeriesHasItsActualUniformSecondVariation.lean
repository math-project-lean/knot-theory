import KnotHolonomy.FullContracts20261013.FloerPerturbations
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff BigOperators ENNReal Manifold Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Unknotting.KnotType (Representative)
open KnotHolonomy.FullContracts20261013.FloerPerturbations
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryL1SeriesHasItsActualUniformSecondVariation

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

/-- The literal zero connection on the original open complement. -/
def originalZeroConnection (K : Representative) : SmoothConnection K := by
  refine ⟨fun _ => 0, ⟨?_, ?_⟩⟩
  · intro p u
    change (0 : Matrix2) ∈ su2
    exact zero_mem _
  · have hz : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun _ : TangentBundle (𝓡 3) (Complement K) => (0 : Matrix2)) := contMDiff_const
    exact hz

private def axialLine : ℝ →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)

@[simp] private theorem axialLine_apply (t : ℝ) (j : Fin 1) : axialLine t j = t := rfl

/-- Pointwise convergence of actual continuous linear maps, followed by
Banach–Steinhaus. No uniform convergence in the argument variable is assumed. -/
private theorem continuousLinear_of_pointwise_nat_limit
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : ℕ → X →L[ℝ] ℝ) (f : X → ℝ)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (f x))) :
    ∃ D : X →L[ℝ] ℝ, ∀ x, D x = f x := by
  obtain ⟨M, hM⟩ := banach_steinhaus (g := T) (by
    intro x
    obtain ⟨C,hC⟩ := ((h x).norm).bddAbove_range
    exact ⟨C,fun n => hC (mem_range_self n)⟩)
  have hB (x : X) : ‖f x‖ ≤ M * ‖x‖ := by
    apply le_of_tendsto (h x).norm
    exact Eventually.of_forall (fun n => ((T n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg x)))
  let L : X →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := fun x y => tendsto_nhds_unique (h (x+y))
        (by simpa only [map_add] using (h x).add (h y))
      map_smul' := fun c x => tendsto_nhds_unique (h (c • x))
        (by simpa only [map_smul, RingHom.id_apply] using
          (tendsto_const_nhds (x := c)).smul (h x)) }
  exact ⟨L.mkContinuous M hB,fun _ => rfl⟩

private def finiteActualValueCLM {K : Representative} (P : WeightedFamily K)
    (A : SmoothConnection K) (n : ℕ) : Perturbation →L[ℝ] ℝ :=
  ∑ i ∈ Finset.range n, (intrinsicValue (P.generator i) A / P.weight i) •
    lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i

private theorem finiteActualValueCLM_apply {K : Representative} (P : WeightedFamily K)
    (A : SmoothConnection K) (n : ℕ) (pi : Perturbation) :
    finiteActualValueCLM P A n pi = ∑ i ∈ Finset.range n, seriesTerm P pi A i := by
  unfold finiteActualValueCLM
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change (intrinsicValue (P.generator i) A / P.weight i) * pi i =
    (pi i / P.weight i) * intrinsicValue (P.generator i) A
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_comm (intrinsicValue (P.generator i) A) (pi i)]

private theorem at_each_actual_connection_series_is_a_CLM {K : Representative}
    (P : WeightedFamily K)
    (h : ∀ (pi : Perturbation) (A : SmoothConnection K), Summable (seriesTerm P pi A))
    (A : SmoothConnection K) :
    ∃ D : Perturbation →L[ℝ] ℝ, ∀ pi : Perturbation, D pi = seriesValue P pi A := by
  apply continuousLinear_of_pointwise_nat_limit (finiteActualValueCLM P A)
  intro pi
  simpa only [finiteActualValueCLM_apply, seriesValue] using (h pi A).hasSum.tendsto_sum_nat

private theorem actual_unit_coordinate_value {K : Representative} (P : WeightedFamily K)
    (A : SmoothConnection K) (i : ℕ) :
    seriesValue P (lp.single 1 i (1 : ℝ)) A = intrinsicValue (P.generator i) A / P.weight i := by
  unfold seriesValue
  rw [tsum_eq_single i]
  · simp only [seriesTerm, coefficient, lp.single_apply_self, div_mul_eq_mul_div, one_mul]
  · intro j hj
    have hj0 : (lp.single 1 i (1 : ℝ) : Perturbation) j = 0 :=
      lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 i (1 : ℝ) hj
    simp only [seriesTerm, coefficient, hj0, zero_div, zero_mul]

private def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem step_ne_zero (n : ℕ) : step n ≠ 0 := by
  unfold step
  positivity

private theorem step_tendsto_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def centralSecond (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (f (step n) + f (- step n) - 2 * f 0) / (step n)^2

private def centralAtCLM (F : ℝ → Perturbation →L[ℝ] ℝ) (s : ℝ) : Perturbation →L[ℝ] ℝ :=
  (s^2)⁻¹ • (F s + F (-s) - (2 : ℝ) • F 0)

private theorem taylor_poly_two_at_origin (f : ℝ → ℝ) (x : ℝ) :
    taylorWithinEval f 2 univ 0 x =
      f 0 + x * iteratedDeriv 1 f 0 + (x^2 / 2) * iteratedDeriv 2 f 0 := by
  rw [taylor_within_apply]
  norm_num [Finset.sum_range_succ, iteratedDerivWithin_univ, Nat.factorial, smul_eq_mul] <;> ring_nf <;> simp

private theorem centralSecond_tendsto_actual_derivative (f : ℝ → ℝ) (h : ContDiff ℝ 2 f) :
    Tendsto (centralSecond f) atTop (𝓝 (iteratedDeriv 2 f 0)) := by
  let e := fun x : ℝ => (f x - taylorWithinEval f 2 univ 0 x) / x^2
  have hE : Tendsto e (𝓝 0) (𝓝 0) := by
    simpa only [e, nhdsWithin_univ, sub_zero] using
      Real.taylor_tendsto (f := f) (x₀ := (0 : ℝ)) (n := 2) (s := univ)
        convex_univ (mem_univ _) h.contDiffOn
  have hNeg : Tendsto (fun n => - step n) atTop (𝓝 0) := by
    simpa only [neg_zero] using step_tendsto_zero.neg
  have hh := ((hE.comp step_tendsto_zero).add (hE.comp hNeg)).add
    (tendsto_const_nhds (x := iteratedDeriv 2 f 0))
  have hm (n : ℕ) :
      e (step n) + e (-step n) + iteratedDeriv 2 f 0 = centralSecond f n := by
    unfold e centralSecond
    rw [taylor_poly_two_at_origin, taylor_poly_two_at_origin]
    have hs := step_ne_zero n
    field_simp [hs] <;> ring
  simpa only [Function.comp_def, hm, add_zero, zero_add] using hh

private theorem actual_series_on_fixed_axial_line_is_smooth {K : Representative}
    (P : WeightedFamily K) (h : SeriesAnalyticGoal P)
    (pi : Perturbation) (A V : SmoothConnection K) :
    ContDiff ℝ ∞ (fun t : ℝ => seriesValue P pi
      (affineConnection A (fun _ : Fin 1 => V) (fun _ : Fin 1 => t))) := by
  have hh := (h.2.2.2.2 pi 1 A (fun _ : Fin 1 => V)).comp axialLine.contDiff
  simpa only [Function.comp_def, show ∀ t : ℝ, axialLine t = (fun _ : Fin 1 => t) from fun _ => rfl]
    using hh

/-- Exact op norm on the genuine real lp 1 unit atom, with the dependent scalar fiber fixed before norm inference. -/
private theorem actual_weighted_lp_unit_norm_bound (D : Perturbation →L[ℝ] ℝ) (i : ℕ) :
    |D (lp.single 1 i (1 : ℝ))| ≤ ‖D‖ := by
  let ei : Perturbation := lp.single 1 i (1 : ℝ)
  have hE : ‖ei‖ = 1 :=
    (lp.norm_single (E := fun _ : ℕ => ℝ) (p := (1 : ℝ≥0∞)) (by simp) i (1 : ℝ)).trans norm_one
  change |D ei| ≤ ‖D‖
  rw [← Real.norm_eq_abs]
  exact (D.le_opNorm ei).trans_eq (by rw [hE,mul_one])

/-- Exact ℓ¹ dense-span zero conclusion via Mathlib's original lp.single extensionality. -/
private theorem actual_weighted_lp_dense_unit_span_is_determining
    (D : Perturbation →L[ℝ] ℝ)
    (h : ∀ i : ℕ, D (lp.single 1 i (1 : ℝ)) = 0) : D = 0 := by
  apply lp.ext_continuousLinearMap (show (1 : ℝ≥0∞) ≠ ⊤ from by simp)
  intro i
  apply DFunLike.ext
  intro a
  change D (lp.single 1 i a) = (0 : ℝ)
  have hScale : (lp.single 1 i a : Perturbation) = a • lp.single 1 i (1 : ℝ) :=
    by simpa only [smul_eq_mul,mul_one] using
      (lp.single_smul (E := fun _ : ℕ => ℝ) (1 : ℝ≥0∞) i a (1 : ℝ))
  rw [hScale,map_smul,h i,smul_zero]

def ExpectedOriginalZeroLineSeriesSecondVariation : Prop :=
  ∀ (K : Representative) (P : WeightedFamily K) (V : SmoothConnection K),
    SeriesAnalyticGoal P →
    let A := fun t : ℝ => affineConnection (originalZeroConnection K)
      (fun _ : Fin 1 => V) (fun _ : Fin 1 => t)
    let f := fun pi : Perturbation => fun t : ℝ => seriesValue P pi (A t)
    let q := fun i : ℕ => iteratedDeriv 2
      (fun t : ℝ => intrinsicValue (P.generator i) (A t) / P.weight i) 0
    ∃ D : Perturbation →L[ℝ] ℝ,
      (∀ pi : Perturbation, D pi = iteratedDeriv 2 (f pi) 0) ∧
      (∀ i : ℕ, D (lp.single 1 i (1 : ℝ)) = q i ∧ |q i| ≤ ‖D‖) ∧
      ((∀ i : ℕ, q i = 0) → ∀ pi : Perturbation, iteratedDeriv 2 (f pi) 0 = 0)

theorem the_same_original_zero_line_series_has_its_actual_uniform_second_variation :
    ExpectedOriginalZeroLineSeriesSecondVariation := by
  intro K P V ha A f q
  classical
  choose F hF using fun t : ℝ => at_each_actual_connection_series_is_a_CLM P ha.2.2.1 (A t)
  let T : ℕ → Perturbation →L[ℝ] ℝ := fun n => centralAtCLM F (step n)
  have hC (pi : Perturbation) : ContDiff ℝ 2 (f pi) :=
    (actual_series_on_fixed_axial_line_is_smooth P ha pi (originalZeroConnection K) V).of_le (by simp)
  have hAp (n : ℕ) (pi : Perturbation) : T n pi = centralSecond (f pi) n := by
    simp only [T, centralAtCLM, centralSecond, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, hF, f, smul_eq_mul, div_eq_inv_mul]
  obtain ⟨D,hD⟩ := continuousLinear_of_pointwise_nat_limit T
    (fun pi => iteratedDeriv 2 (f pi) 0) (by
      intro pi
      simpa only [hAp] using centralSecond_tendsto_actual_derivative (f pi) (hC pi))
  have hi (i : ℕ) : D (lp.single 1 i (1 : ℝ)) = q i := by
    have hv : f (lp.single 1 i (1 : ℝ)) =
        (fun t : ℝ => intrinsicValue (P.generator i) (A t) / P.weight i) :=
      funext (fun t => actual_unit_coordinate_value P (A t) i)
    exact (hD _).trans (congrArg (fun g : ℝ → ℝ => iteratedDeriv 2 g 0) hv)
  refine ⟨D,hD,fun i => ⟨hi i,?_⟩,?_⟩
  · rw [← hi i]
    exact actual_weighted_lp_unit_norm_bound D i
  · intro hq
    have hZero := actual_weighted_lp_dense_unit_span_is_determining D
      (fun i => (hi i).trans (hq i))
    intro pi
    exact (hD pi).symm.trans (show D pi = (0 : ℝ) from by simp [hZero])

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryL1SeriesHasItsActualUniformSecondVariation

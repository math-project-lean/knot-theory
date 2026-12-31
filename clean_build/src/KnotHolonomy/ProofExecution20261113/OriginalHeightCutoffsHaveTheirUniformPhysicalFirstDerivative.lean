import KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDRealBodyCutoffsPreserveTheSameRankOneJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRealBodyCutoffsPreserveTheSameRankOneJets
open private actualEndUnitTime from KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalHeightCutoffsHaveTheirUniformPhysicalFirstDerivative

universe u

open private actualAmbientRamp actualRealDerivative from KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation
open private scalar_germ_mvfderiv from KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian

private theorem profileDerivative (a x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - Real.smoothTransition (t - a))
      (-deriv Real.smoothTransition (x - a)) x := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd := (hs.differentiable (by simp) (x - a)).hasDerivAt
  have hc := HasDerivAt.comp (h := fun t : ℝ => t - a) x hd ((hasDerivAt_id' x).sub_const a)
  simpa only [Function.comp_def, mul_one] using hc.const_sub (1 : ℝ)

private theorem transitionBound :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc (0 : ℝ) 1, |deriv Real.smoothTransition t| ≤ M := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (fun t => |deriv Real.smoothTransition t|) :=
    (hs.continuous_deriv (by simp)).abs
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) hc.continuousOn
  refine ⟨|deriv Real.smoothTransition x| + 1, by positivity, ?_⟩
  intro t ht
  exact (show |deriv Real.smoothTransition t| ≤ |deriv Real.smoothTransition x| from
    hx ht).trans (le_add_of_nonneg_right zero_le_one)

theorem the_actual_height_cutoffs_have_their_uniform_physical_first_derivative :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    let φ := fun (n : ℕ) (p : P) =>
      1 - Real.smoothTransition (actualCompletedHeight d p.val - ((n : ℝ) + 2))
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      IsCompact {x : Completion.Ambient d | actualCompletedHeight d x ≤ (n : ℝ) + 3} ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (φ n) ∧
      (∀ p, 0 ≤ φ n p ∧ φ n p ≤ 1) ∧
      (∀ p : P, (n : ℝ) + 3 < actualCompletedHeight d p.val → φ n p = 0) ∧
      (∀ p : P, ∀ i : Fin 4,
        |mvfderiv (𝓡 4) (φ n) p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) := by
  classical
  intro K d ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hS φ
  let time := fun p : P => actualCompletedHeight d p.val
  have hcont : Continuous time := (actualCompletedHeight_continuous d).comp continuous_subtype_val
  obtain ⟨M, hM, hb⟩ := transitionBound
  refine ⟨M, hM, ?_⟩
  intro n
  have hbody :=
    (the_same_original_real_body_cutoffs_preserve_the_same_rank_one_jets S hS).1 n
  have hfar (p : P) (hp : (n : ℝ) + 3 < time p) : φ n p = 0 := by
    change 1 - Real.smoothTransition (time p - ((n : ℝ) + 2)) = 0
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  refine ⟨hbody.1, hbody.2.1.comp (contMDiff_subtype_val (I := 𝓡 4)
    (U := G.complementOpen)), ?_, hfar, ?_⟩
  · intro p
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  intro p i
  have hflat (c : ℝ) (he : φ n =ᶠ[𝓝 p] fun _ => c) :
      |mvfderiv (𝓡 4) (φ n) p (metricFrame S.metricData.metric p i)| ≤ M := by
    rw [scalar_germ_mvfderiv p he, mvfderiv_const]
    simpa using hM.le
  by_cases hlo : time p < (n : ℝ) + 2
  · apply hflat 1
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlo)] with q hq
    change 1 - Real.smoothTransition (time q - ((n : ℝ) + 2)) = 1
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hq)), sub_zero]
  by_cases hhi : (n : ℝ) + 3 < time p
  · apply hflat 0
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hhi)] with q hq
    exact hfar q hq
  have hhigh : 1 < time p := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨e, z, _, hz⟩ :=
    actual_completed_height_above_core_is_on_an_original_end d 1 (by norm_num) p.val hhigh
  change ASDGeometry.openEndMap (d := d) e z = p.val at hz
  have hoff : ASDGeometry.openEndMap (d := d) e z ∉ range (Completion.surfaceMap d) := by
    rw [hz]
    exact p.property
  have ht : 1 < z.2.val := by
    change 1 < actualCompletedHeight d p.val at hhigh
    rwa [← hz, actualCompletedHeight_openEnd] at hhigh
  obtain ⟨_, _, _, _, hsmooth⟩ := actualAmbientRamp G e (fun _ => 0)
    contDiff_const (fun _ _ => rfl)
  have htmd : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) time p :=
    ((hsmooth p.val ⟨z, ht, hz⟩).comp p (contMDiff_subtype_val (I := 𝓡 4)
      (U := G.complementOpen)).contMDiffAt).mdifferentiableAt (by simp)
  have hunit : |mvfderiv (𝓡 4) time p (metricFrame S.metricData.metric p i)| ≤ 1 := by
    have heq : ASDGeometry.endPoint G e z hoff = p := Subtype.ext hz
    rw [← heq] at htmd ⊢
    exact actualEndUnitTime G ν S.metricData hS.metric e z ht hoff htmd i
  have harg : time p - ((n : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith
  have hder := actualRealDerivative time (φ n) p
    (fun t => 1 - Real.smoothTransition (t - ((n : ℝ) + 2))) _
    htmd (profileDerivative _ _) (EventuallyEq.refl _ _) (metricFrame S.metricData.metric p i)
  rw [hder, abs_mul, abs_neg]
  exact (mul_le_of_le_one_right (abs_nonneg _) hunit).trans (hb _ harg)

end KnotHolonomy.ProofExecution20261113.OriginalHeightCutoffsHaveTheirUniformPhysicalFirstDerivative

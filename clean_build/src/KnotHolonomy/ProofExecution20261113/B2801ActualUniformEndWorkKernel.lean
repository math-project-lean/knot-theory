import KnotHolonomy.ProofExecution20261113.OriginalChosenEndSeriesSuppliesItsActualFullAxisJets
import KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators ENNReal
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalChosenBoundarySeriesIsItsActualNativeGradient
open KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.B2801ActualUniformEndWorkKernel
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative

private def signedDisk : Set ℂ := Metric.closedBall 0 1

private theorem mem_signedDisk (z : ℂ) : z ∈ signedDisk ↔ ‖z‖ ≤ 1 := by
  simp only [signedDisk,Metric.mem_closedBall,dist_zero_right]

private theorem abs_density_integrable (d : IntrinsicDiskForm) :
    Integrable (signedDisk.indicator (fun z => |d.density z|)) volume := by
  have hCompact : IsCompact signedDisk := isCompact_closedBall _ _
  have hDens : ContinuousOn d.density signedDisk := fun z hz =>
    (d.smooth_at z ((mem_signedDisk z).1 hz)).continuousAt.continuousWithinAt
  exact (hDens.abs.integrableOn_compact hCompact).integrable_indicator hCompact.measurableSet

def ExpectedOriginalUniformGeneratorValue : Prop :=
  ∀ {K : Representative} (g : IntrinsicGenerator K),
    IntrinsicGeneratorBasicGoal g →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : SmoothConnection K, |intrinsicValue g A| ≤ C

/-- The constant uses the total variation of the same signed disk density, never its signed normalization. -/
theorem the_actual_signed_disk_generator_has_one_value_bound_for_all_connections :
    ExpectedOriginalUniformGeneratorValue := by
  intro K g hBasic
  obtain ⟨F,hReal,_⟩ :=
    (the_same_original_intrinsic_class_functions_have_their_actual_ambient_realization
      g.arity g.class_function.scalar).mp ⟨g.class_function.smooth,g.class_function.invariant⟩
  let B := Metric.closedBall (0 : Fin g.arity → Matrix2) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hB₀ : B.Nonempty := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨M,_,hMax⟩ := hB.exists_isMaxOn hB₀ F.smooth.continuous.norm.continuousOn
  let L : ℝ := ‖F.scalar M‖ + 1
  have hL : 0 ≤ L := add_nonneg (norm_nonneg _) zero_le_one
  have hClass (U : Fin g.arity → SU2) : |g.class_function.scalar U| ≤ L := by
    have hMem : (fun i => (U i : Matrix2)) ∈ B := by
      change dist (fun i => (U i : Matrix2)) 0 ≤ 1
      rw [dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => actual_su2_norm_le_one (U i)
    rw [← hReal U,← Real.norm_eq_abs]
    exact (hMax hMem).trans (le_add_of_nonneg_right zero_le_one)
  let a : ℂ → ℝ := signedDisk.indicator (fun z => |g.disk_density.density z|)
  have hA : Integrable a volume := abs_density_integrable g.disk_density
  have hA₀ (z : ℂ) : 0 ≤ a z := by
    by_cases hz : z ∈ signedDisk
    · simp only [a,Set.indicator_of_mem hz,abs_nonneg]
    · simp only [a,Set.indicator_of_notMem hz,le_refl]
  refine ⟨L * ∫ z, a z,mul_nonneg hL (integral_nonneg hA₀),?_⟩
  intro A
  have hf (z : ℂ) : ‖intrinsicIntegrand g A z‖ ≤ L * a z := by
    by_cases hz : ‖z‖ ≤ 1
    · have hm := (mem_signedDisk z).2 hz
      rw [intrinsicIntegrand,dite_eq_left hz,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
        show a z = |g.disk_density.density z| from Set.indicator_of_mem hm _]
      exact (mul_le_mul_of_nonneg_left (hClass (intrinsicHolonomyTuple g A z hz))
        (abs_nonneg _)).trans_eq (mul_comm _ _)
    · rw [intrinsicIntegrand,dite_eq_right hz,norm_zero]
      exact mul_nonneg hL (hA₀ z)
  rw [← Real.norm_eq_abs,intrinsicValue]
  calc
    _ ≤ ∫ z, ‖intrinsicIntegrand g A z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, L * a z := integral_mono (hBasic.1 A).norm (hA.const_mul L) hf
    _ = L * ∫ z, a z := integral_const_mul _ _

private theorem parameter_hasSum_norm (p : Perturbation) : HasSum (fun i : ℕ => ‖p i‖) ‖p‖ := by
  simpa only [ENNReal.toReal_one,Real.rpow_one] using lp.hasSum_norm (p := (1 : ENNReal)) (by simp) p

def ExpectedUniformSeriesLipschitz : Prop :=
  ∀ {K : Representative} (P : WeightedFamily K), SeriesAnalyticGoal P →
    (∀ i (A : SmoothConnection K), |intrinsicValue (P.generator i) A| ≤ P.weight i) →
    (∀ p (A : SmoothConnection K), |seriesValue P p A| ≤ ‖p‖) ∧
    ∀ p q (A : SmoothConnection K), |seriesValue P p A - seriesValue P q A| ≤ ‖p-q‖

theorem the_actual_weighted_series_has_its_uniform_l1_value_and_tail :
    ExpectedUniformSeriesLipschitz := by
  intro K P hP hValue
  have hb (p : Perturbation) (A : SmoothConnection K) : |seriesValue P p A| ≤ ‖p‖ := by
    rw [← Real.norm_eq_abs]
    exact (hP.2.2.1 p A).hasSum.norm_le_of_bounded (parameter_hasSum_norm p) fun i => by
      rw [seriesTerm,coefficient,norm_mul,Real.norm_eq_abs,abs_div,abs_of_pos (P.weight_pos i),
        Real.norm_eq_abs (intrinsicValue (P.generator i) A),Real.norm_eq_abs (p i)]
      calc
        |p i| / P.weight i * |intrinsicValue (P.generator i) A| ≤ |p i| / P.weight i * P.weight i :=
          mul_le_mul_of_nonneg_left (hValue i A) (div_nonneg (abs_nonneg _) (P.weight_pos i).le)
        _ = |p i| := div_mul_cancel₀ _ (P.weight_pos i).ne'
  refine ⟨hb,?_⟩
  intro p q A
  have hDiff : seriesValue P p A - seriesValue P q A = seriesValue P (p-q) A := by
    rw [seriesValue,seriesValue,seriesValue,← Summable.tsum_sub (hP.2.2.1 p A) (hP.2.2.1 q A)]
    apply tsum_congr
    intro i
    change (p i / P.weight i * _) - (q i / P.weight i * _) =
      ((p i-q i) / P.weight i * _)
    rw [sub_div,sub_mul]
  rw [hDiff]
  exact hb (p-q) A

theorem the_original_l1_prefixes_converge_in_their_exact_parameter_norm (p : Perturbation) :
    Tendsto (originalCoefficientPrefix p) atTop (𝓝 p) := by
  unfold originalCoefficientPrefix
  exact (lp.hasSum_single (p := (1 : ENNReal)) ENNReal.one_ne_top p).tendsto_sum_nat

/-- Only the slice functional's explicit radius dependence, holding the connection fixed. -/
def explicitCutoffWork {K : Representative} (D : Data K) (e : Bool) (r : ℝ)
    (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)) : ℝ :=
  deriv (D.cutoff e) r * seriesValue (D.family e) (D.fixed e) A +
    deriv (D.bump e) r * seriesValue (D.family e) (D.transition e) A

theorem the_literal_sliceFunctional_has_its_actual_explicit_radius_derivative
    {K : Representative} (D : Data K) (h : D.CutoffConditions) (e : Bool) (r : ℝ)
    (A : SmoothConnection (ASDGeometry.endKnot (K := K) e)) :
    HasDerivAt (fun t : ℝ => D.sliceFunctional e t A) (explicitCutoffWork D e r A) r := by
  exact (((h.cutoff_smooth e).differentiable (by simp) r).hasDerivAt.mul_const _).add
    (((h.bump_smooth e).differentiable (by simp) r).hasDerivAt.mul_const _)

theorem the_actual_cutoff_derivatives_have_their_integrable_absolute_masses
    {K : Representative} (D : Data K) (h : D.CutoffConditions) (e : Bool) :
    Integrable (deriv (D.cutoff e)) volume ∧ Integrable (deriv (D.bump e)) volume := by
  have hcSub : tsupport (deriv (D.cutoff e)) ⊆ Icc (1 : ℝ) 3 := by
    refine closure_minimal ?_ isClosed_Icc
    intro r hr
    rw [Set.mem_Icc]
    constructor
    · by_contra! hn
      have hNear : ∀ᶠ s in 𝓝 r, s < (1 : ℝ) := Iio_mem_nhds hn
      have hlocal : D.cutoff e =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) :=
        hNear.mono fun s hs => h.cutoff_zero e s hs.le
      exact hr ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hlocal).deriv
    · by_contra! hn
      have hFar : ∀ᶠ s in 𝓝 r, (3 : ℝ) < s := Ioi_mem_nhds hn
      have hlocal : D.cutoff e =ᶠ[𝓝 r] (fun _ => (1 : ℝ)) :=
        hFar.mono fun s hs => h.cutoff_one e s hs.le
      exact hr ((hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hlocal).deriv
  have hcC : HasCompactSupport (deriv (D.cutoff e)) :=
    (isCompact_Icc : IsCompact (Icc (1 : ℝ) 3)).of_isClosed_subset (isClosed_tsupport _) hcSub
  have hbC : HasCompactSupport (D.bump e) :=
    (isCompact_Icc : IsCompact (Icc (1 : ℝ) 3)).of_isClosed_subset (isClosed_tsupport _)
      (fun r hr => ⟨(h.bump_support e hr).1.le,(h.bump_support e hr).2.le⟩)
  exact ⟨((h.cutoff_smooth e).continuous_deriv (by simp)).integrable_of_hasCompactSupport hcC,
    ((h.bump_smooth e).continuous_deriv (by simp)).integrable_of_hasCompactSupport hbC.deriv⟩

theorem two_actual_series_give_their_explicit_work_envelope {K : Representative} (P : WeightedFamily K)
    (hv : ∀ p (A : SmoothConnection K), |seriesValue P p A| ≤ ‖p‖)
    (p q : Perturbation) (A : SmoothConnection K) (c b : ℝ) :
    |c * seriesValue P p A + b * seriesValue P q A| ≤ |c| * ‖p‖ + |b| * ‖q‖ := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hv p A) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hv q A) (abs_nonneg _))

theorem two_actual_series_give_their_explicit_work_difference_envelope {K : Representative}
    (P : WeightedFamily K) (hv : ∀ p q (A : SmoothConnection K),
      |seriesValue P p A - seriesValue P q A| ≤ ‖p-q‖)
    (p q p₀ q₀ : Perturbation) (A : SmoothConnection K) (c b : ℝ) :
    |(c * seriesValue P p A + b * seriesValue P q A) -
      (c * seriesValue P p₀ A + b * seriesValue P q₀ A)| ≤ |c| * ‖p-p₀‖ + |b| * ‖q-q₀‖ := by
  have hd : (c * seriesValue P p A + b * seriesValue P q A) -
      (c * seriesValue P p₀ A + b * seriesValue P q₀ A) =
      c * (seriesValue P p A - seriesValue P p₀ A) +
        b * (seriesValue P q A - seriesValue P q₀ A) := by ring
  rw [hd]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hv p p₀ A) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hv q q₀ A) (abs_nonneg _))

theorem integrate_two_actual_explicit_cutoff_rows {d₁ d₂ : ℝ → ℝ}
    (h₁ : Integrable d₁ volume) (h₂ : Integrable d₂ volume)
    (p q N M : ℝ) (hb : ∀ r, |d₁ r * p + d₂ r * q| ≤ |d₁ r| * N + |d₂ r| * M) :
    Integrable (fun r => |d₁ r * p + d₂ r * q|) volume ∧
      (∫ r, |d₁ r * p + d₂ r * q|) ≤ (∫ r, |d₁ r|) * N + (∫ r, |d₂ r|) * M := by
  have hA := ((h₁.mul_const p).add (h₂.mul_const q)).abs
  have h₁a := h₁.abs
  have h₂a := h₂.abs
  refine ⟨hA,(integral_mono hA ((h₁a.mul_const N).add (h₂a.mul_const M)) hb).trans_eq ?_⟩
  change (∫ r, |d₁ r| * N + |d₂ r| * M) = _
  rw [integral_add (h₁a.mul_const N) (h₂a.mul_const M),integral_mul_const,integral_mul_const]

#print axioms the_actual_signed_disk_generator_has_one_value_bound_for_all_connections
#print axioms the_actual_weighted_series_has_its_uniform_l1_value_and_tail
#print axioms the_literal_sliceFunctional_has_its_actual_explicit_radius_derivative
#print axioms the_actual_cutoff_derivatives_have_their_integrable_absolute_masses
#print axioms integrate_two_actual_explicit_cutoff_rows
end KnotHolonomy.ProofExecution20261113.B2801ActualUniformEndWorkKernel

import KnotHolonomy.ProofExecution20261113.OriginalPhysicalLOneTestsBoundTheActualSmoothGradientPointwise
import KnotHolonomy.ProofExecution20261113.OriginalHolonomyValuesHaveUniformPhysicalLOneSecants
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators ENNReal NNReal _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open B2825ActualDiskDirectionMassPhysicalL2
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 6000000
open B2828NativeSU2SelfTraceControlsPhysicalEntryNorm
open OriginalFullPerturbedBodyHasItsActualEnergyControl (formRows)
open OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalLOneTestsBoundTheActualSmoothGradientPointwise
open KnotHolonomy.ProofExecution20261113.OriginalHolonomyValuesHaveUniformPhysicalLOneSecants
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualDominatingDivisors

namespace KnotHolonomy.ProofExecution20261113.OriginalDominatedBoundaryGradientsHaveAnActualPhysicalPointwiseBound

open private exact_param_hasSum_norm from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualStrongPhysicalSecants

private theorem series_secant {K : Representative} (P : WeightedFamily K)
    (p : Perturbation) (A H : SmoothConnection K) (u : ℝ)
    (hval : ∀ i X, |intrinsicValue (P.generator i) X| ≤ P.weight i)
    (hsec : ∀ i (s t : ℝ),
      |intrinsicValue (P.generator i) (affineLine A H t) -
       intrinsicValue (P.generator i) (affineLine A H s)| ≤ P.weight i * u * |t - s|)
    (s t : ℝ) :
    ‖seriesValue P p (affineLine A H t) - seriesValue P p (affineLine A H s)‖ ≤
      ‖p‖ * u * ‖t - s‖ := by
  have hc (i : ℕ) : |coefficient P p i| * P.weight i = ‖p i‖ := by
    rw [coefficient, abs_div, abs_of_pos (P.weight_pos i),
      div_mul_cancel₀ _ (P.weight_pos i).ne', Real.norm_eq_abs]
  have hs (X : SmoothConnection K) : HasSum (seriesTerm P p X) (seriesValue P p X) := by
    have hbound (i : ℕ) : ‖seriesTerm P p X i‖ ≤ ‖p i‖ := by
      rw [seriesTerm, Real.norm_eq_abs, abs_mul, ← hc i]
      exact mul_le_mul_of_nonneg_left (hval i X) (abs_nonneg _)
    exact (Summable.of_norm_bounded (exact_param_hasSum_norm p).summable hbound).hasSum
  have hsum := (hs (affineLine A H t)).sub (hs (affineLine A H s))
  have hbound (i : ℕ) :
      ‖seriesTerm P p (affineLine A H t) i - seriesTerm P p (affineLine A H s) i‖ ≤
        (u * |t - s|) * ‖p i‖ := by
    rw [seriesTerm, seriesTerm, ← mul_sub, Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hsec i s t) (abs_nonneg _)).trans_eq ?_
    rw [← hc i]
    ring
  have h := hsum.norm_le_of_bounded ((exact_param_hasSum_norm p).mul_left (u * |t - s|)) hbound
  rw [Real.norm_eq_abs (t - s)]
  exact h.trans_eq (by ring)

private theorem tested_and_pointwise {K : Representative} (ν : ℕ) (hν : 0 < (ν : ℝ))
    (C : IntrinsicGenerator K → ℝ)
    (hC : ∀ g, 0 ≤ C g ∧ (∀ A, |intrinsicValue g A| ≤ C g) ∧
      ∀ (A H : SmoothConnection K), HasCompactSupport (testNormSquare ν H) →
        let μ := patchedConeMeasure K (ν : ℝ)
        Integrable (physicalOriginalTestMagnitude ν H) μ ∧
        ∀ s t : ℝ,
          |intrinsicValue g (affineLine A H t) - intrinsicValue g (affineLine A H s)| ≤
            C g * (∫ y, physicalOriginalTestMagnitude ν H y ∂μ) * |t - s|)
    (P : WeightedFamily K) (hP : ∀ i, C (P.generator i) ≤ P.weight i)
    (V : SmoothGradientOutput ν P) (p : Perturbation) (A : SmoothConnection K) :
    let μ := patchedConeMeasure K (ν : ℝ)
    (∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
      |∫ y, tracePairingDensity ν (V.gradient p A) W y ∂μ| ≤
        ‖p‖ * (∫ y, physicalOriginalTestMagnitude ν W y ∂μ)) ∧
    (∀ᵐ y ∂μ, ‖formRows ν (V.gradient p A) y‖ ≤ 2 * ‖p‖) := by
  intro μ
  have htest (W : SmoothConnection K) (hW : HasCompactSupport (testNormSquare ν W)) :
      |∫ y, tracePairingDensity ν (V.gradient p A) W y ∂μ| ≤
        ‖p‖ * (∫ y, physicalOriginalTestMagnitude ν W y ∂μ) := by
    let u := ∫ y, physicalOriginalTestMagnitude ν W y ∂μ
    have hu : 0 ≤ u := integral_nonneg (fun _ => Real.sqrt_nonneg _)
    rw [← Real.norm_eq_abs]
    apply (V.derivative p A W hW).le_of_lip' (mul_nonneg (norm_nonneg _) hu)
    apply Eventually.of_forall
    intro t
    refine series_secant P p A W u (fun i X => ((hC _).2.1 X).trans (hP i)) ?_ 0 t
    intro i s r
    exact (((hC (P.generator i)).2.2 A W hW).2 s r).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hP i) hu) (abs_nonneg _))
  refine ⟨htest, ?_⟩
  exact (the_original_physical_lone_tests_bound_the_actual_smooth_gradient_pointwise
    K ν hν (V.gradient p A) ‖p‖ (norm_nonneg _)
    (fun W hW => ⟨V.integrable p A W hW, htest W hW⟩)).mono (fun _ h => h.2)

theorem the_same_weighted_boundary_family_has_its_actual_physical_pointwise_gradient_estimate :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∃ C : IntrinsicGenerator K → ℝ, (∀ g, 0 ≤ C g) ∧
      (∀ P : WeightedFamily K, (∀ i, C (P.generator i) ≤ P.weight i) →
        ∀ (V : SmoothGradientOutput ν P) (p : Perturbation) (A : SmoothConnection K),
          let μ := patchedConeMeasure K (ν : ℝ)
          (∀ W : SmoothConnection K, HasCompactSupport (testNormSquare ν W) →
            |∫ y, tracePairingDensity ν (V.gradient p A) W y ∂μ| ≤
              ‖p‖ * (∫ y, physicalOriginalTestMagnitude ν W y ∂μ)) ∧
          (∀ᵐ y ∂μ, ‖formRows ν (V.gradient p A) y‖ ≤ 2 * ‖p‖)) ∧
      ∀ (P : WeightedFamily K) (V : SmoothGradientOutput ν P),
        ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation) (VQ : SmoothGradientOutput ν Q),
          Q.generator = P.generator ∧
          (∀ i, Q.weight i = max (P.weight i) (C (P.generator i))) ∧
          (∀ i, P.weight i ≤ Q.weight i ∧ C (Q.generator i) ≤ Q.weight i) ∧
          ‖T‖ ≤ 1 ∧
          (∀ p i, coefficient P (T p) i = coefficient Q p i) ∧
          (∀ p A, seriesValue P (T p) A = seriesValue Q p A) ∧
          (∀ p A, VQ.gradient p A = V.gradient (T p) A) ∧
          (∀ (i : ℕ) (A : SmoothConnection K), VQ.gradient (lp.single 1 i (Q.weight i)) A =
            V.gradient (lp.single 1 i (P.weight i)) A) ∧
          (∀ (p : Perturbation) (A : SmoothConnection K),
            ∀ᵐ y ∂patchedConeMeasure K (ν : ℝ), ‖formRows ν (VQ.gradient p A) y‖ ≤ 2 * ‖p‖) := by
  intro K ν hν
  obtain ⟨C, hC⟩ :=
    the_same_boundary_generator_has_its_value_and_physical_lone_secants_before_all_backgrounds
      K ν hν
  refine ⟨C, fun g => (hC g).1, tested_and_pointwise ν hν C hC, ?_⟩
  intro P V
  let Q : WeightedFamily K :=
    { generator := P.generator
      weight := fun i => max (P.weight i) (C (P.generator i))
      weight_pos := fun i => (P.weight_pos i).trans_le (le_max_left _ _) }
  have hPQ (i : ℕ) : P.weight i ≤ Q.weight i := le_max_left _ _
  have hQ (i : ℕ) : C (Q.generator i) ≤ Q.weight i := le_max_right _ _
  obtain ⟨T, hT, _, hcoeff, _, hval, _, _, _, _, VQ, hgrad, _, hatom, _⟩ :=
    the_same_boundary_holonomy_gradient_keeps_its_actual_dominating_divisors K ν P Q rfl hPQ V
  exact ⟨Q, T, VQ, rfl, fun _ => rfl, fun i => ⟨hPQ i, hQ i⟩, hT, hcoeff, hval,
    hgrad, hatom, fun p A => (tested_and_pointwise ν hν C hC Q hQ VQ p A).2⟩

end KnotHolonomy.ProofExecution20261113.OriginalDominatedBoundaryGradientsHaveAnActualPhysicalPointwiseBound

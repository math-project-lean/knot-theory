import KnotHolonomy.ProofExecution20261113.OriginalRightPrimitivesOfCompactTestsHaveControlledHeightJets
import KnotHolonomy.ProofExecution20261113.OriginalHeightCutoffsHaveTheirUniformPhysicalFirstDerivative
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation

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

open KnotHolonomy.ProofExecution20261113.OriginalRightPrimitivesOfCompactTestsHaveControlledHeightJets
open KnotHolonomy.ProofExecution20261113.OriginalHeightCutoffsHaveTheirUniformPhysicalFirstDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedHeightTestsHaveTheirActualPhysicalFirstDerivative

universe u

open private actualAmbientRamp actualRealDerivative from KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation
open private scalar_germ_mvfderiv from KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian

theorem the_original_right_height_primitives_are_valid_ambient_tests_with_the_actual_signed_derivative :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    let h := fun p : P => actualCompletedHeight d p.val
    ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 2 →
      let φ := fun t : ℝ => ∫ s in Ioi t, g s
      let ψ := fun p : P => φ (h p)
      ∃ Q : Set (Completion.Ambient d), IsCompact Q ∧
        (∀ p : P, p.val ∉ Q → ψ p = 0) ∧
        (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
          ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |ψ p| ≤ M) ∧
          ∀ p, ∀ i : Fin 4, |mvfderiv (𝓡 4) ψ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) ∧
        ∀ p : P, ∀ i : Fin 4,
          mvfderiv (𝓡 4) ψ p (CovariantSobolev.metricFrame S.metricData.metric p i) =
          -g (h p) * mvfderiv (𝓡 4) h p (CovariantSobolev.metricFrame S.metricData.metric p i) := by
  classical
  intro K d ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hS h g hg hc hs φ ψ
  obtain ⟨hφ, hd, hcore, R, M, _, hM, hfar, hval, hgBound⟩ :=
    the_right_primitive_of_every_smooth_end_test_has_its_constant_core_and_bounded_first_jet
      g hg hc hs
  obtain ⟨n, hn⟩ := exists_nat_gt R
  obtain ⟨_, _, hcut⟩ :=
    the_actual_height_cutoffs_have_their_uniform_physical_first_derivative S hS
  have hcont : Continuous h := (actualCompletedHeight_continuous d).comp continuous_subtype_val
  have hlocal (p : P) : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ p ∧
      ∀ i : Fin 4,
        |mvfderiv (𝓡 4) ψ p (metricFrame S.metricData.metric p i)| ≤ M ∧
        mvfderiv (𝓡 4) ψ p (metricFrame S.metricData.metric p i) =
          -g (h p) * mvfderiv (𝓡 4) h p (metricFrame S.metricData.metric p i) := by
    by_cases hlo : h p < 2
    · have he : ψ =ᶠ[𝓝 p] fun _ => ∫ s, g s := by
        filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlo)] with q hq
        exact hcore (h q) (le_of_lt hq)
      have hz : g (h p) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        (not_lt_of_ge hlo.le) (hs hm)
      refine ⟨ContMDiffAt.congr_of_eventuallyEq contMDiffAt_const he, ?_⟩
      intro i
      rw [scalar_germ_mvfderiv p he, mvfderiv_const, hz]
      simp [hM]
    have hhigh : 1 < h p := by linarith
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
    have hh : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ h p :=
      (hsmooth p.val ⟨z, ht, hz⟩).comp p (contMDiff_subtype_val (I := 𝓡 4)
        (U := G.complementOpen)).contMDiffAt
    refine ⟨hφ.contMDiff.contMDiffAt.comp p hh, ?_⟩
    intro i
    have htmd := hh.mdifferentiableAt (by simp)
    have hunit : |mvfderiv (𝓡 4) h p (metricFrame S.metricData.metric p i)| ≤ 1 := by
      have heq : ASDGeometry.endPoint G e z hoff = p := Subtype.ext hz
      rw [← heq] at htmd ⊢
      exact actualEndUnitTime G ν S.metricData hS.metric e z ht hoff htmd i
    have hder := actualRealDerivative h ψ p φ (-g (h p))
      htmd (hd (h p)) (EventuallyEq.refl _ _) (metricFrame S.metricData.metric p i)
    refine ⟨?_, hder⟩
    rw [hder, abs_mul, abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) hunit).trans (hgBound _)
  refine ⟨{x : Completion.Ambient d | actualCompletedHeight d x ≤ (n : ℝ) + 3},
    (hcut n).1, ?_, ⟨fun p => (hlocal p).1, M, hM, fun p => hval (h p),
      fun p i => ((hlocal p).2 i).1⟩, fun p i => ((hlocal p).2 i).2⟩
  intro p hp
  change ¬ h p ≤ (n : ℝ) + 3 at hp
  exact hfar (h p) (by linarith)

end KnotHolonomy.ProofExecution20261113.OriginalSignedHeightTestsHaveTheirActualPhysicalFirstDerivative

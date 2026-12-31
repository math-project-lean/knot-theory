import KnotHolonomy.ProofExecution20261113.OriginalHolonomyTubesControlTheirActualDiskTimeMassInLOne
import KnotHolonomy.ProofExecution20261113.OriginalRetainedAnchorsHaveTheirUniformPhysicalGradient
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation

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
open OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open B2825NativeVolterraTimeMassBounds
open OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation
open KnotHolonomy.ProofExecution20261113.OriginalHolonomyTubesControlTheirActualDiskTimeMassInLOne

namespace KnotHolonomy.ProofExecution20261113.OriginalHolonomyValuesHaveUniformPhysicalLOneSecants

open KnotHolonomy.Dots.Development.FlatCorrespondence
open private actual_disk_density_abs_bound original_intrinsic_direction_time_secant from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open private actual_original_scalar_class_has_global_unitary_tuple_secants from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
open private totalDirectionalMass totalDirectionalMass_nonneg one_mass_le_total from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

private theorem one_generator (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ))
    (g : IntrinsicGenerator K) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ A : SmoothConnection K, |intrinsicValue g A| ≤ C) ∧
      ∀ (A H : SmoothConnection K), HasCompactSupport (testNormSquare ν H) →
        let μ := patchedConeMeasure K (ν : ℝ)
        Integrable (physicalOriginalTestMagnitude ν H) μ ∧
        ∀ s t : ℝ,
          |intrinsicValue g (affineLine A H t) - intrinsicValue g (affineLine A H s)| ≤
            C * (∫ y, physicalOriginalTestMagnitude ν H y ∂μ) * |t - s| := by
  obtain ⟨v, hv⟩ := atomCost K ν hν g
  obtain ⟨d, hd, hD⟩ := actual_disk_density_abs_bound K g
  obtain ⟨q, hq, hQ⟩ := actual_original_scalar_class_has_global_unitary_tuple_secants K g
  obtain ⟨b, hb, hB⟩ :=
    the_original_disk_time_masses_are_controlled_by_the_actual_physical_lone_test K ν hν g
  let C := max v (d * q * 4 * b)
  refine ⟨C, hv.1.trans (le_max_left _ _), fun A => (hv.2.1 A).trans (le_max_left _ _), ?_⟩
  intro A H hH μ
  let disk := Metric.closedBall (0 : ℂ) 1
  let μD := (volume : Measure ℂ).restrict disk
  let X := totalDirectionalMass K g H
  obtain ⟨hMag, hX, hMass⟩ := hB H hH
  have hXint : Integrable X μD := hX
  let I := ∫ y, physicalOriginalTestMagnitude ν H y ∂μ
  have hI : 0 ≤ I := integral_nonneg fun y => Real.sqrt_nonneg _
  have hBound : (∫ z, X z ∂μD) ≤ b * I := hMass
  refine ⟨hMag, ?_⟩
  intro s t
  let B (c : ℝ) := intrinsicIntegrand g (affineLine A H c)
  let a := d * q * 4 * |t-s|
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hBint (r : ℝ) : Integrable (B r) volume :=
    ((the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation
      K g 1 A (fun _ => H)).2.1 (fun _ => r)).1
  have hPoint (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖B t z - B s z‖ ≤ a * X z := by
    let U := intrinsicHolonomyTuple g (affineLine A H s) z hz
    let V := intrinsicHolonomyTuple g (affineLine A H t) z hz
    have h0 : 0 ≤ 4 * |t-s| * X z := by
      exact mul_nonneg (by positivity) (totalDirectionalMass_nonneg K g H z)
    have htup : ‖(fun i => (V i : Matrix2)) - (fun i => (U i : Matrix2))‖ ≤
        4 * |t-s| * X z := by
      apply (pi_norm_le_iff_of_nonneg h0).2
      intro i
      change ‖(V i : Matrix2) - (U i : Matrix2)‖ ≤ _
      exact (original_intrinsic_direction_time_secant K g A H s t z hz i).trans
        (mul_le_mul_of_nonneg_left (one_mass_le_total K g H z i) (by positivity))
    have hval := (hQ U V).trans (mul_le_mul_of_nonneg_left htup hq)
    change ‖intrinsicIntegrand g (affineLine A H t) z - intrinsicIntegrand g (affineLine A H s) z‖ ≤ _
    simp only [intrinsicIntegrand,dite_eq_left hz,← mul_sub,norm_mul,Real.norm_eq_abs]
    exact (mul_le_mul (hD z hz) hval (abs_nonneg _) (by positivity)).trans_eq (by dsimp [a]; ring)
  have hRow : ∀ᵐ z ∂μD, ‖B t z - B s z‖ ≤ a * X z :=
    (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun z hz =>
      hPoint z (by simpa [disk,Metric.mem_closedBall,dist_zero_right] using hz)
  have hCut : disk.indicator (fun z => B t z - B s z) = fun z => B t z - B s z := by
    funext z
    by_cases hz : z ∈ disk
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have hz' : ¬ ‖z‖ ≤ 1 := by simpa [disk,Metric.mem_closedBall,dist_zero_right] using hz
      simp [B,intrinsicIntegrand,hz']
  unfold intrinsicValue
  change |(∫ z, B t z) - ∫ z, B s z| ≤ _
  rw [← integral_sub (hBint t) (hBint s), ← Real.norm_eq_abs, ← hCut,
    integral_indicator Metric.isClosed_closedBall.measurableSet]
  calc
    _ ≤ ∫ z, a * X z ∂μD := norm_integral_le_of_norm_le (hXint.const_mul a) hRow
    _ = a * ∫ z, X z ∂μD := integral_const_mul _ _
    _ ≤ a * (b * I) := mul_le_mul_of_nonneg_left hBound ha
    _ = d * q * 4 * b * I * |t-s| := by dsimp [a]; ring
    _ ≤ C * I * |t-s| := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hI) (abs_nonneg _)

theorem the_same_boundary_generator_has_its_value_and_physical_lone_secants_before_all_backgrounds :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∃ C : IntrinsicGenerator K → ℝ,
      ∀ g : IntrinsicGenerator K, 0 ≤ C g ∧
      (∀ A : SmoothConnection K, |intrinsicValue g A| ≤ C g) ∧
      ∀ (A H : SmoothConnection K), HasCompactSupport (testNormSquare ν H) →
        let μ := patchedConeMeasure K (ν : ℝ)
        Integrable (physicalOriginalTestMagnitude ν H) μ ∧
        ∀ s t : ℝ,
          |intrinsicValue g (affineLine A H t) - intrinsicValue g (affineLine A H s)| ≤
            C g * (∫ y, physicalOriginalTestMagnitude ν H y ∂μ) * |t - s| := by
  intro K ν hν
  choose C hC using one_generator K ν hν
  exact ⟨C, hC⟩

end KnotHolonomy.ProofExecution20261113.OriginalHolonomyValuesHaveUniformPhysicalLOneSecants

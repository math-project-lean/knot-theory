import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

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

namespace KnotHolonomy.ProofExecution20261113.OriginalHolonomyTubesControlTheirActualDiskTimeMassInLOne

open KnotHolonomy.ProofExecution20261113.B2825NativeVolterraTimeMassBounds
open KnotHolonomy.ProofExecution20261113.B2825OriginalWholeDiskMeasureDomination
open private nativeTimeRead nativeTimeRead_stronglyMeasurable
  actual_time_row_point_bounded_by_physical_frame from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

private theorem one_direction (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ))
    (P : IntrinsicGenerator K) (i : Fin P.arity) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ H : SmoothConnection K,
      let μ := patchedConeMeasure K (ν : ℝ)
      let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)
      Integrable (physicalOriginalTestMagnitude ν H) μ →
      Integrable (sameOriginalDiskTimeMass K P H i) μD ∧
      (∫ z, sameOriginalDiskTimeMass K P H i z ∂μD) ≤
        B * (∫ y, physicalOriginalTestMagnitude ν H y ∂μ) := by
  classical
  let Q := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  let q := P.tori.q i
  obtain ⟨A, hA, hq, hDom⟩ :=
    each_original_full_disk_holonomy_tube_has_actual_physical_volume_domination K P (ν : ℝ) hν.ne' i
  obtain ⟨M, hM, hRead⟩ := actual_time_row_point_bounded_by_physical_frame K P ν hν.ne' i
  refine ⟨M * A, mul_nonneg hM hA, ?_⟩
  intro H μ μD hg
  let : SFinite μD := inferInstanceAs (SFinite ((volume : Measure ℂ).restrict (Metric.closedBall (0:ℂ) 1)))
  let τ := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  let g := physicalOriginalTestMagnitude ν H
  let R := nativeTimeRead K P H i
  let ρ := (volume : Measure parameterTube).restrict Q
  have hProd : τ.prod μD = ρ :=
    Measure.prod_restrict (Icc (0:ℝ) 1) (Metric.closedBall (0:ℂ) 1)
  have hgA : Integrable g (ENNReal.ofReal A • μ) := hg.smul_measure ENNReal.ofReal_ne_top
  have hgMap : Integrable g (Measure.map q ρ) := hgA.mono_measure hDom
  have hpull : Integrable (g ∘ q) ρ := hgMap.comp_aemeasurable hq
  have hb : Integrable (fun x => M * (g ∘ q) x) ρ := hpull.const_mul M
  have hpoint : ∀ᵐ x ∂ρ, ‖R x‖ ≤ M * (g ∘ q) x :=
    (ae_restrict_mem (μ := (volume : Measure parameterTube))
      (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)).mono
      (fun x hx => hRead H x hx)
  have hR : Integrable R ρ :=
    hb.mono' (nativeTimeRead_stronglyMeasurable K P H i).aestronglyMeasurable hpoint
  have hRT : Integrable R (τ.prod μD) := by rwa [hProd]
  have hEq (z : ℂ) : sameOriginalDiskTimeMass K P H i z = ∫ t, R (t,z) ∂τ := by
    by_cases hz : ‖z‖ ≤ 1
    · rw [sameOriginalDiskTimeMass,dite_eq_left hz,actualTimeCoefficientMass,
        intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show _ = nativeTimeRead K P H i (t,z)
      rw [nativeTimeRead,dite_eq_left hz]
    · rw [sameOriginalDiskTimeMass,dite_eq_right hz]
      have he : (fun t => R (t,z)) = fun _ : ℝ => (0:ℝ) :=
        funext (fun t => dite_eq_right hz)
      rw [he,integral_zero]
  rw [funext hEq]
  refine ⟨hRT.integral_prod_right, ?_⟩
  rw [← integral_prod_symm R hRT, hProd]
  calc
    _ ≤ ∫ x, M * (g ∘ q) x ∂ρ :=
      integral_mono_ae hR hb (hpoint.mono fun x hx => (le_abs_self (R x)).trans hx)
    _ = M * ∫ y, g y ∂Measure.map q ρ := by
      rw [integral_const_mul, integral_map hq hgMap.aestronglyMeasurable]
      rfl
    _ ≤ M * ∫ y, g y ∂(ENNReal.ofReal A • μ) :=
      mul_le_mul_of_nonneg_left (integral_mono_measure hDom
        (Eventually.of_forall fun y => Real.sqrt_nonneg _) hgA) hM
    _ = _ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hA, smul_eq_mul, mul_assoc]

theorem the_original_disk_time_masses_are_controlled_by_the_actual_physical_lone_test :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∀ P : IntrinsicGenerator K, ∃ B : ℝ, 0 ≤ B ∧
      ∀ H : SmoothConnection K, HasCompactSupport (testNormSquare ν H) →
        let μ := patchedConeMeasure K (ν : ℝ)
        let μD := (volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) 1)
        let X := fun z => ∑ i : Fin P.arity, sameOriginalDiskTimeMass K P H i z
        Integrable (physicalOriginalTestMagnitude ν H) μ ∧
        Integrable X μD ∧
        (∫ z, X z ∂μD) ≤ B * (∫ y, physicalOriginalTestMagnitude ν H y ∂μ) := by
  classical
  intro K ν hν P
  choose C hC hDir using one_direction K ν hν P
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro H hH μ μD X
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  have hg : Integrable (physicalOriginalTestMagnitude ν H) μ :=
    (physical_testMagnitude_memLp ν hν H hH).integrable (by norm_num)
  have hI (i : Fin P.arity) (_ : i ∈ Finset.univ) :
      Integrable (sameOriginalDiskTimeMass K P H i) μD := (hDir i H hg).1
  refine ⟨hg, integrable_finsetSum Finset.univ hI, ?_⟩
  unfold X
  rw [integral_finsetSum _ hI, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (hDir i H hg).2

end KnotHolonomy.ProofExecution20261113.OriginalHolonomyTubesControlTheirActualDiskTimeMassInLOne

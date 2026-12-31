import KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped Topology ContDiff MeasureTheory ENNReal Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCutoffFluxSuppliesItsActualCollaredBoundary
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open KnotHolonomy.ProofExecution20261113.OriginalWeightedRelativeIntegralsKeepTheirActualOrientedChartValues
open KnotHolonomy.ProofExecution20261113.OriginalNativeTwoFrameOverlapHasItsActualRelativeFaceTransfer
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactCutoffReadsTheFullKappa

universe u

theorem the_native_compact_cutoff_reads_the_full_kappa :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
      (FA FB : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
      ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel P
      let κ := nativeSignedCurvatureDifference S A B
      let j := nativeRelativeDerivativeDensity S A B
      (∀ p : P, ASDConfiguration.kappaDensity S.bundle S.metricData.metric B p = 0) →
      ∀ φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
      (∀ p, φ p ≠ 1 → κ p = 0) →
      HasCompactSupport κ ∧
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
      Integrable (j φ) S.measure ∧
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A =
        -(∫ p, j φ p ∂S.measure) := by
  intro K d ν omega S hGeom A B FA FB hFA hFB G P κ j hB φ hφ hcompact hvanish
  let : MeasurableSpace P := borel P
  have hfull : (fun p => φ p * κ p) = κ := by
    funext p
    by_cases hp : φ p = 1
    · rw [hp, one_mul]
    · rw [hvanish p hp, mul_zero]
  have hc : HasCompactSupport κ := by
    have hh : HasCompactSupport (fun p => φ p * κ p) := hcompact.mul_right
    exact hfull ▸ hh
  have he : κ = ASDConfiguration.kappaDensity S.bundle S.metricData.metric A := by
    funext p
    change ASDConfiguration.kappaDensity S.bundle S.metricData.metric A p -
      ASDConfiguration.kappaDensity S.bundle S.metricData.metric B p = _
    rw [hB p, sub_zero]
  have ht := (the_same_original_native_curvature_pair_has_its_global_compact_test_stokes
    S hGeom A B FA FB hFA hFB).1 φ hφ hcompact
  change Integrable (fun p => φ p * κ p) S.measure ∧ Integrable (j φ) S.measure ∧
    (∫ p, φ p * κ p ∂S.measure) = -(∫ p, j φ p ∂S.measure) at ht
  rw [hfull,he] at ht
  exact ⟨hc,ht⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
      (FA FB : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
      ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel P
      let κ := nativeSignedCurvatureDifference S A B
      let j := nativeRelativeDerivativeDensity S A B
      (∀ p : P, ASDConfiguration.kappaDensity S.bundle S.metricData.metric B p = 0) →
      ∀ φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
      (∀ p, φ p ≠ 1 → κ p = 0) →
      HasCompactSupport κ ∧
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
      Integrable (j φ) S.measure ∧
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A =
        -(∫ p, j φ p ∂S.measure) := the_native_compact_cutoff_reads_the_full_kappa.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactCutoffReadsTheFullKappa

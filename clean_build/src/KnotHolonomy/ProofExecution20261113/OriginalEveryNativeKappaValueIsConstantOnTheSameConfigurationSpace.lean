import KnotHolonomy.ProofExecution20261113.OriginalAdaptedAxisChartsSupplyTheirOwnInnerTangentialWindows
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCutoffsAndLocalTubesGiveSectorRigidity
import KnotHolonomy.ProofExecution20261113.OriginalInnerAxisTestsHaveTheirFullUniformFirstJet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open scoped _root_.Topology ContDiff ENNReal Manifold BigOperators Pointwise Matrix MatrixOrder InnerProductSpace
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAxisChartsSupplyTheirOwnInnerTangentialWindows
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCutoffsAndLocalTubesGiveSectorRigidity
open KnotHolonomy.ProofExecution20261113.OriginalInnerAxisTestsHaveTheirFullUniformFirstJet

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryNativeKappaValueIsConstantOnTheSameConfigurationSpace

universe u

theorem the_actual_native_kappa_values_on_the_same_configuration_space_are_equal :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (_hν : 0 < ν) (_hS : S.GeometryConditions)
      (x y : S.Configuration) (Fref : ASDClosedGraph.TwoForm S.bundle),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let Tan := TangentSpace (𝓡 4) (M := P)
    let Z := Model 4
    (∀ a : P,
      @Measurable P (Z →L[ℝ] Z) (borel P) (borel (Z →L[ℝ] Z))
        (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt Z Tan q).symmL ℝ q))) →
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref →
    MemLp (readOriginalFullCurvature S Fref) 2 S.measure →
    let κ := ASDClosedGraph.OriginalKappaRelation S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order
    ∀ v w : ℝ, κ x v → κ y w → v = w := by
  intro K d ν omega S hν hS x y Fref G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro Tan Z hBorel hFref iFref κ
  refine the_physical_end_cutoffs_and_local_axis_plateaus_identify_every_kappa_value
    S hν hS x y Fref hBorel hFref iFref ?_
  intro s C x₀
  obtain ⟨hx, hz, h₂, h₃, lo, hi, R, r, η, h⟩ :=
    the_actual_adapted_axis_charts_supply_their_own_inner_tangential_windows S hS s
  exact ⟨lo, hi, R, r, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    the_original_inner_axis_tests_have_their_full_uniform_first_jet
      S hS s hx hz h₂ h₃ lo hi R r η h⟩

end KnotHolonomy.ProofExecution20261113.OriginalEveryNativeKappaValueIsConstantOnTheSameConfigurationSpace

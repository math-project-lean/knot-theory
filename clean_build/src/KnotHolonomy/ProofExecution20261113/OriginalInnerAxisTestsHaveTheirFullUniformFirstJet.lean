import KnotHolonomy.ProofExecution20261113.OriginalTangentialAxisTestsCutDownToAStillSmallerTube
import KnotHolonomy.ProofExecution20261113.OriginalScalarDerivativesAreBoundedInEveryMetricFrameOnCompacts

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
open KnotHolonomy.ProofExecution20261113.OriginalTangentialAxisTestsCutDownToAStillSmallerTube
open KnotHolonomy.ProofExecution20261113.OriginalScalarDerivativesAreBoundedInEveryMetricFrameOnCompacts

namespace KnotHolonomy.ProofExecution20261113.OriginalInnerAxisTestsHaveTheirFullUniformFirstJet

universe u

theorem the_original_inner_axis_tests_have_their_full_uniform_first_jet :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    ∀ s : Completion.Surface d,
    let C := S.metricData.normalCharts s
    let x₀ := Completion.surfaceMap d s
    let z₀ := C.chart.symm x₀
    x₀ ∈ C.chart.target → z₀ ∈ C.chart.source → z₀ 2 = 0 → z₀ 3 = 0 →
    ∀ (lo hi : Z2) (R r : ℝ) (η : Model 2 → ℝ),
      (lo ≤ hi ∧ 0 < r ∧ r < R ∧ originalCoordinateTube lo hi R ⊆ C.chart.source ∧
      ContDiff ℝ ∞ η ∧
      tsupport η ⊆ (WithLp.ofLp : Model 2 → Z2) ⁻¹' Set.Icc lo hi ∧
      (∀ᶠ y in 𝓝 (ASDGeometry.baseCoordinates z₀), η y = 1)) →
    ∃ (U : Set (Completion.Ambient d)) (χ : P → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ (∀ p : P, p.val ∈ U → χ p = 1) ∧
      tsupport χ ⊆ actualNativePuncturedPositiveTube C lo hi r ∧
      (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
          ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |χ p| ≤ M) ∧
          ∀ p, ∀ i : Fin 4, |mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) := by
  classical
  intro K d ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hS s C x₀ z₀ hx hz h₂ h₃ lo hi R r η h
  obtain ⟨U,χ,hU,hxU,hOne,hsupp,hχ,A,hA,hval,L,hL,hout⟩ :=
    the_same_tangential_axis_tests_cut_down_to_a_still_smaller_tube
      S hS s hx hz h₂ h₃ lo hi R r η h
  obtain ⟨B,_,hin⟩ :=
    smooth_scalar_first_derivatives_are_bounded_in_every_actual_metric_frame_on_compacts
      S.metricData.metric χ hχ L hL
  refine ⟨U,χ,hU,hxU,hOne,hsupp,hχ,max A B,hA.trans (le_max_left _ _),
    fun p => (hval p).trans (le_max_left _ _),?_⟩
  intro p i
  by_cases hp : p ∈ L
  · exact (hin p hp i).trans (le_max_right _ _)
  · exact (hout p hp i).trans (le_max_left _ _)

end KnotHolonomy.ProofExecution20261113.OriginalInnerAxisTestsHaveTheirFullUniformFirstJet

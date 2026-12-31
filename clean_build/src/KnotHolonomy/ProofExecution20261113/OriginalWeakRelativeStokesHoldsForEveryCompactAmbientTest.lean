import KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureHasZeroIntegralInEveryInnerTube
import KnotHolonomy.ProofExecution20261113.OriginalCompactAmbientSupportNeedsOnlyLocalAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalAdaptedAxisChartsSupplyTheirOwnInnerTangentialWindows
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
open KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureHasZeroIntegralInEveryInnerTube
open KnotHolonomy.ProofExecution20261113.OriginalCompactAmbientSupportNeedsOnlyLocalAxisPlateaus
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAxisChartsSupplyTheirOwnInnerTangentialWindows
open KnotHolonomy.ProofExecution20261113.OriginalInnerAxisTestsHaveTheirFullUniformFirstJet

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakRelativeStokesHoldsForEveryCompactAmbientTest

universe u

theorem the_actual_weak_relative_stokes_identity_holds_for_every_compact_ambient_test :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (_hν : 0 < ν) (_hS : S.GeometryConditions)
      (x y : S.Configuration) (Fref Fa Fb : ASDClosedGraph.TwoForm S.bundle),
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
    sameNativeWeakCurvature S x Fa → sameNativeWeakCurvature S y Fb →
    ∀ (a b : ASDAdjoint.CovariantTensor S.bundle 1),
    originalPairOneRealization S x a → originalPairOneRealization S y b →
    letI := G.ambientT2
    ∀ Q : Set (Completion.Ambient d), IsCompact Q →
    ∀ φ : P → ℝ, (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ ∧
          ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |φ p| ≤ M) ∧
          ∀ p, ∀ i : Fin 4, |mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) →
    (∀ p : P, p.val ∉ Q → φ p = 0) →
    let g := originalWeakSameNativeTubeDensity S a b Fa Fb φ
    Integrable g S.measure ∧ (∫ p, g p ∂S.measure) = 0 := by
  intro K d ν omega S hν hS x y Fref Fa Fb G P
  let := G.ambientCharts
  let := G.ambientManifold
  let : MeasurableSpace P := borel P
  intro Tan Z hBorel hFref iFref hx hy a b ha hb
  let := G.ambientT2
  intro Q hQ
  refine the_actual_compact_ambient_support_needs_only_local_axis_plateaus
    S hν hS x y Fref Fa Fb hBorel hFref iFref hx hy a b ha hb Q hQ ?_
  intro z _ hout
  have hsurf : z ∈ range (Completion.surfaceMap d) := by
    by_contra hz
    exact hout ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨s, rfl⟩ := hsurf
  obtain ⟨hx₀, hz₀, h₂, h₃, lo, hi, R, r, η, h⟩ :=
    the_actual_adapted_axis_charts_supply_their_own_inner_tangential_windows S hS s
  obtain ⟨U, χ, hU, hs, hone, hsupp, hχ⟩ :=
    the_original_inner_axis_tests_have_their_full_uniform_first_jet
      S hS s hx₀ hz₀ h₂ h₃ lo hi R r η h
  refine ⟨U, χ, hU, hs, hone, hχ, ?_⟩
  intro ψ hsub hψ
  obtain ⟨hreg, B, hB, hval, hder⟩ := hψ
  exact the_actual_weak_signed_curvature_density_has_zero_integral_in_every_inner_tube
    S hν hS x y Fref Fa Fb hBorel hFref iFref hx hy a b ha hb s lo hi R r
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 ψ hreg (hsub.trans hsupp) B B hB hB hval (fun p _ => hder p)

end KnotHolonomy.ProofExecution20261113.OriginalWeakRelativeStokesHoldsForEveryCompactAmbientTest

import KnotHolonomy.ProofExecution20261113.OriginalHeightCutoffsHaveTheirUniformPhysicalFirstDerivative
import KnotHolonomy.ProofExecution20261113.OriginalActualBodyHeightCutoffsIdentifyNativeKappaValues
import KnotHolonomy.ProofExecution20261113.OriginalCompactAmbientSupportNeedsOnlyLocalAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureHasZeroIntegralInEveryInnerTube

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
open KnotHolonomy.ProofExecution20261113.OriginalHeightCutoffsHaveTheirUniformPhysicalFirstDerivative
open KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureHasZeroIntegralInEveryInnerTube
open KnotHolonomy.ProofExecution20261113.OriginalActualBodyHeightCutoffsIdentifyNativeKappaValues
open KnotHolonomy.ProofExecution20261113.OriginalCompactAmbientSupportNeedsOnlyLocalAxisPlateaus

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCutoffsAndLocalTubesGiveSectorRigidity

universe u

theorem the_physical_end_cutoffs_and_local_axis_plateaus_identify_every_kappa_value :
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
    (∀ s : Completion.Surface d,
      let C := S.metricData.normalCharts s
      let x₀ := Completion.surfaceMap d s
      ∃ (lo hi : Z2) (R r : ℝ),
        lo ≤ hi ∧ 0 < r ∧ r < R ∧ originalCoordinateTube lo hi R ⊆ C.chart.source ∧
        ∃ (U : Set (Completion.Ambient d)) (χ : P → ℝ),
          IsOpen U ∧ x₀ ∈ U ∧ (∀ p : P, p.val ∈ U → χ p = 1) ∧
          tsupport χ ⊆ actualNativePuncturedPositiveTube C lo hi r ∧
          (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ ∧
          ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |χ p| ≤ M) ∧
          ∀ p, ∀ i : Fin 4, |mvfderiv (𝓡 4) χ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M)) →
    ∀ v w : ℝ, κ x v → κ y w → v = w := by
  classical
  intro K d ν omega S hν hS x y Fref G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro Tan Z hBorel hFref iFref κ hlocal
  let φ := fun (n : ℕ) (p : P) =>
    1 - Real.smoothTransition (actualCompletedHeight d p.val - ((n : ℝ) + 2))
  obtain ⟨M, hM, hcut⟩ :=
    the_actual_height_cutoffs_have_their_uniform_physical_first_derivative S hS
  refine the_actual_body_height_cutoffs_identify_native_kappa_values
    S hν hS x y Fref hBorel hFref iFref
    ⟨M, hM.le, fun n => (hcut n).2.2.2.2⟩ ?_
  intro Fa Fb hx hy a b ha hb n
  letI := G.ambientT2
  let Q := {z : Completion.Ambient d | actualCompletedHeight d z ≤ (n : ℝ) + 3}
  obtain ⟨hQ, hsmooth, hrange, hfar, hgrad⟩ := hcut n
  refine the_actual_compact_ambient_support_needs_only_local_axis_plateaus
    S hν hS x y Fref Fa Fb hBorel hFref iFref hx hy a b ha hb Q hQ ?_ (φ n)
    ⟨hsmooth, M + 1, by positivity, ?_, ?_⟩ ?_
  · intro z _ hout
    have hsurf : z ∈ range (Completion.surfaceMap d) := by
      by_contra hz
      exact hout ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨s, rfl⟩ := hsurf
    obtain ⟨lo, hi, R, r, hlo, hr, hrR, hC, U, χ, hU, hs, hone, hsupp, hχ⟩ := hlocal s
    refine ⟨U, χ, hU, hs, hone, hχ, ?_⟩
    intro ψ hsub hψ
    obtain ⟨hreg, B, hB, hval, hder⟩ := hψ
    exact the_actual_weak_signed_curvature_density_has_zero_integral_in_every_inner_tube
      S hν hS x y Fref Fa Fb hBorel hFref iFref hx hy a b ha hb s lo hi R r
      hlo hr hrR hC ψ hreg (hsub.trans hsupp) B B hB hB hval (fun p _ => hder p)
  · intro p
    exact (abs_of_nonneg (hrange p).1).le.trans
      ((hrange p).2.trans (le_add_of_nonneg_left hM.le))
  · intro p i
    exact (hgrad p i).trans (le_add_of_nonneg_right zero_le_one)
  · intro p hp
    exact hfar p (lt_of_not_ge hp)

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCutoffsAndLocalTubesGiveSectorRigidity

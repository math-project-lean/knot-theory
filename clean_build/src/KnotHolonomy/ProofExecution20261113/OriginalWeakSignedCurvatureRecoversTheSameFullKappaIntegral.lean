import KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
import KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux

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

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureRecoversTheSameFullKappaIntegral

universe u

private theorem signed_bound (r c σ M : ℝ) (D T : Fin 4 → ℝ)
    (hr : |r| ≤ M) (hσ : |σ| = 1) (hD : ∀ i, |D i| ≤ M) :
    ‖r * c + σ * ∑ i : Fin 4, ((-1 : ℝ)^i.val * D i) * T i‖ ≤
      M * |c| + ∑ i : Fin 4, M * |T i| := by
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  · rw [abs_mul, hσ, one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_right (hD i) (abs_nonneg _)

theorem the_same_native_signed_density_recovers_the_full_kappa_integral :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (hν : 0 < ν) (hS : S.GeometryConditions)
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
    let ka := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fa
    let kb := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fb
    Integrable ka S.measure → Integrable kb S.measure →
    ∀ (φ : ℕ → P → ℝ) (M : ℝ), 0 ≤ M →
    (∀ n p, |φ n p| ≤ M) →
    (∀ n p (i : Fin 4), |mvfderiv (𝓡 4) (φ n) p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) →
    (∀ p, ∀ᶠ n in atTop, φ n =ᶠ[𝓝 p] (fun _ => (1 : ℝ))) →
    (∀ n, let g := originalWeakSameNativeTubeDensity S a b Fa Fb (φ n)
      Integrable g S.measure ∧ (∫ p, g p ∂S.measure) = 0) →
    (∫ p, ka p ∂S.measure) = ∫ p, kb p ∂S.measure := by
  classical
  intro K d ν omega S hν hS x y Fref Fa Fb G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro Tan Z _hBorel hFref iFref hx hy a b ha hb ka kb ika ikb φ M _hM hφ hD hlocal hg
  obtain ⟨an,bn,A,B,F,H,_hxCore,_hyCore,_hCore,_hOne,_hCoreInt,_hFaInt,_hFbInt,
    _hFL,_hHL,_hPoint,hα⟩ :=
    the_same_original_reference_pair_has_its_strong_native_rank_two_transgression
      S hν hS x y Fref Fa Fb hFref iFref hx hy a b ha hb
  let T := fun i : Fin 4 => originalWeakNativeMetricTripleRead S a b Fa Fb
    (i.succAbove 0) (i.succAbove 1) (i.succAbove 2)
  have iT (i : Fin 4) : Integrable (T i) S.measure :=
    (hα (i.succAbove 0) (i.succAbove 1) (i.succAbove 2)).2.1
  let g := fun n => originalWeakSameNativeTubeDensity S a b Fa Fb (φ n)
  let bound := fun p : P => M * |ka p - kb p| + ∑ i : Fin 4, M * |T i p|
  have ib : Integrable bound S.measure :=
    ((ika.sub ikb).abs.const_mul M).add
      (integrable_finsetSum Finset.univ (f := fun i p => M * |T i p|)
        fun i _ => (iT i).abs.const_mul M)
  have hbound (n : ℕ) : ∀ᵐ p ∂S.measure, ‖g n p‖ ≤ bound p := by
    refine Eventually.of_forall fun p => ?_
    have hσ : |metricOrientationSign G p| = 1 := by
      unfold metricOrientationSign
      split <;> simp
    exact signed_bound (φ n p) (ka p - kb p) (metricOrientationSign G p) M
      (fun i => mvfderiv (𝓡 4) (φ n) p (CovariantSobolev.metricFrame S.metricData.metric p i))
      (fun i => T i p) (hφ n p) hσ (hD n p)
  have hlim (p : P) : Tendsto (fun n => g n p) atTop (𝓝 (ka p - kb p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlocal p] with n hn
    have hval : φ n p = 1 := hn.eq_of_nhds
    have hd : mvfderiv (𝓡 4) (φ n) p = 0 := by
      unfold mvfderiv
      rw [hn.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ)), mfderiv_const]
      simp
    simp only [g, originalWeakSameNativeTubeDensity, hval, hd, zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, one_mul, ka, kb]
  have hl := tendsto_integral_of_dominated_convergence (μ := S.measure) (F := g)
    (f := fun p => ka p - kb p) bound (fun n => (hg n).1.aestronglyMeasurable)
    ib hbound (Eventually.of_forall hlim)
  have hz : Tendsto (fun n => ∫ p, g n p ∂S.measure) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hg n).2.symm)
  have he := tendsto_nhds_unique hl hz
  rw [integral_sub ika ikb] at he
  exact sub_eq_zero.mp he

end KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureRecoversTheSameFullKappaIntegral

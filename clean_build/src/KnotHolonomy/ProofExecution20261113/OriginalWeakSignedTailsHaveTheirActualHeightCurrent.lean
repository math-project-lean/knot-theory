import KnotHolonomy.ProofExecution20261113.OriginalWeakRelativeStokesHoldsForEveryCompactAmbientTest
import KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureRecoversTheSameFullKappaIntegral
import KnotHolonomy.ProofExecution20261113.OriginalHeightCutoffsHaveTheirUniformPhysicalFirstDerivative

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
open KnotHolonomy.ProofExecution20261113.OriginalWeakRelativeStokesHoldsForEveryCompactAmbientTest
open KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureRecoversTheSameFullKappaIntegral
open KnotHolonomy.ProofExecution20261113.OriginalHeightCutoffsHaveTheirUniformPhysicalFirstDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakSignedTailsHaveTheirActualHeightCurrent

universe u

private theorem currentAlgebra (g h ψ D σ : ℝ) (v w t : Fin 4 → ℝ)
    (hw : ∀ i, w i = -g * v i) :
    g * ((h * D + σ * ∑ i : Fin 4, ((-1 : ℝ)^i.val * v i) * t i) - h * D) =
      ψ * D - (ψ * D + σ * ∑ i : Fin 4, ((-1 : ℝ)^i.val * w i) * t i) := by
  have hs : (∑ i : Fin 4, ((-1 : ℝ)^i.val * w i) * t i) =
      -g * ∑ i : Fin 4, ((-1 : ℝ)^i.val * v i) * t i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i]
    ring
  rw [hs]
  ring

theorem the_same_original_weak_signed_pair_has_its_actual_height_current_under_every_right_test :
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
    let ka := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fa
    let kb := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric Fb
    Integrable ka S.measure → Integrable kb S.measure →
    let D := fun p => ka p - kb p
    let h := fun p : P => actualCompletedHeight d p.val
    let H := fun p : P => originalWeakSameNativeTubeDensity S a b Fa Fb h p - h p * D p
    Integrable D S.measure ∧ (∫ p, D p ∂S.measure) = 0 ∧
    ∀ Q : Set (Completion.Ambient d), IsCompact Q →
    ∀ (ψ : P → ℝ) (g : ℝ → ℝ), (ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
          ∃ M : ℝ, 0 ≤ M ∧ (∀ p, |ψ p| ≤ M) ∧
          ∀ p, ∀ i : Fin 4, |mvfderiv (𝓡 4) ψ p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) →
    (∀ p : P, p.val ∉ Q → ψ p = 0) →
    (∀ p : P, ∀ i : Fin 4,
      mvfderiv (𝓡 4) ψ p (CovariantSobolev.metricFrame S.metricData.metric p i) =
      -g (h p) * mvfderiv (𝓡 4) h p (CovariantSobolev.metricFrame S.metricData.metric p i)) →
    Integrable (fun p => ψ p * D p) S.measure ∧
    Integrable (fun p => g (h p) * H p) S.measure ∧
    (∫ p, ψ p * D p ∂S.measure) = ∫ p, g (h p) * H p ∂S.measure := by
  intro K d ν omega S hν hS x y Fref Fa Fb G P
  let := G.ambientCharts
  let := G.ambientManifold
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro Tan Z hBorel hFref iFref hx hy a b ha hb ka kb ika ikb D h H
  let := G.ambientT2
  have htest := the_actual_weak_relative_stokes_identity_holds_for_every_compact_ambient_test
    S hν hS x y Fref Fa Fb hBorel hFref iFref hx hy a b ha hb
  have iD : Integrable D S.measure := ika.sub ikb
  refine ⟨iD, ?_, ?_⟩
  · let φ := fun (n : ℕ) (p : P) =>
      1 - Real.smoothTransition (actualCompletedHeight d p.val - ((n : ℝ) + 2))
    obtain ⟨M, hM, hcut⟩ :=
      the_actual_height_cutoffs_have_their_uniform_physical_first_derivative S hS
    have hφ (n : ℕ) (p : P) : |φ n p| ≤ M + 1 := by
      have hp := (hcut n).2.2.1 p
      exact (abs_of_nonneg hp.1).le.trans (hp.2.trans (le_add_of_nonneg_left hM.le))
    have hder (n : ℕ) (p : P) (i : Fin 4) :
        |mvfderiv (𝓡 4) (φ n) p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M + 1 :=
      ((hcut n).2.2.2.2 p i).trans (le_add_of_nonneg_right zero_le_one)
    have hlocal (p : P) : ∀ᶠ n in atTop, φ n =ᶠ[𝓝 p] (fun _ => (1 : ℝ)) := by
      have hc : Continuous (fun q : P => actualCompletedHeight d q.val) :=
        (actualCompletedHeight_continuous d).comp continuous_subtype_val
      obtain ⟨N, hN⟩ := exists_nat_gt (actualCompletedHeight d p.val)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hp : actualCompletedHeight d p.val < (n : ℝ) + 2 :=
        (hN.trans_le (Nat.cast_le.mpr hn)).trans (lt_add_of_pos_right _ (by norm_num))
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      change 1 - Real.smoothTransition (actualCompletedHeight d q.val - ((n : ℝ) + 2)) = 1
      rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hq)), sub_zero]
    change (∫ p, ka p - kb p ∂S.measure) = 0
    rw [integral_sub ika ikb, sub_eq_zero]
    refine the_same_native_signed_density_recovers_the_full_kappa_integral
      S hν hS x y Fref Fa Fb hBorel hFref iFref hx hy a b ha hb ika ikb φ (M + 1)
      (by positivity) hφ hder hlocal ?_
    intro n
    obtain ⟨hQ, hsmooth, _, hfar, _⟩ := hcut n
    exact htest _ hQ (φ n) ⟨hsmooth, M + 1, by positivity, hφ n, hder n⟩
      (fun p hp => hfar p (lt_of_not_ge hp))
  · intro Q hQ ψ g hψ hsupp hg
    obtain ⟨it, ht⟩ := htest Q hQ ψ hψ hsupp
    obtain ⟨hs, M, _, hval, _⟩ := hψ
    have iψ : Integrable (fun p => ψ p * D p) S.measure :=
      iD.bdd_mul (c := M) hs.continuous.aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hval p)
    have heq : (fun p => g (h p) * H p) =
        fun p => ψ p * D p - originalWeakSameNativeTubeDensity S a b Fa Fb ψ p := by
      funext p
      exact currentAlgebra (g (h p)) (h p) (ψ p) (D p) (metricOrientationSign G p)
        (fun i => mvfderiv (𝓡 4) h p (CovariantSobolev.metricFrame S.metricData.metric p i))
        (fun i => mvfderiv (𝓡 4) ψ p (CovariantSobolev.metricFrame S.metricData.metric p i))
        (fun i => originalWeakNativeMetricTripleRead S a b Fa Fb (i.succAbove 0)
          (i.succAbove 1) (i.succAbove 2) p) (hg p)
    refine ⟨iψ, ?_, ?_⟩
    · rw [heq]
      exact iψ.sub it
    · rw [heq, integral_sub iψ it, ht, sub_zero]

end KnotHolonomy.ProofExecution20261113.OriginalWeakSignedTailsHaveTheirActualHeightCurrent

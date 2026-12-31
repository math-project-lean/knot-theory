import KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureRecoversTheSameFullKappaIntegral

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
open KnotHolonomy.ProofExecution20261113.OriginalWeakSignedCurvatureRecoversTheSameFullKappaIntegral

namespace KnotHolonomy.ProofExecution20261113.OriginalActualBodyHeightCutoffsIdentifyNativeKappaValues

universe u

theorem the_actual_body_height_cutoffs_identify_native_kappa_values :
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
    let φ := fun (n : ℕ) (p : P) =>
      1 - Real.smoothTransition (actualCompletedHeight d p.val - ((n : ℝ) + 2))
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n p (i : Fin 4),
      |mvfderiv (𝓡 4) (φ n) p (CovariantSobolev.metricFrame S.metricData.metric p i)| ≤ M) →
    (∀ (Fa Fb : ASDClosedGraph.TwoForm S.bundle),
      sameNativeWeakCurvature S x Fa → sameNativeWeakCurvature S y Fb →
      ∀ a b : ASDAdjoint.CovariantTensor S.bundle 1,
      originalPairOneRealization S x a → originalPairOneRealization S y b →
      ∀ n, let g := originalWeakSameNativeTubeDensity S a b Fa Fb (φ n)
        Integrable g S.measure ∧ (∫ p, g p ∂S.measure) = 0) →
    ∀ v w : ℝ, κ x v → κ y w → v = w := by
  classical
  intro K d ν omega S hν hS x y Fref G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro Tan Z hBorel hFref iFref κ φ hderiv htest v w hv hw
  obtain ⟨Fa, hx, ika, hval⟩ := hv
  obtain ⟨Fb, hy, ikb, hwval⟩ := hw
  have hreal (z : S.Configuration) (F : ASDClosedGraph.TwoForm S.bundle)
      (hz : sameNativeWeakCurvature S z F) :
      ∃ c : ASDAdjoint.CovariantTensor S.bundle 1, originalPairOneRealization S z c := by
    obtain ⟨c, _dc, _R, hc, _⟩ := hz
    exact ⟨c, hc⟩
  obtain ⟨a, ha⟩ := hreal x Fa hx
  obtain ⟨b, hb⟩ := hreal y Fb hy
  obtain ⟨M, hM, hD⟩ := hderiv
  have hφ (n : ℕ) (p : P) : |φ n p| ≤ M + 1 := by
    let t := actualCompletedHeight d p.val - ((n : ℝ) + 2)
    change |1 - Real.smoothTransition t| ≤ M + 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one t))]
    exact (sub_le_self _ (Real.smoothTransition.nonneg t)).trans (le_add_of_nonneg_left hM)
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
  refine hval.trans (Eq.trans ?_ hwval.symm)
  exact the_same_native_signed_density_recovers_the_full_kappa_integral
    S hν hS x y Fref Fa Fb hBorel hFref iFref hx hy a b ha hb ika ikb φ (M + 1)
    (add_nonneg hM zero_le_one) hφ
    (fun n p i => (hD n p i).trans (le_add_of_nonneg_right zero_le_one))
    hlocal (htest Fa Fb hx hy a b ha hb)

end KnotHolonomy.ProofExecution20261113.OriginalActualBodyHeightCutoffsIdentifyNativeKappaValues

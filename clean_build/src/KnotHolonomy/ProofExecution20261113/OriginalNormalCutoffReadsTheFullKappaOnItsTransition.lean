import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactCutoffReadsTheFullKappa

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
open KnotHolonomy.ProofExecution20261113.OriginalNativeCompactCutoffReadsTheFullKappa

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalCutoffReadsTheFullKappaOnItsTransition

universe u

theorem the_normal_cutoff_reads_the_full_kappa_on_its_transition :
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
      let T := originalGlobalNativeRelativeThreeForm S.bundle A B
      (∀ p : P, ASDConfiguration.kappaDensity S.bundle S.metricData.metric B p = 0) →
      ∀ ψ τ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ →
      HasCompactSupport (ψ * τ) →
      (∀ p, ψ p ≠ 1 → κ p = 0) →
      (∀ p, τ p ≠ 1 → κ p = 0) →
      (∀ p, τ p ≠ 1 ∨ mvfderiv (𝓡 4) τ p ≠ 0 → T p = 0) →
      HasCompactSupport κ ∧
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
      j (ψ * τ) = j ψ ∧ Integrable (j ψ) S.measure ∧
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A =
        -(∫ p, j ψ p ∂S.measure) ∧
      (∀ p, mvfderiv (𝓡 4) ψ p = 0 ∨ T p = 0 → j ψ p = 0) ∧
      ∀ W : Set P, (∀ p ∉ W, mvfderiv (𝓡 4) ψ p = 0) →
        (∀ p ∉ W, j ψ p = 0) ∧ IntegrableOn (j ψ) W S.measure ∧
        ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A =
          -(∫ p in W, j ψ p ∂S.measure) := by
  intro K d ν omega S hGeom A B FA FB hFA hFB G P κ j T hB ψ τ hψ hτ hcompact hψκ hτκ hT
  let : MeasurableSpace P := borel P
  have hvanish (p : P) (hp : (ψ * τ) p ≠ 1) : κ p = 0 := by
    by_cases h : ψ p = 1
    · apply hτκ p
      intro he
      exact hp (by rw [Pi.mul_apply,h,he,one_mul])
    · exact hψκ p h
  obtain ⟨hκ,hA,hint,hmass⟩ := the_native_compact_cutoff_reads_the_full_kappa
    S hGeom A B FA FB hFA hFB hB (ψ * τ) (hψ.mul hτ) hcompact hvanish
  have hz (f : P → ℝ) (p : P) (h : mvfderiv (𝓡 4) f p = 0 ∨ T p = 0) : j f p = 0 := by
    unfold j nativeRelativeDerivativeDensity
    rw [native_differential_wedge_apply]
    rcases h with hd | ht
    · rw [hd]
      simp
    · change originalGlobalNativeRelativeThreeForm S.bundle A B p = 0 at ht
      rw [ht]
      simp
  have he : j (ψ * τ) = j ψ := by
    funext p
    by_cases ht : T p = 0
    · exact (hz _ p (Or.inr ht)).trans (hz _ p (Or.inr ht)).symm
    have hp : τ p = 1 := by
      by_contra h
      exact ht (hT p (Or.inl h))
    have hd : mvfderiv (𝓡 4) τ p = 0 := by
      by_contra h
      exact ht (hT p (Or.inr h))
    have hder : mvfderiv (𝓡 4) (ψ * τ) p = mvfderiv (𝓡 4) ψ p := by
      rw [mvfderiv_mul ((hψ p).mdifferentiableAt (by simp))
        ((hτ p).mdifferentiableAt (by simp)), hd, hp, smul_zero, zero_add, one_smul]
    unfold j nativeRelativeDerivativeDensity
    rw [native_differential_wedge_apply, native_differential_wedge_apply, hder]
  change Integrable (j (ψ * τ)) S.measure at hint
  change ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A =
    -(∫ p, j (ψ * τ) p ∂S.measure) at hmass
  rw [he] at hint hmass
  refine ⟨hκ,hA,he,hint,hmass,hz ψ,?_⟩
  intro W hW
  have hoff (p : P) (hp : p ∉ W) : j ψ p = 0 := hz ψ p (Or.inl (hW p hp))
  refine ⟨hoff,hint.integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  exact hmass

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
      let T := originalGlobalNativeRelativeThreeForm S.bundle A B
      (∀ p : P, ASDConfiguration.kappaDensity S.bundle S.metricData.metric B p = 0) →
      ∀ ψ τ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ →
      HasCompactSupport (ψ * τ) →
      (∀ p, ψ p ≠ 1 → κ p = 0) →
      (∀ p, τ p ≠ 1 → κ p = 0) →
      (∀ p, τ p ≠ 1 ∨ mvfderiv (𝓡 4) τ p ≠ 0 → T p = 0) →
      HasCompactSupport κ ∧
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
      j (ψ * τ) = j ψ ∧ Integrable (j ψ) S.measure ∧
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A =
        -(∫ p, j ψ p ∂S.measure) ∧
      (∀ p, mvfderiv (𝓡 4) ψ p = 0 ∨ T p = 0 → j ψ p = 0) ∧
      ∀ W : Set P, (∀ p ∉ W, mvfderiv (𝓡 4) ψ p = 0) →
        (∀ p ∉ W, j ψ p = 0) ∧ IntegrableOn (j ψ) W S.measure ∧
        ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A =
          -(∫ p in W, j ψ p ∂S.measure) := the_normal_cutoff_reads_the_full_kappa_on_its_transition.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNormalCutoffReadsTheFullKappaOnItsTransition

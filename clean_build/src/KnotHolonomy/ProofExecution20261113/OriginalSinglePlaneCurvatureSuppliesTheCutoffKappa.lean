import KnotHolonomy.ProofExecution20261113.OriginalSinglePlaneCurvatureKillsTheActualKappaDensity
import KnotHolonomy.ProofExecution20261113.OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter
import KnotHolonomy.ProofExecution20261113.OriginalNormalCutoffReadsTheFullKappaOnItsTransition

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped Topology ContDiff MeasureTheory ENNReal Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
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
open KnotHolonomy.ProofExecution20261113.OriginalNormalCutoffReadsTheFullKappaOnItsTransition
open KnotHolonomy.ProofExecution20261113.OriginalSinglePlaneCurvatureKillsTheActualKappaDensity
open KnotHolonomy.ProofExecution20261113.OriginalGlobalNativeRelativeThreeFormReadsItsAbelianCenter

namespace KnotHolonomy.ProofExecution20261113.OriginalSinglePlaneCurvatureSuppliesTheCutoffKappa

universe u

theorem the_single_plane_curvature_supplies_the_cutoff_kappa :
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
      let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
        ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
      let line := fun p : P =>
        let J := originalRelativeActualCenterTangentEquiv S.bundle p
        let x := originalRelativeNativeChartCenter p
        let A₀ := originalNativeMatrixColumn S.bundle A p
        let B₀ := originalNativeMatrixColumn S.bundle B p
        ∃ H : RankMatrix, ∀ u : TangentSpace (𝓡 4) p, ∃ c : ℝ,
          (∑ l : Fin 4, (J.symm u) l • (A₀ l x - B₀ l x)) = c • H
      (∀ p : P, FB p = 0) →
      ∀ ψ τ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ →
      HasCompactSupport (ψ * τ) →
      (∀ p, ψ p ≠ 1 → plane p) →
      (∀ p, τ p ≠ 1 ∨ mvfderiv (𝓡 4) τ p ≠ 0 → FA p = 0 ∧ line p) →
      (∀ p, plane p ∨ FA p = 0 → κ p = 0) ∧
      (∀ p, FA p = 0 ∧ line p → T p = 0) ∧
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
  intro K d ν omega S hGeom A B FA FB hFA hFB G P κ j T plane line hflat ψ τ hψ hτ hcompact hplane hline
  let : MeasurableSpace P := borel P
  have hA (p : P) := the_single_plane_curvature_kills_the_actual_kappa_density S A FA hFA p
  have hB (p : P) := (the_single_plane_curvature_kills_the_actual_kappa_density S B FB hFB p).2 (hflat p)
  have hκB (p : P) : ASDConfiguration.kappaDensity S.bundle S.metricData.metric B p = 0 :=
    (hB p).1.2.2
  have hκ (p : P) (hp : plane p ∨ FA p = 0) : κ p = 0 := by
    have hκA : ASDConfiguration.kappaDensity S.bundle S.metricData.metric A p = 0 := by
      rcases hp with ⟨w,hw,h⟩ | h
      · exact ((hA p).1 w hw h).2.2
      · exact ((hA p).2 h).1.2.2
    change ASDConfiguration.kappaDensity S.bundle S.metricData.metric A p -
      ASDConfiguration.kappaDensity S.bundle S.metricData.metric B p = 0
    rw [hκA,hκB,sub_zero]
  have hT (p : P) (hp : FA p = 0 ∧ line p) : T p = 0 := by
    obtain ⟨hzero,H,hH⟩ := hp
    have ha := ((hA p).2 hzero).2
    have hb := (hB p).2
    apply (the_global_native_relative_three_form_reads_its_abelian_center S A B p).2 H hH
    · intro u v
      simp only [ha,smul_zero,Finset.sum_const_zero]
    · intro u v
      simp only [hb,smul_zero,Finset.sum_const_zero]
  refine ⟨hκ,hT,?_⟩
  exact the_normal_cutoff_reads_the_full_kappa_on_its_transition S hGeom A B FA FB hFA hFB
    hκB ψ τ hψ hτ hcompact (fun p hp => hκ p (Or.inl (hplane p hp)))
    (fun p hp => hκ p (Or.inr (hline p (Or.inl hp)).1))
    (fun p hp => hT p (hline p hp))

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
      let plane := fun p : P => ∃ w : Fin 4 → TangentSpace (𝓡 4) p, LinearIndependent ℝ w ∧
        ∀ i j, i < j → ¬(i = 0 ∧ j = 1) → FA p ![w i,w j] = 0
      let line := fun p : P =>
        let J := originalRelativeActualCenterTangentEquiv S.bundle p
        let x := originalRelativeNativeChartCenter p
        let A₀ := originalNativeMatrixColumn S.bundle A p
        let B₀ := originalNativeMatrixColumn S.bundle B p
        ∃ H : RankMatrix, ∀ u : TangentSpace (𝓡 4) p, ∃ c : ℝ,
          (∑ l : Fin 4, (J.symm u) l • (A₀ l x - B₀ l x)) = c • H
      (∀ p : P, FB p = 0) →
      ∀ ψ τ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ →
      HasCompactSupport (ψ * τ) →
      (∀ p, ψ p ≠ 1 → plane p) →
      (∀ p, τ p ≠ 1 ∨ mvfderiv (𝓡 4) τ p ≠ 0 → FA p = 0 ∧ line p) →
      (∀ p, plane p ∨ FA p = 0 → κ p = 0) ∧
      (∀ p, FA p = 0 ∧ line p → T p = 0) ∧
      HasCompactSupport κ ∧
      ASDConfiguration.KappaIntegrable S.bundle S.metricData.metric S.measure A ∧
      j (ψ * τ) = j ψ ∧ Integrable (j ψ) S.measure ∧
      ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A =
        -(∫ p, j ψ p ∂S.measure) ∧
      (∀ p, mvfderiv (𝓡 4) ψ p = 0 ∨ T p = 0 → j ψ p = 0) ∧
      ∀ W : Set P, (∀ p ∉ W, mvfderiv (𝓡 4) ψ p = 0) →
        (∀ p ∉ W, j ψ p = 0) ∧ IntegrableOn (j ψ) W S.measure ∧
        ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A =
          -(∫ p in W, j ψ p ∂S.measure) := the_single_plane_curvature_supplies_the_cutoff_kappa.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSinglePlaneCurvatureSuppliesTheCutoffKappa

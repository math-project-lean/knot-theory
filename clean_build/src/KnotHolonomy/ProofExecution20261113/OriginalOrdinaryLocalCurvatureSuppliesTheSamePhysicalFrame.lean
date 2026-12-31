import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryOpenWindowsKeepExactEnergyAndZeroPositiveRows
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalRowsKeepOneActualFrameForTheEntireSequence
import KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 28000000
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryOrientationReadsEveryPositivePhysicalProjection
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartsKeepExactLocalEnergyAndPhysicalComponentBounds
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameRecoversItsActualReferenceOneForm
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakCoefficientsAreTheActualAffineRows
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakPartialRowsReadTheSameNativeCurvature

open OriginalOrdinaryOpenWindowsKeepExactEnergyAndZeroPositiveRows
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryLocalCurvatureSuppliesTheSamePhysicalFrame

universe u

open private commonReferenceWithAllRepresentatives from
  KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalRowsKeepOneActualFrameForTheEntireSequence

theorem the_local_curvature_and_zero_self_dual_readings_supply_the_same_completed_ordinary_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ hG : S.GeometryConditions,
    ∀ Ω : Set (ASDGeometry.Complement G), IsOpen Ω →
    ∀ a : ASDGeometry.Complement G, a ∈ Ω →
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 S.measure) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂S.measure) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, q ∈ Ω → readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q = 0) →
        let e := S4StereographicMetric.basis
        let b := ASDDomains.coefficientBasis
        let c := χ a
        ∃ (R sgn₀ : ℝ) (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
          (r : Fin 4 → Model 4 → V)
          (h : ℕ → ASDAdjoint.CovariantTensor E 1) (k : ℕ → ASDAdjoint.CovariantTensor E 2)
          (Fref : ℕ → ASDClosedGraph.TwoForm E),
          let K := Metric.closedBall c R
          let O := Metric.ball c R
          let A := fun n (j : Fin 4) (z : Model 4) =>
            r j z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b (h n) a ![j] l z • b l
          let D := fun n (i j : Fin 4) (z : Model 4) =>
            fderiv ℝ (r j) z (e i) +
              ∑ l, CovariantWeakSobolev.weakPartialCoefficient V S.metricData.metric S.nativeAdjoint.val b
                (h n) (k n) a i ![j] l z • b l
          let raw := fun n => nativeObservedEnergyDensity g (A n) (D n)
          0 < R ∧ K ⊆ U ∧ MapsTo χ.symm K Ω ∧ (sgn₀ = 1 ∨ sgn₀ = -1) ∧
          Measurable g ∧ (∀ z, (g z).PosDef) ∧
          (∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) χ.target) ∧
          (∀ z ∈ χ.target, g z = ASDGeometry.chartMetricGram G S.metricData.metric a z) ∧
          (∀ i, ContDiffOn ℝ ∞ (r i) U) ∧
          (∀ z ∈ U, ∀ i (m l : Fin ASDDomains.coefficientDimension),
            b.repr (originalModelCommutatorBilinear (r i z) (b l)) m =
              CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i m l z) ∧
          (∀ n, ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
             S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) (h n) ∧
            CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val b
              (h n) (k n) ∧
            ASDClosedGraph.CurvatureRepresents E S.reference.val.val (Fref n) ∧
            ASDClosedGraph.WeakCurvatureIdentity E S.measure (h n) (k n) (Fref n) (F n)) ∧
          SameFullPhysicalInput S x F hG (.inl a) R sgn₀ g A D ∧
          SameOriginalChartRows S x (.inl a) R A ∧
          (∀ n, OriginalNativeAffineWeakRows K O (A n) (D n)) ∧
          (∀ n i, MemLp (A n i) 4 ((volume : Measure (Model 4)).restrict K)) ∧
          (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K, ∀ i j,
            curvatureRow (fun i => A n i z) (fun i j => D n i j z) i j =
              T.continuousLinearMapAt ℝ (χ.symm z)
                (F n (χ.symm z) ![chartFrame a z i, chartFrame a z j])) ∧
          (∀ n, IntegrableOn (raw n) K (volume : Measure (Model 4))) ∧
          (∀ n, (∫ z in K, raw n z) ≤ E₀) ∧
          (∀ n (W : Set (Model 4)), MeasurableSet W → W ⊆ K →
            (∫ z in W, raw n z) = (∫ q in χ.source ∩ χ ⁻¹' W, ‖f n q‖ ^ 2 / 2 ∂S.measure)) ∧
          (∀ L : E4 ≃L[ℝ] E4,
            let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
            let h := fun x : E4 => Pᵀ * (g (L x) * P)
            0 < sgn₀ * P.det → P.det = LinearMap.det L.toLinearEquiv.toLinearMap → h (L.symm c) = 1 →
            ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E4).restrict K,
              let F := curvatureRow (fun i => A n i x) (fun i j => D n i j x)
              let FL := fun (i j : Fin 4) => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b
              ∀ l : Fin 6, ‖positiveProjectedPair (Pᵀ * (g x * P)) (nativePairRead FL) l‖ ≤ 0) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG Ω hΩ a ha χ T U x F f E₀ _hE _hsmall hF hf hmass hself e b c
  obtain ⟨R, σ, g, hR, hKU, hKΩ, hσ, hgm, hgp, hgs, hg, windows⟩ :=
    the_same_open_ordinary_window_reads_the_exact_local_mass_and_vanishing_positive_components
      S hG Ω hΩ a ha F f E₀ hf hmass hself
  obtain ⟨r, h, k, Fref, hr, hconn, reps, rows, four, pair⟩ :=
    commonReferenceWithAllRepresentatives S hG a x F hF
      (Metric.closedBall c R) (Metric.ball c R) (isCompact_closedBall _ _) hKU
      Metric.isOpen_ball Metric.ball_subset_closedBall
  refine ⟨R, σ, g, r, h, k, Fref, ?_⟩
  intro K O A D raw
  refine ⟨hR, hKU, hKΩ, hσ, hgm, hgp, hgs, hg, hr, hconn, reps, ?_, ?_,
    rows, four, pair, windows A D pair⟩
  · refine ⟨R, σ, g, r, h, k, Fref, ?_⟩
    intro K' O' A' D'
    exact ⟨hR, hKU, hσ, hgm, hgp, hgs, hg, hr, hconn, reps, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨hR, hKU, r, h, fun n => (reps n).1, hr, ?_, rfl⟩
    intro z hz j m' l
    exact hconn z hz j m' l

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryLocalCurvatureSuppliesTheSamePhysicalFrame

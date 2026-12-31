import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryAndAxisGaugesFitAllTheActualPrescribedNeighborhoods
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace traceNormal metricDelta)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd matrixRead)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalDilationCurvatureHasItsActualCriticalSlots (Curvature)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalWeakCurvatureKeepsItsActualWeightedEnergy (actualWeakBallCurvatureEnergy)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)

open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (fieldColor derivativeColor)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 36000000
open OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 38000000
open OriginalOrdinaryAndAxisGaugesFitAllTheActualPrescribedNeighborhoods OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
def KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint.SameFullPhysicalInput.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R₀ s₀ : ℝ) (g₀ : MetricField) (A₀ : ℕ → Fin 4 → Model 4 → V)
    (D₀ : ℕ → Fin 4 → Fin 4 → Model 4 → V) : Prop :=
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
    Sum.elim
      (fun a : ASDGeometry.Complement G =>
        let χ := extChartAt (𝓡 4) a
        let T := trivializationAt V (ASDAdjoint.Fiber E) a
        let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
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
          0 < R ∧ K ⊆ U ∧ (sgn₀ = 1 ∨ sgn₀ = -1) ∧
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
          R₀ = R ∧ s₀ = sgn₀ ∧ g₀ = g ∧ A₀ = A ∧ D₀ = D)
      (fun s : Completion.Surface disk =>
        let e := S4StereographicMetric.basis
        let C := S.atlas.charts s
        let c := C.chart.chart.symm (Completion.surfaceMap disk s)
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
        let gram := CovariantSobolev.metricGram gC
        ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧ ASDGeometry.normalProjection c = 0 ∧
          Metric.closedBall c R ⊆ U ∧
          let K₀ := Metric.closedBall c (R / 2)
          let O := Metric.ball c (R / 2)
          ∃ (sgn₀ : ℝ) (A : ℕ → Fin 4 → Model 4 → V) (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
          (sgn₀ = 1 ∨ sgn₀ = -1) ∧
          (∀ n : ℕ,
            ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
              (Fref : ASDClosedGraph.TwoForm E)
              (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
              (L : (V →L[ℝ] V) →L[ℝ] V),
              let Γ := originalCoverChristoffelLinear gC
              let r := fun i z => L (BC z (e i))
              let h := originalActualOffAxisCoverTensor E J C 1 a
              let k := originalActualOffAxisCoverTensor E J C 2 da
              let Ar : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i]
              let Dr : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
                fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
                  ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l]
              ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
                S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) a ∧
              CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val
                ASDDomains.coefficientBasis a da ∧
              ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
              ASDClosedGraph.WeakCurvatureIdentity E S.measure a da Fref (F n) ∧
              ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint BC ∧
              Function.LeftInverse L originalModelCommutatorBilinear ∧
              (∀ i z, z ∈ Metric.ball c R → originalModelCommutatorBilinear (r i z) = BC z (e i)) ∧
              A n = Ar ∧ D n = Dr) ∧
          R₀ = R / 2 ∧ s₀ = sgn₀ ∧ g₀ = gram ∧ A₀ = A ∧ D₀ = D) i

namespace KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint

universe u

private theorem ordinary_full_window :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∀ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ),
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
    ∀ (hG : S.GeometryConditions) (x : ℕ → S.Configuration)
      (F : ℕ → ASDClosedGraph.TwoForm E),
      ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
        let e := S4StereographicMetric.basis
        let b := ASDDomains.coefficientBasis
        let c := χ a
        (∃ (R sgn₀ : ℝ) (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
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
          0 < R ∧ K ⊆ U ∧ (sgn₀ = 1 ∨ sgn₀ = -1) ∧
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
          SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec 1 0 sgn₀ c K O g A D) →
        ∃ (R sgn₀ : ℝ) (g : MetricField)
          (A : ℕ → Fin 4 → Model 4 → V) (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
          SameFullPhysicalInput S x F hG (.inl a) R sgn₀ g A D ∧
          SameOriginalChartRows S x (.inl a) R A ∧
          0 < R ∧ Metric.closedBall c R ⊆ U ∧
          (∀ s' : Completion.Surface disk,
            ((.inl a) : ASDGeometry.Complement G ⊕ Completion.Surface disk) = .inr s' →
              ASDGeometry.normalProjection c = 0) ∧
          SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
            1 0 sgn₀ c (Metric.closedBall c R) (Metric.ball c R) g A D := by
  intro m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG x F a χ T U e b c frameWitnesses
  refine Exists.elim frameWitnesses (fun R frameTail0 => ?_)
  refine Exists.elim frameTail0 (fun sgn₀ frameTail1 => ?_)
  refine Exists.elim frameTail1 (fun g frameTail2 => ?_)
  refine Exists.elim frameTail2 (fun r frameTail3 => ?_)
  refine Exists.elim frameTail3 (fun h frameTail4 => ?_)
  refine Exists.elim frameTail4 (fun k frameTail5 => ?_)
  refine Exists.elim frameTail5 (fun Fref ordinary => ?_)
  let A := fun n (j : Fin 4) (z : Model 4) =>
    r j z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b (h n) a ![j] l z • b l
  let D := fun n (i j : Fin 4) (z : Model 4) =>
    fderiv ℝ (r j) z (e i) +
      ∑ l, CovariantWeakSobolev.weakPartialCoefficient V S.metricData.metric S.nativeAdjoint.val b
        (h n) (k n) a i ![j] l z • b l
  have metric := ordinary.2.2.2
  have reference := metric.2.2.2.2
  have realization := reference.2.2
  refine ⟨R, sgn₀, g, A, D, ?_, ?_, ordinary.1, ordinary.2.1, ?_, ?_⟩
  · refine ⟨R, sgn₀, g, r, h, k, Fref, ?_⟩
    intro K O A' D'
    refine ⟨ordinary.1, ordinary.2.1, ordinary.2.2.1,
      metric.1, metric.2.1, metric.2.2.1, metric.2.2.2.1,
      reference.1, reference.2.1, realization.1, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨ordinary.1, ordinary.2.1, r, h, ?_, reference.1, ?_, rfl⟩
    · intro n
      exact (realization.1 n).1
    · intro z hz j m' l
      exact reference.2.1 z hz j m' l
  · intro s' heq
    cases heq
  · set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact realization.2

private theorem centered_full_window :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∀ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ),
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
    ∀ (hG : S.GeometryConditions) (x : ℕ → S.Configuration)
      (F : ℕ → ASDClosedGraph.TwoForm E),
      ∀ s : Completion.Surface disk,
        let e := S4StereographicMetric.basis
        let C := S.atlas.charts s
        let c := C.chart.chart.symm (Completion.surfaceMap disk s)
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let gC := actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)
        let gram := CovariantSobolev.metricGram gC
        (∃ R : ℝ, 0 < R ∧ R < Real.pi ∧ ASDGeometry.normalProjection c = 0 ∧
          Metric.closedBall c R ⊆ U ∧
          let K₀ := Metric.closedBall c (R / 2)
          let O := Metric.ball c (R / 2)
          ∃ (sgn₀ : ℝ) (A : ℕ → Fin 4 → Model 4 → V) (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
          (sgn₀ = 1 ∨ sgn₀ = -1) ∧
          (∀ n : ℕ,
            ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
              (Fref : ASDClosedGraph.TwoForm E)
              (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
              (L : (V →L[ℝ] V) →L[ℝ] V),
              let Γ := originalCoverChristoffelLinear gC
              let r := fun i z => L (BC z (e i))
              let h := originalActualOffAxisCoverTensor E J C 1 a
              let k := originalActualOffAxisCoverTensor E J C 2 da
              let Ar : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i]
              let Dr : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
                fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
                  ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l]
              ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
                S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) a ∧
              CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val
                ASDDomains.coefficientBasis a da ∧
              ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
              ASDClosedGraph.WeakCurvatureIdentity E S.measure a da Fref (F n) ∧
              ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint BC ∧
              Function.LeftInverse L originalModelCommutatorBilinear ∧
              (∀ i z, z ∈ Metric.ball c R → originalModelCommutatorBilinear (r i z) = BC z (e i)) ∧
              A n = Ar ∧ D n = Dr) ∧
          SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ν C.ell sgn₀ c K₀ O gram A D) →
        ∃ (R sgn₀ : ℝ) (g : MetricField)
          (A : ℕ → Fin 4 → Model 4 → V) (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
          SameFullPhysicalInput S x F hG (.inr s) R sgn₀ g A D ∧
          SameOriginalChartRows S x (.inr s) R A ∧
          0 < R ∧ Metric.closedBall c R ⊆ U ∧
          (∀ s' : Completion.Surface disk,
            ((.inr s) : ASDGeometry.Complement G ⊕ Completion.Surface disk) = .inr s' →
              ASDGeometry.normalProjection c = 0) ∧
          SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
            ν C.ell sgn₀ c (Metric.closedBall c R) (Metric.ball c R) g A D := by
  intro m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG x F s e C c U gC gram axisWitnesses
  refine Exists.elim axisWitnesses (fun R radius => ?_)
  have coverWitnesses := radius.2.2.2.2
  refine Exists.elim coverWitnesses (fun sgn₀ axisTail0 => ?_)
  refine Exists.elim axisTail0 (fun A axisTail1 => ?_)
  refine Exists.elim axisTail1 (fun D cover => ?_)
  have hR : 0 < R := radius.1
  have halfPos : 0 < R / 2 := half_pos hR
  have halfLe : R / 2 ≤ R := half_le_self hR.le
  have closedValid : Metric.closedBall c (R / 2) ⊆ U :=
    (Metric.closedBall_subset_closedBall halfLe).trans radius.2.2.2.1
  have openValid : Metric.ball c (R / 2) ⊆ Metric.ball c R :=
    Metric.ball_subset_ball halfLe
  refine ⟨R / 2, sgn₀, gram, A, D, ?_, ?_, halfPos, closedValid, ?_, ?_⟩
  · refine ⟨R, radius.1, radius.2.1, radius.2.2.1, radius.2.2.2.1, ?_⟩
    exact ⟨sgn₀, A, D, cover.1, cover.2.1, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨halfPos, radius.2.2.1, closedValid, ?_⟩
    intro n
    refine Exists.elim (cover.2.1 n) (fun a ha => ?_)
    refine Exists.elim ha (fun da hda => ?_)
    refine Exists.elim hda (fun Fref href => ?_)
    refine Exists.elim href (fun BC hbc => ?_)
    refine Exists.elim hbc (fun L jets => ?_)
    have connection := jets.2.2.2.2
    have rows := connection.2.2.2
    refine ⟨a, BC, L, jets.1, connection.1, connection.2.1, ?_, ?_⟩
    · intro j z hz
      exact connection.2.2.1 j z (openValid hz)
    · exact rows.1
  · intro s' _
    exact radius.2.2.1
  · exact cover.2.2

private theorem choose_physical_family {ι : Type*}
    (Φ : ι → ℝ → ℝ → MetricField → (ℕ → Fin 4 → Model 4 → V) →
      (ℕ → Fin 4 → Fin 4 → Model 4 → V) → Prop)
    (localData : ∀ i, ∃ R s g A D, Φ i R s g A D) :
    ∃ (R s : ι → ℝ) (g : ι → MetricField) (A : ι → ℕ → Fin 4 → Model 4 → V)
      (D : ι → ℕ → Fin 4 → Fin 4 → Model 4 → V),
      ∀ i, Φ i (R i) (s i) (g i) (A i) (D i) := by
  let R := fun i => Classical.choose (localData i)
  have signed := fun i => Classical.choose_spec (localData i)
  let s := fun i => Classical.choose (signed i)
  have fields := fun i => Classical.choose_spec (signed i)
  let g := fun i => Classical.choose (fields i)
  have rows := fun i => Classical.choose_spec (fields i)
  let A := fun i => Classical.choose (rows i)
  have jets := fun i => Classical.choose_spec (rows i)
  let D := fun i => Classical.choose (jets i)
  exact ⟨R, s, g, A, D, fun i => Classical.choose_spec (jets i)⟩

theorem the_original_weak_curvature_and_both_physical_row_and_jet_formulas_supply_one_family_of_arbitrary_windows :
  (
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < δ ∧ 0 < C₀ ∧ 0 < E₁ ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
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
    ∀ (hG : S.GeometryConditions), 0 < ν →
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 S.measure) (M E₀ : ℝ),
        0 ≤ M → 0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q‖ ≤ M) →
      let P := ASDGeometry.Complement G
      let I := P ⊕ Completion.Surface disk
      let C := fun s => S.atlas.charts s
      let χ := fun a : P => extChartAt (𝓡 4) a
      let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
      let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
        (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
      let valid := fun i : I => Sum.elim
        (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet))
        (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
      let ord := fun i : I => Sum.elim (fun _ => 1) (fun _ => ν) i
      let ell := fun i : I => Sum.elim (fun _ => 0) (fun s => (C s).ell) i
      ∃ (R sgn₀ : I → ℝ) (g : I → MetricField)
        (A : I → ℕ → Fin 4 → Model 4 → V) (D : I → ℕ → Fin 4 → Fin 4 → Model 4 → V),
      let K := fun i => Metric.closedBall (ctr i) (R i)
      let U := fun i => Metric.ball (ctr i) (R i)
      ∀ i,
        SameFullPhysicalInput S x F hG i (R i) (sgn₀ i) (g i) (A i) (D i) ∧
        SameOriginalChartRows S x i (R i) (A i) ∧
        0 < R i ∧ K i ⊆ valid i ∧ (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) ∧
        SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
          (ord i) (ell i) (sgn₀ i) (ctr i) (K i) (U i) (g i) (A i) (D i)
  ) := by
  intro m basisColor
  have witnesses :=
    both_ordinary_and_centered_charts_admit_arbitrarily_small_physical_cores_for_the_same_full_sequence.{u}
      m basisColor
  refine Exists.elim witnesses (fun X remaining0 => ?_)
  refine Exists.elim remaining0 (fun tr remaining1 => ?_)
  refine Exists.elim remaining1 (fun δ remaining2 => ?_)
  refine Exists.elim remaining2 (fun C₀ remaining3 => ?_)
  refine Exists.elim remaining3 (fun E₁ remaining4 => ?_)
  refine Exists.elim remaining4 (fun Q remaining5 => ?_)
  refine Exists.elim remaining5 (fun C₃ remaining6 => ?_)
  refine Exists.elim remaining6 (fun C₆ remaining7 => ?_)
  refine Exists.elim remaining7 (fun C_sec data => ?_)
  have constants := data.2.2.2
  have bounds := constants.2.2.2.2
  refine ⟨X, tr, δ, C₀, E₁, Q, C₃, C₆, C_sec,
    data.1, data.2.1, data.2.2.1, constants.1, constants.2.1, constants.2.2.1,
    constants.2.2.2.1, bounds.1, bounds.2.1, bounds.2.2.1, ?_⟩
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG hν x F f M E₀ hM hE hsmall hx hf hmass hself
  have both :=
    bounds.2.2.2 (Knot := Knot) (disk := disk) (ν := ν) (omega := omega)
      S hG hν x F f M E₀ hM hE hsmall hx hf hmass hself
  intro P I C χ T ctr valid ord ell
  let Φ := fun (i : I) (R s : ℝ) (g : MetricField)
      (A : ℕ → Fin 4 → Model 4 → V) (D : ℕ → Fin 4 → Fin 4 → Model 4 → V) =>
    SameFullPhysicalInput S x F hG i R s g A D ∧
    SameOriginalChartRows S x i R A ∧
    0 < R ∧ Metric.closedBall (ctr i) R ⊆ valid i ∧
    (∀ t, i = .inr t → ASDGeometry.normalProjection (ctr i) = 0) ∧
    SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
      (ord i) (ell i) s (ctr i) (Metric.closedBall (ctr i) R)
      (Metric.ball (ctr i) R) g A D
  refine choose_physical_family Φ ?_
  intro i
  cases i with
  | inl a =>
    exact ordinary_full_window.{u} m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
      S hG x F a (both.1 a)
  | inr s =>
    exact centered_full_window.{u} m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
      S hG x F s (both.2 s)

end KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint

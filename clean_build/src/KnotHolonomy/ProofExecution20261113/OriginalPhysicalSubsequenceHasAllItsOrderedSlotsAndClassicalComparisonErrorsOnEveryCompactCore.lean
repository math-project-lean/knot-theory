import KnotHolonomy.ProofExecution20261113.OriginalWeakAnchorComparisonsReadClassicallyOnTheSamePhysicalBundle
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombSequenceHasSmallWeakIntertwiningErrorsOnAllCompactCores
import KnotHolonomy.ProofExecution20261113.OriginalCoulombChartsSupplyTheActualClassicalGaugesAndTheirCommonConnectionReference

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
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V Ball ClosedBall Sphere μ σ MetricField)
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
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives OriginalChosenPhysicalWindowsAdmitOneFurtherLimitOnEveryCountableSubcover
open scoped BoundedContinuousFunction
open scoped Classical Pointwise
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
private abbrev relativeOperatorSpace : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] relativeOperatorSpace
open OriginalWeakCurvatureYieldsOneCountableCoverWithItsActualGaugesAndAllLiftedSubcores OriginalCountablePhysicalCentersSupplyAllActualCompactTransitionsAndTheirSimultaneousCocycle
set_option maxRecDepth 26000
set_option maxHeartbeats 54000000
open OriginalOnePhysicalCoverControlsTheActualLocalSamplesAndEveryBufferedTransition OriginalCompactChartFamiliesShareFinitelyManyGenuineBufferedLifts OriginalFiniteTransitionsCompareTheActualGaugePairsInTheirOwnFrames
open OriginalFinitePhysicalChartsHaveTheSameWeakAndUniformGaugeComparisons
open OriginalActualChartPairsReadOneComparisonAndOneClassicalProductOnAllLifts
set_option maxHeartbeats 68000000
set_option maxRecDepth 32000
open OriginalCompactPhysicalPairsAdmitOneClassicalComparisonInEitherPermittedTargetLift OriginalActiveChartReadingsGiveAUniqueNormalizedComparisonAtEachAnchor
open OriginalClassicalCoverComparisonsNormalizeOnEveryActivePhysicalSubwindow OriginalCompactWeightSupportsHaveActualOrientedAnchorNeighborhoods
set_option maxHeartbeats 85000000
open OriginalSubordinateCoreWeightsDetermineTheSameNormalizedGaugeInEveryAnchor OriginalChartQuotientsActOnTheSameActualFibersInEveryPermittedWindow OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism OriginalPointwiseBundleComparisonsUseTheSameNormalizedFiberMapForEveryReading
set_option maxHeartbeats 105000000
set_option maxRecDepth 47000
open OriginalNormalizedAnchorsAreOnePointwiseComparisonOnTheActualComplexBundle OriginalSmallAnchorRowsControlTheActualPhysicalGaugeEquationInEveryDirection
set_option maxHeartbeats 105000000
open OriginalCompactAnchorComparisonsHaveTheirActualSmallWeakGaugeEquation OriginalAnchorQuotientsHaveTheirActualPointwiseSmallClassicalGaugeDefect
set_option maxHeartbeats 102000000
open OriginalWeakAnchorComparisonsReadClassicallyOnTheSamePhysicalBundle OriginalPhysicalCoulombSequenceHasSmallWeakIntertwiningErrorsOnAllCompactCores OriginalCoulombChartsSupplyTheActualClassicalGaugesAndTheirCommonConnectionReference
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
set_option maxHeartbeats 143000000
set_option maxRecDepth 58000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalSubsequenceHasAllItsOrderedSlotsAndClassicalComparisonErrorsOnEveryCompactCore

universe u

private theorem original_coefficients_on_the_open_core
    (A F : ℕ → Fin 4 → E4 → V) :
    let K₀ := Metric.closedBall (0 : E4) (1 / 4 : ℝ)
    let B₀ := Metric.ball (0 : E4) (1 / 8 : ℝ)
    (∀ n, (∀ j, ContinuousOn (F n j) K₀) ∧
      ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ j, F n j z = A n j z) →
    ∀ n, (∀ j, ContinuousOn (F n j) B₀) ∧
      ∀ᵐ z ∂(volume : Measure E4).restrict B₀, ∀ j, F n j z = A n j z := by
  intro K₀ B₀ hread n
  have hsub : B₀ ⊆ K₀ := by
    apply Metric.ball_subset_closedBall.trans
    exact Metric.closedBall_subset_closedBall (by norm_num)
  obtain ⟨hcont, heq⟩ := hread n
  constructor
  · intro j
    exact (hcont j).mono hsub
  · exact ae_restrict_of_ae_restrict_of_subset hsub heq

private theorem refined_representatives_on_the_same_core
    (U u₀ : ℕ → E4 → SU2)
    (s r s₁ r₁ : ℕ → ℕ) :
    let B₀ := Metric.ball (0 : E4) (1 / 8 : ℝ)
    let η := (volume : Measure E4).restrict B₀
    let ψ := (s ∘ r) ∘ s₁ ∘ r₁
    let u₁ := u₀ ∘ s₁ ∘ r₁
    (∀ n, (u₀ n =ᵐ[η] U (s (r n))) ∧
      ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) B₀) →
    ∀ n, (u₁ n =ᵐ[η] U (ψ n)) ∧
      ContDiffOn ℝ 1 (fun z => (u₁ n z : Matrix2)) B₀ := by
  intro B₀ η ψ u₁ hsample n
  have hread := hsample (s₁ (r₁ n))
  exact ⟨hread.1, hread.2⟩

private theorem one_chart_with_its_original_jet_and_selected_readings
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let e := S4StereographicMetric.basis
    let b := stdOrthonormalBasis ℝ V
    let Ω := Metric.ball (0 : E4) (1/2)
    let K₀ := Metric.closedBall (0 : E4) (1/4)
    let B := Metric.closedBall (0 : E4) (1/8)
    let B₀ := Metric.ball (0 : E4) (1/8)
    S.GeometryConditions → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I)
      (R : ℝ) (A : ℕ → Fin 4 → E4 → V)
      (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4)
      (s r : ℕ → ℕ) (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2)
      (a : ℕ → Fin 4 → E4 → V) (W : ℕ → Fin 4 → (↥B →ᵇ V)),
      let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
        t • ∑ k : Fin 4, (L (e j)).ofLp k • A n k (α z)
      SameOriginalChartRows S x i R A →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      (∀ n, weakMatrixSecond (vs n) ∧
        ((fun z => (vs n).1 z) =ᵐ[μ] fun z => (Us n z : Matrix2)) ∧
        (∀ᵐ z ∂μ, ∀ j, (vs n).2.1 j z =
          (Us n z : Matrix2) * matrixRead (A₀ n j z) -
            matrixRead (a n j z) * (Us n z : Matrix2))) →
      (∀ n j, ∀ᵐ z ∂(volume : Measure E4).restrict B,
        ∀ hz : z ∈ B, W n j ⟨z,hz⟩ = a (s (r n)) j z) →
      ∃ (R₀ : Fin 4 → E4 → V) (F₁ : ℕ → Fin 4 → E4 → V)
        (u₀ : ℕ → E4 → SU2),
        (∀ j, ContDiffOn ℝ ∞ (R₀ j) Ω) ∧
        (∀ n, (∀ j, ContinuousOn (F₁ n j) K₀) ∧
          (∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ j, F₁ n j z = A₀ n j z) ∧
          ∃ J₀ : List (Fin 4) → Lp (FullRead 1) 2 ((volume : Measure E4).restrict Ω),
            OrderedWeakJets Ω (S.order - 1) J₀ ∧
            ∀ᵐ z ∂(volume : Measure E4).restrict Ω, ∀ j (c : Fin Colors),
              (J₀ [] z).ofLp (![j], c) = b.repr (A₀ n j z - R₀ j z) c) ∧
        ∀ n, (u₀ n =ᵐ[(volume : Measure E4).restrict B₀] Us (s (r n))) ∧
          ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) B₀ ∧
          (∀ z, ∀ hz : z ∈ B₀, ∀ j,
            fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
              (u₀ n z : Matrix2) * matrixRead (F₁ (s (r n)) j z) -
                matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) * (u₀ n z : Matrix2)) ∧
          ∀ᵐ z ∂(volume : Measure E4).restrict B₀, ∀ j,
            fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) = (vs (s (r n))).2.1 j z := by
  intro G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I C χ ctr e b Ω K₀ B B₀
  intro hG hν x i R A L t α
  intro s r vs Us a W A₀
  intro hrows ht hα hball hjet hW
  exact every_selected_sample_has_the_same_original_continuous_coefficient_and_classical_gauge_in_its_actual_normalization
    S hG hν x i R A L t α hrows ht hα hball
    (s ∘ r) vs Us a W hjet hW

theorem the_chosen_weak_curvature_charts_have_classical_absolute_gauges_and_a_common_comparison_with_small_pointwise_defect :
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
      let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
      let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
        (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
      ∃ (R sgn₀ : I → ℝ) (g : I → MetricField)
        (A : I → ℕ → Fin 4 → Model 4 → V) (D : I → ℕ → Fin 4 → Fin 4 → Model 4 → V),
      let K := fun i => Metric.closedBall (ctr i) (R i)
      let U := fun i => Metric.ball (ctr i) (R i)
      ∃ (L : I → E4 ≃L[ℝ] E4) (t : I → ℝ) (α : I → E4 ≃ₜ E4) (ρ : I → ℝ)
        (vs : I → ℕ → GaugeSecondJet) (Us : I → ℕ → E4 → SU2) (as_ : I → ℕ → Fin 4 → X),
      let e := S4StereographicMetric.basis
      let A₀ := fun (i : I) (n : ℕ) (j : Fin 4) (x : E4) =>
        t i • ∑ k : Fin 4, (L i (e j)).ofLp k • A i n k (α i x)
      let a := fun i n j (x : E4) => (as_ i n j).val.1 x
      let B := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      (∀ i,
        SameFullPhysicalInput S x F hG i (R i) (sgn₀ i) (g i) (A i) (D i) ∧
        SameOriginalChartRows S x i (R i) (A i) ∧
        0 < R i ∧ K i ⊆ valid i ∧ (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) ∧
        SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
        (ord i) (ell i) (sgn₀ i) (ctr i) (K i) (U i) (g i) (A i) (D i)
        (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i) ∧
        0 < t i ∧ t i < 1 ∧ (∀ x, α i x = L i ((L i).symm (ctr i) + t i • x)) ∧
        α i '' ClosedBall ⊆ U i ∧
        0 < ρ i ∧ Metric.closedBall (ctr i) (ρ i) ⊆ α i '' Metric.ball 0 (1 / 8 : ℝ) ∧
        (∀ k x, α i (integerDeck (ord i) k x) = ctr i + integerDeck (ord i) k (α i x - ctr i)) ∧
        ∀ n, weakMatrixSecond (vs i n) ∧ Measurable (Us i n) ∧
          ((fun x => (vs i n).1 x) =ᵐ[μ] fun x => (Us i n x : Matrix2)) ∧
          (∀ k : ℤ, (fun x => Us i n (integerDeck (ord i) k x)) =ᵐ[μ]
            fun x => integerLift (ord i) (ell i) k * Us i n x * (integerLift (ord i) (ell i) k)⁻¹) ∧
          ∀ᵐ x ∂μ, ∀ j, (vs i n).2.1 j x = (Us i n x : Matrix2) * matrixRead (A₀ i n j x) -
            matrixRead (a i n j x) * (Us i n x : Matrix2)) ∧
      let B₀ : Set (Model 4) := Metric.ball 0 (1 / 8 : ℝ)
      let V₀ := fun i => α i ⁻¹' valid₀ i
      let q := fun i => proj i ∘ α i
      let lifts := fun i (L : Set (Completion.Ambient disk)) => V₀ i ∩ q i ⁻¹' L
      ∃ (O : I → Set (Completion.Ambient disk)) (D₀ : Set I),
        (∀ i, IsOpen (O i) ∧ base i ∈ O i ∧ IsCompact (closure (O i)) ∧
          closure (O i) ⊆ proj i '' Metric.closedBall (ctr i) (ρ i) ∧
          ∀ z ∈ valid₀ i, proj i z ∈ closure (O i) → z ∈ Metric.closedBall (ctr i) (ρ i)) ∧
        D₀.Countable ∧ (∀ x, ∃ i ∈ D₀, x ∈ O i) ∧
        (∀ K : Set (Completion.Ambient disk), IsCompact K →
          ∃ J : Finset I, (↑J : Set I) ⊆ D₀ ∧ ∀ x ∈ K, ∃ i ∈ J, x ∈ O i) ∧
        (∀ i, B₀ ⊆ V₀ i ∧ IsOpen (V₀ i) ∧ ContinuousOn (q i) (V₀ i) ∧
          ∀ L : Set (Completion.Ambient disk), IsCompact L → L ⊆ closure (O i) →
            IsCompact (lifts i L) ∧ lifts i L ⊆ B₀ ∧ q i '' lifts i L = L ∧
            ∀ j, L ⊆ closure (O j) → ∀ x ∈ lifts i L,
              ∃ y ∈ B₀, q i x = q j y) ∧
        SameAnchoredCoreWeights S D₀ α O ∧
    ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (r : ℕ → ℕ) (W : ∀ _ : ↥D₀, ℕ → Fin 4 → (↥(B) →ᵇ V))
        (p : ∀ _ : ↥D₀, Fin 4 → (↥(B) →ᵇ V))
        (R₀ : ↥D₀ → Fin 4 → E4 → V) (F₁ : ↥D₀ → ℕ → Fin 4 → E4 → V)
        (u₀ : ↥D₀ → ℕ → E4 → SU2),
        let Ω := Metric.ball (0 : E4) (1/2)
        let K₀ := Metric.closedBall (0 : E4) (1/4)
        let b := stdOrthonormalBasis ℝ V
        (∀ i : ↥D₀, (∀ j, ContDiffOn ℝ ∞ (R₀ i j) Ω) ∧
          (∀ n, (∀ j, ContinuousOn (F₁ i n j) K₀) ∧
            (∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ j, F₁ i n j z = A₀ i.val n j z) ∧
            ∃ J₀ : List (Fin 4) → Lp (FullRead 1) 2 ((volume : Measure E4).restrict Ω),
              OrderedWeakJets Ω (S.order - 1) J₀ ∧
              ∀ᵐ z ∂(volume : Measure E4).restrict Ω, ∀ j (c : Fin Colors),
                (J₀ [] z).ofLp (![j], c) = b.repr (A₀ i.val n j z - R₀ i j z) c) ∧
          ∀ n, (u₀ i n =ᵐ[(volume : Measure E4).restrict B₀] Us i.val (s (r n))) ∧
            ContDiffOn ℝ 1 (fun z => (u₀ i n z : Matrix2)) B₀ ∧
            (∀ z, ∀ hz : z ∈ B₀, ∀ j,
              fderiv ℝ (fun y => (u₀ i n y : Matrix2)) z (e j) =
                (u₀ i n z : Matrix2) * matrixRead (F₁ i (s (r n)) j z) -
                  matrixRead (W i n j ⟨z,Metric.ball_subset_closedBall hz⟩) * (u₀ i n z : Matrix2)) ∧
            ∀ᵐ z ∂(volume : Measure E4).restrict B₀, ∀ j,
              fderiv ℝ (fun y => (u₀ i n y : Matrix2)) z (e j) = (vs i.val (s (r n))).2.1 j z) ∧
        StrictMono r ∧ StrictMono (s ∘ r) ∧
        SameCompactFrameComparisons S (fun i : ↥D₀ => i.val)
          (fun i => A i.val) (fun i => L i.val) (fun i => t i.val) (fun i => α i.val)
          (fun i => a i.val) (fun i => Us i.val) (s ∘ r) (fun i => O i.val) ∧
        (∀ s₁ : ℕ → ℕ, StrictMono s₁ →
          ∃ r₁ : ℕ → ℕ, StrictMono r₁ ∧ StrictMono ((s ∘ r) ∘ s₁ ∘ r₁) ∧
            SameClassicalCoreComparisons S (fun i : ↥D₀ => i.val)
              (fun i => α i.val) (fun i => Us i.val) ((s ∘ r) ∘ s₁ ∘ r₁) (fun i => O i.val) ∧
            SameNormalizedAnchorReadings S D₀ α O Us ((s ∘ r) ∘ s₁ ∘ r₁) ∧
            SamePointwiseAnchorComparisons S D₀ α O Us ((s ∘ r) ∘ s₁ ∘ r₁) ∧
            SameWeakAnchorErrors S D₀ α O Us ((s ∘ r) ∘ s₁ ∘ r₁) A₀ ∧
            SameClassicalPhysicalErrors S D₀ α O ((s ∘ r) ∘ s₁ ∘ r₁) F₁) ∧
        (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict (B),
          ∀ hx : x ∈ B, W i n j ⟨x,hx⟩ = a i.val (s (r n)) j x) ∧
        (∀ i j, Tendsto (fun n => W i n j) atTop (𝓝 (p i j))) ∧
        (∀ i, ∃ D : ℝ, 0 ≤ D ∧
          (∀ n j (x y : ↥(B)), ‖W i n j x‖ ≤ D ∧
            ‖W i n j x - W i n j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
          ∀ j (x y : ↥(B)), ‖p i j x‖ ≤ D ∧
            ‖p i j x - p i j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
        ∀ (i : ↥D₀) (J : Set E4) (hJ : J ⊆ B),
          let X : ↥J → ↥(B) := fun x => ⟨x.1,hJ x.2⟩
          ∃ (u : ℕ → Fin 4 → (↥J →ᵇ V)) (v : Fin 4 → (↥J →ᵇ V)),
            (∀ n j x, u n j x = W i n j (X x)) ∧ (∀ j x, v j x = p i j (X x)) ∧
            (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict J,
              ∀ hx : x ∈ J, u n j ⟨x,hx⟩ = a i.val (s (r n)) j x) ∧
            (∀ j, Tendsto (fun n => u n j) atTop (𝓝 (v j))) ∧
            ∀ (t : ℕ → ℕ), StrictMono t →
              ∀ j, Tendsto (fun n => u (t n) j) atTop (𝓝 (v j))
  ) := by
  intro m basisColor
  have initial :=
    the_same_selected_original_weak_rows_have_a_common_physical_comparison_with_vanishing_weak_errors_on_every_compact_core.{u}
      m basisColor
  refine Exists.elim initial (fun X xData => ?_)
  refine Exists.elim xData (fun tr trData => ?_)
  refine Exists.elim trData (fun δ deltaData => ?_)
  refine Exists.elim deltaData (fun C₀ cData => ?_)
  refine Exists.elim cData (fun E₁ eData => ?_)
  refine Exists.elim eData (fun Q qData => ?_)
  refine Exists.elim qData (fun C₃ c3Data => ?_)
  refine Exists.elim c3Data (fun C₆ c6Data => ?_)
  refine Exists.elim c6Data (fun C_sec data => ?_)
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
  have physical :=
    bounds.2.2.2 (Knot := Knot) (disk := disk) (ν := ν) (omega := omega)
      S hG hν x F f M E₀ hM hE hsmall hx hf hmass hself
  intro P I C χ T ctr valid ord ell base valid₀ proj
  refine Exists.elim physical (fun R radiusData => ?_)
  refine Exists.elim radiusData (fun sgn₀ signData => ?_)
  refine Exists.elim signData (fun g metricData => ?_)
  refine Exists.elim metricData (fun A rowData => ?_)
  refine Exists.elim rowData (fun D jetData => ?_)
  refine Exists.elim jetData (fun L linearData => ?_)
  refine Exists.elim linearData (fun t scaleData => ?_)
  refine Exists.elim scaleData (fun α chartData => ?_)
  refine Exists.elim chartData (fun ρ coreData => ?_)
  refine Exists.elim coreData (fun vs gaugeData => ?_)
  refine Exists.elim gaugeData (fun Us unitaryData => ?_)
  refine Exists.elim unitaryData (fun as_ selected => ?_)
  refine ⟨R, sgn₀, g, A, D, L, t, α, ρ, vs, Us, as_, selected.1, ?_⟩
  intro B₀ V₀ q lifts
  refine Exists.elim selected.2 (fun O windowData => ?_)
  refine Exists.elim windowData (fun D₀ coverData => ?_)
  have compactData := coverData.2.2.2
  have hweights := compactData.2.2.1
  have hselections := compactData.2.2.2
  refine ⟨O, D₀, coverData.1, coverData.2.1, coverData.2.2.1,
    compactData.1, compactData.2.1, hweights, ?_⟩

  -- First retain exactly the sequence and representatives selected
  -- together with the anchored partition.
  intro s hs
  refine Exists.elim (hselections s hs) (fun r representatives => ?_)
  refine Exists.elim representatives (fun W limits => ?_)
  refine Exists.elim limits (fun p rows => ?_)
  have hcompact := rows.2.2.1
  have hfurther := rows.2.2.2.1
  have htail := rows.2.2.2.2
  let e := S4StereographicMetric.basis
  let A₀ := fun (i : I) (n : ℕ) (j : Fin 4) (z : E4) =>
    t i • ∑ k : Fin 4, (L i (e j)).ofLp k • A i n k (α i z)
  let a := fun i n j (z : E4) => (as_ i n j).val.1 z
  let B := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
  have horiginal : ∀ i : I, SameOriginalChartRows S x i (R i) (A i) := by
    intro i
    exact (selected.1 i).2.1
  have hscale : ∀ i : I, 0 < t i ∧
      (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
      α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i) := by
    intro i
    have hchart := selected.1 i
    have hnormal := hchart.2.2.2.2.2.2
    exact ⟨hnormal.1, hnormal.2.2.1, hnormal.2.2.2.1⟩
  have hjet : ∀ i : I, ∀ n, weakMatrixSecond (vs i n) ∧
      ((fun z => (vs i n).1 z) =ᵐ[μ] fun z => (Us i n z : Matrix2)) ∧
      (∀ᵐ z ∂μ, ∀ j, (vs i n).2.1 j z =
        (Us i n z : Matrix2) * matrixRead (A₀ i n j z) -
          matrixRead (a i n j z) * (Us i n z : Matrix2)) := by
    intro i n
    have hchart := selected.1 i
    have hnormal := hchart.2.2.2.2.2.2
    have hradius := hnormal.2.2.2.2
    have hdeck := hradius.2.2
    have hsample := hdeck.2 n
    exact ⟨hsample.1, hsample.2.2.1, hsample.2.2.2.2⟩
  have hW : ∀ i : ↥D₀, ∀ n j, ∀ᵐ z ∂(volume : Measure E4).restrict B,
      ∀ hz : z ∈ B, W i n j ⟨z,hz⟩ = a i.val (s (r n)) j z := by
    intro i n j
    exact htail.1 i n j
  have hcharts := fun i : ↥D₀ =>
    one_chart_with_its_original_jet_and_selected_readings
      S hG hν x i.val (R i.val) (A i.val)
      (L i.val) (t i.val) (α i.val)
      s r (vs i.val) (Us i.val) (a i.val) (W i)
      (horiginal i.val) (hscale i.val).1
      (hscale i.val).2.1 (hscale i.val).2.2
      (hjet i.val) (hW i)
  choose R₀ F₁ u₀ hchosen using hcharts
  refine ⟨r, W, p, R₀, F₁, u₀, hchosen, rows.1, rows.2.1, hcompact, ?_, htail⟩
  intro s₁ hs₁
  obtain ⟨r₁, hr₁, hstrict, hread, hnormalized, hpoint, hweak⟩ :=
    hfurther s₁ hs₁
  refine ⟨r₁, hr₁, hstrict, hread, hnormalized, hpoint, hweak, ?_⟩
  let ψ := (s ∘ r) ∘ s₁ ∘ r₁
  let u₁ := fun i : ↥D₀ => u₀ i ∘ s₁ ∘ r₁
  have hF : ∀ i : ↥D₀, ∀ n, (∀ j, ContinuousOn (F₁ i n j) B₀) ∧
      ∀ᵐ z ∂(volume : Measure E4).restrict B₀, ∀ j,
        F₁ i n j z = A₀ i.val n j z := by
    intro i
    apply original_coefficients_on_the_open_core (A₀ i.val) (F₁ i)
    intro n
    have hslots := (hchosen i).2.1 n
    exact ⟨hslots.1, hslots.2.1⟩
  have hu : ∀ i : ↥D₀, ∀ n,
      (u₁ i n =ᵐ[(volume : Measure E4).restrict B₀] Us i.val (ψ n)) ∧
      ContDiffOn ℝ 1 (fun z => (u₁ i n z : Matrix2)) B₀ := by
    intro i
    apply refined_representatives_on_the_same_core (Us i.val) (u₀ i) s r s₁ r₁
    intro n
    have hsample := (hchosen i).2.2 n
    exact ⟨hsample.1, hsample.2.1⟩
  exact one_family_of_classical_special_unitary_readings_has_the_actual_pointwise_defect_and_the_same_fiber_values
    S D₀ α O Us ψ A₀ F₁ u₁ hF hu hweak

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalSubsequenceHasAllItsOrderedSlotsAndClassicalComparisonErrorsOnEveryCompactCore

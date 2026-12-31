import KnotHolonomy.ProofExecution20261113.OriginalTheSameSixStepsAndTheLocalSeriesProduceOneJointStrongEntrySubsequenceAcrossAllCharts
import KnotHolonomy.ProofExecution20261113.OriginalTheActualStrongFirstExtractionAlsoContainsTheFullInteriorIterationInItsSameChosenGauges
import KnotHolonomy.ProofExecution20261113.OriginalTheSameSixteenPhysicalEntriesInTheGivenGaugesGiveTheActualThirdOrderStrongInteriorJets
import KnotHolonomy.ProofExecution20261113.OriginalEveryRefinementOfTheAlignedPhysicalRatioExtractionRetainsTheGenuineHigherOrderImplication
import KnotHolonomy.ProofExecution20261113.OriginalTheChosenPhysicalCoresKeepBothTheirActualSelfDualGainAndAllAlignedSubsequenceReadings
import KnotHolonomy.ProofExecution20261113.OriginalSmallMetricAlignmentAndCoulombRatiosUseTheSamePhysicalSubsequence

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
open OriginalPhysicalSubsequenceHasAllItsOrderedSlotsAndClassicalComparisonErrorsOnEveryCompactCore OriginalPhysicalAnchorComparisonsAgreeOnAllLiftsOfAnOpenNeighborhood
set_option maxHeartbeats 155000000
open OriginalCompactExhaustionYieldsOneSubsequenceWithAllActualAlignedLimits
set_option maxHeartbeats 173000000
open OriginalSmallInversePhysicalCoresHaveTheSameCompactComparisonsAndVanishingWeakErrors OriginalTheActualAlignedSubsequenceHasCoulombGaugeRatiosWithClassicalLimits
open OriginalSmallMetricAlignmentAndCoulombRatiosUseTheSamePhysicalSubsequence OriginalTheActualSmallCoulombCoreHasAllStrongOrdersSuppliedByItsLiteralProjectedWords
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
set_option maxHeartbeats 285000000
set_option maxRecDepth 64300
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheStrongSignedInteriorGainReadsTheActualSelfDualCurvatureOfTheChosenPhysicalSequence OriginalEveryRefinementOfTheAlignedPhysicalRatioExtractionRetainsTheGenuineHigherOrderImplication
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open private inverse_bound_at_larger_tolerance refined_compact_readings from
  KnotHolonomy.ProofExecution20261113.OriginalEveryRefinementOfTheAlignedPhysicalRatioExtractionRetainsTheGenuineHigherOrderImplication
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (SmoothGradientOutput EndRestrictionOutput coreConnection EquationSpace)
open OriginalCompactInteriorAtomHasAUniformPhysicalPointwiseBound
open OriginalTheChosenPhysicalCoresKeepBothTheirActualSelfDualGainAndAllAlignedSubsequenceReadings OriginalTheSameCoreSubsequenceAlignsBothActualAtomActionsAndAllSignedTimedLiftsInTheSameFrame OriginalOneDiagonalOfTheTrueZeroTracesSufficesForStrongFirstJetsInAllActualPhysicalWindows
set_option maxRecDepth 88000
set_option maxHeartbeats 363000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 2900000

open OriginalTheCommonPhysicalAtlasUsesItsActualSelfDualEntriesForAllSixInteriorGains
open OriginalOneCommonRefinementOfTheActualPhysicalGaugesHasStrongFirstDerivativesOnEveryInnerWindow
open OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
set_option maxHeartbeats 525000000
set_option maxRecDepth 132000
set_option synthInstance.maxHeartbeats 3800000


open OriginalTheActualStrongFirstExtractionAlsoContainsTheFullInteriorIterationInItsSameChosenGauges OriginalTheSameSixteenPhysicalEntriesInTheGivenGaugesGiveTheActualThirdOrderStrongInteriorJets OriginalTheSameSixStepsAndTheLocalSeriesProduceOneJointStrongEntrySubsequenceAcrossAllCharts
set_option maxHeartbeats 970000000
set_option maxRecDepth 165000
set_option synthInstance.maxHeartbeats 6400000

def KnotHolonomy.ProofExecution20261113.OriginalTheActualCoverAndTheSameFourPhysicalRowsWithStrongThirdOrderConvergenceOnOneRefinement.SameActualInteriorSeriesExtraction.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (b₀ : OrthonormalBasis (Fin 3) ℝ V) : Prop :=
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
    letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    let m := 3
    let basisColor := b₀
      ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
        (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ),
        actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
        0 < δ ∧ 0 < C₀ ∧ 0 < E₁ ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
      ∀ θ : ℝ, 0 < θ →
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
      ∃ (L : I → E4 ≃L[ℝ] E4) (t : I → ℝ) (α : I → E4 ≃ₜ E4) (ρ r₀ : I → ℝ)
        (vs : I → ℕ → GaugeSecondJet) (Us : I → ℕ → E4 → SU2) (as_ : I → ℕ → Fin 4 → X),
      let e := S4StereographicMetric.basis
      let A₀ := fun (i : I) (n : ℕ) (j : Fin 4) (x : E4) =>
        t i • ∑ k : Fin 4, (L i (e j)).ofLp k • A i n k (α i x)
      let a := fun i n j (x : E4) => (as_ i n j).val.1 x
      let B := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      (∀ i,
        let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L i (e j)).ofLp a
        let h := fun z => Pᵀ * (g i (α i z) * P)
        0 < r₀ i ∧ r₀ i < 1 / 8 ∧
        Metric.closedBall (ctr i) (ρ i) ⊆ α i '' Metric.ball 0 (r₀ i / 4) ∧
        Metric.closedBall (0 : E4) (r₀ i) ⊆ Ball ∧
        Metric.closedBall (0 : E4) (r₀ i) ⊆ {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
        ContDiffOn ℝ ∞ h (Metric.ball 0 (r₀ i)) ∧ h 0 = 1 ∧
        ∀ z ∈ Metric.closedBall (0 : E4) (r₀ i), (h z).PosDef ∧
          ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) ∧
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
        (∀ i, lifts i (closure (O i)) ⊆ Metric.ball 0 (r₀ i / 4)) ∧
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
        (let Ω₀ := fun i : ↥D₀ => Metric.ball (0 : E4) (r₀ i.val)
         let raw := fun (i : ↥D₀) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
           Sum.elim
             (fun a : ASDGeometry.Complement G =>
               let χ := extChartAt (𝓡 4) a
               let T := trivializationAt V (ASDAdjoint.Fiber E) a
               T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l]))
             (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i.val
         let enc := fun F : Fin 4 → V => (WithLp.toLp 2
           (fun p : Fin 3 × Fin 4 => colorRead b₀ p.1 (F p.2)) : OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal.C)
         let Y := fun (i : ↥D₀) n z =>
           raw i (ASDClosedGraph.selfDualPart E S.metricData.metric (F (s (r n)))) (α i.val z)
         ∃ (read : ↥D₀ → (Fin 4 → V) ≃L[ℝ] OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal.C) (w : ↥D₀ → ℕ → E4 → OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal.C) (z : ↥D₀ → E4 → OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal.C),
           (∀ i F, read i F = enc F) ∧
           (∀ i n (x : ↥B), w i n x.val = enc (fun j => W i n j x)) ∧
           (∀ i (x : ↥B), z i x.val = enc (fun j => p i j x)) ∧
           (∀ i n, w i n =ᵐ[(volume : Measure E4).restrict B]
             fun x => enc (fun j => a i.val (s (r n)) j x)) ∧
           let a := fun i n x => (read i).symm (w i n x)
           let b := fun i x => (read i).symm (z i x)
           let stage := fun p : ℝ => p = 1/4 ∨ p = 7/12 ∨ p = 11/12
           let Y₁ := fun i k l n z => actualAd (u₀ i n z) (Y i n z k l)
           let finiteRows := fun (p : ℝ) (nextStep : Prop) =>
             let rowControl := fun (K : Set E4) (L : ℝ) (f : E4 → Fin 4 → V) =>
               (∀ x ∈ K, ‖f x‖ ≤ L) ∧
               (∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
               (nextStep →
                 (∀ x ∈ K, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
                 ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
             (∀ i (K : Set E4), IsCompact K → K ⊆ Ω₀ i →
               TendstoUniformlyOn (a i) (b i) Filter.atTop K ∧
               (nextStep → TendstoUniformlyOn (fun n => fderiv ℝ (a i n)) (fderiv ℝ (b i)) Filter.atTop K)) ∧
             ∀ {J : Type} (s : Finset J) (i : J → ↥D₀) (K : J → Set E4),
               (∀ j ∈ s, IsCompact (K j) ∧ K j ⊆ Ω₀ (i j)) →
               ∀ᶠ L : ℝ in Filter.atTop, 0 < L ∧ ∀ j ∈ s, ∀ D ⊆ K j,
                 (∀ n, rowControl D L (a (i j) n)) ∧ rowControl D L (b (i j))
           let control := fun (W : Set E4) (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E4 → V) =>
             (∀ x ∈ W, ‖f x‖ ≤ L) ∧
             (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
             (nextStep →
               (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
               ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
           (∀ (p : ℝ), stage p ∨ p = 1 → ∀ nextStep : Prop,
             finiteRows p nextStep → ∀ i k l,
           (∀ x ∈ Ω₀ i, ∃ (U : Set E4) (L L' : ℝ) (a b : ℕ → E4 → V),
             IsOpen U ∧ x ∈ U ∧ U ⊆ Ω₀ i ∧ 0 < L ∧ 0 < L' ∧
             (∀ n, control U p nextStep L (a n)) ∧ (∀ n, control U p nextStep L' (b n)) ∧
             (∀ n, Y₁ i k l n =ᵐ[(volume : Measure E4).restrict U] fun z => -(a n z + b n z)))) →
           let triple := fun {T₀ H₀ : Type} [NormedAddCommGroup T₀] [NormedSpace ℝ T₀]
               [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
               (L : ℝ) (W : Set T₀) (a : T₀ → H₀) =>
             let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
                 (W : Set T₀) (p : ℝ) (a : T₀ → J) =>
               (∀ x ∈ W, ‖a x‖ ≤ L) ∧
               (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
               (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
               ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
             controlled W 1 a ∧ controlled W (1/4) a ∧ controlled W (1/4) (fderiv ℝ a)
           let finalRows := ∀ i, ∀ K : Set E4, IsCompact K → K ⊆ Ω₀ i →
             ∀ᶠ L : ℝ in Filter.atTop, 0 < L ∧ ∀ D ⊆ K,
               (∀ n, triple L D (a i n)) ∧ triple L D (b i)
           let ctl := fun (U : Set E4) (L : ℝ) (g : E4 → V) =>
             (∀ x ∈ U, ‖g x‖ ≤ L) ∧
             (∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ L * dist x y ^ (1 : ℝ)) ∧
             (∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x ∧ ‖fderiv ℝ g x‖ ≤ L) ∧
             ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * dist x y ^ (1 : ℝ)
           let diff := fun (u : E4 → V) (x y h : E4) =>
             (u (x + h) - u x) - (u (y + h) - u y)
           let packet := fun (U : Set E4) (f : ℕ → E4 → V) =>
             (∃ L : ℝ, 0 < L ∧ ∀ n, ctl U L (f n)) ∧
             ∃ (u : ℕ → ℕ → E4 → V) (D₀ c : ℕ → ℝ),
               (∀ i, 0 ≤ D₀ i) ∧ Summable (fun i => ‖c i‖ * D₀ i) ∧
               (∀ n i, ctl U (D₀ i) (u n i)) ∧
               (∀ n, ∀ x ∈ U, f n x = ∑' i, c i • u n i x) ∧
           (∀ i, ∀ z ∈ U, ∀ ε : ℝ, 0 < ε →
             ∃ η : ℝ, 0 < η ∧
               ∀ n, ∀ x ∈ Metric.ball z η, ∀ y ∈ Metric.ball z η, ∀ v : E4, ‖v‖ < η →
                 ∀ᶠ h : E4 in 𝓝 0,
                   ‖diff (u n i) (x + v) (y + v) h - diff (u n i) x y h‖ ≤
                     ε * dist x y * ‖h‖)
           (finiteRows 1 True → finalRows →
             ∀ i k l, ∀ x ∈ Ω₀ i, ∃ (U : Set E4) (a b : ℕ → E4 → V),
               IsOpen U ∧ x ∈ U ∧ U ⊆ Ω₀ i ∧ packet U a ∧ packet U b ∧
               ∀ n, Y₁ i k l n =ᵐ[(volume : Measure E4).restrict U] fun z => -(a n z + b n z)) →
           ∃ σ : ℕ → ℕ, StrictMono σ ∧ StrictMono ((s ∘ r) ∘ σ) ∧
             ∀ i : ↥D₀, ∀ y ∈ Ω₀ i, ∃ d : ℝ, 0 < d ∧ Metric.closedBall y d ⊆ Ω₀ i ∧
             ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ r₂ : ℝ, 0 < r₂ → r₂ < d →
             let D₂ := Metric.ball y r₂
             let muD := (volume : Measure E4).restrict D₂
             let aa := fun n z => enc (fun j => (as_ i.val n j).val.1 z)
             let da := fun n h z => enc (fun j => (as_ i.val n j).val.2 h z)
             let ψ := ((s ∘ r) ∘ σ) ∘ τ
             ∃ (v : ℕ → Slots D₂) (q₂ : Slots D₂),
               (∀ n, OrderedWeakJets D₂ 3 (v n) ∧
                 ((fun z => v n [] z) =ᵐ[muD] aa (ψ n)) ∧
                 (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (ψ n) j)) ∧
               OrderedWeakJets D₂ 3 q₂ ∧
               (∀ᵐ z ∂muD, ∀ hz : z ∈ B, q₂ [] z = enc (fun j => p i j ⟨z,hz⟩)) ∧
               ∀ l : List (Fin 4), l.length ≤ 3 →
                 CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q₂ l))) ∧
        SameCompactFrameComparisons S (fun i : ↥D₀ => i.val)
          (fun i => A i.val) (fun i => L i.val) (fun i => t i.val) (fun i => α i.val)
          (fun i => a i.val) (fun i => Us i.val) (s ∘ r) (fun i => O i.val) ∧
        (∀ (i₀ : ↥D₀) (φ : ℕ → ℕ), StrictMono φ →
          let i := i₀.val
          let K₀ := B
          let s := (s ∘ r) ∘ φ
          let w := p i₀
          let r := r₀ i
          let L := L i
          let t := t i
          let α := α i
          let g := g i
          let A := A i
          let J := D i
          let Us := Us i
          let as_ := as_ i
          let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
          let h := fun z => Pᵀ * (g (α z) * P)
          let VA := fun n (z : E4) (i : Fin 4) => ∑ k : Fin 4, P k i • A n k (α z)
          let VJ := fun n (z : E4) (i j : Fin 4) =>
            ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)
          let ξ := fun n z p => t ^ 2 • positiveProjectedPair (h z)
            (nativePairRead (curvatureRow (VA n z) (VJ n z))) p
          let enc := fun F : Fin 4 → V => (WithLp.toLp 2
            (fun p : Fin 3 × Fin 4 => colorRead b₀ p.1 (F p.2)) : OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal.C)
          let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
            forcingRead (fun p => actualAd (Us n z) (ξ n z p)) i)
          let a := fun n z => enc (fun i => (as_ n i).val.1 z)
          let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
          ∀ (y : E4) (r₁ : ℝ), 0 < r₁ → Metric.closedBall y r₁ ⊆ Metric.ball 0 r →
          let O := Metric.ball y r₁
          let muO := (volume : Measure E4).restrict O
          ∀ (k : ℕ) (p : ℕ → Slots O),
            (∀ n, OrderedWeakJets O k (p n) ∧ ((fun z => p n [] z) =ᵐ[muO] R (s n))) →
            (∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => p n l)) →
          ∀ r₂ : ℝ, 0 < r₂ → r₂ < r₁ →
          let D := Metric.ball y r₂
          let muD := (volume : Measure E4).restrict D
          ∃ (v : ℕ → Slots D) (q : Slots D),
            (∀ n, OrderedWeakJets D (k+1) (v n) ∧
              ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
              (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
            OrderedWeakJets D (k+1) q ∧
            (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
            ∀ l : List (Fin 4), l.length ≤ k+1 →
              CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) ∧
        (∀ (i₀ : ↥D₀) (φ : ℕ → ℕ), StrictMono φ →
          let i := i₀.val
          let K₀ := B
          let s := (s ∘ r) ∘ φ
          let w := p i₀
          let r := r₀ i
          let L := L i
          let t := t i
          let α := α i
          let g := g i
          let Us := Us i
          let as_ := as_ i
          let read := fun (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
            Sum.elim
              (fun a : ASDGeometry.Complement G =>
                let χ := extChartAt (𝓡 4) a
                let T := trivializationAt V (ASDAdjoint.Fiber E) a
                T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l]))
              (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
          let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (S4StereographicMetric.basis j)).ofLp a
          let h := fun z => Pᵀ * (g (α z) * P)
          let FL := fun (Y : ASDClosedGraph.TwoForm E) z (j l : Fin 4) =>
            ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • read Y z a b
          let ξ := fun n z p =>
            t ^ 2 • nativePairRead (FL (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) (α z)) p
          let enc := fun F : Fin 4 → V => (WithLp.toLp 2
            (fun p : Fin 3 × Fin 4 => colorRead b₀ p.1 (F p.2)) : OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal.C)
          let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
            forcingRead (fun p => actualAd (Us n z) (ξ n z p)) i)
          let a := fun n z => enc (fun i => (as_ n i).val.1 z)
          let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
          ∀ (y : E4) (r₁ : ℝ), 0 < r₁ → Metric.closedBall y r₁ ⊆ Metric.ball 0 r →
          let O := Metric.ball y r₁
          let muO := (volume : Measure E4).restrict O
          ∀ (k : ℕ) (p : ℕ → Slots O),
            (∀ n, OrderedWeakJets O k (p n) ∧ ((fun z => p n [] z) =ᵐ[muO] R (s n))) →
            (∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => p n l)) →
          ∀ r₂ : ℝ, 0 < r₂ → r₂ < r₁ →
          let D := Metric.ball y r₂
          let muD := (volume : Measure E4).restrict D
          ∃ (v : ℕ → Slots D) (q : Slots D),
            (∀ n, OrderedWeakJets D (k+1) (v n) ∧
              ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
              (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
            OrderedWeakJets D (k+1) q ∧
            (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
            ∀ l : List (Fin 4), l.length ≤ k+1 →
              CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) ∧
        (∀ s₁ : ℕ → ℕ, StrictMono s₁ →
          ∃ r₁ : ℕ → ℕ, StrictMono r₁ ∧ StrictMono ((s ∘ r) ∘ s₁ ∘ r₁) ∧
            SameClassicalCoreComparisons S (fun i : ↥D₀ => i.val)
              (fun i => α i.val) (fun i => Us i.val) ((s ∘ r) ∘ s₁ ∘ r₁) (fun i => O i.val) ∧
            SameNormalizedAnchorReadings S D₀ α O Us ((s ∘ r) ∘ s₁ ∘ r₁) ∧
            SamePointwiseAnchorComparisons S D₀ α O Us ((s ∘ r) ∘ s₁ ∘ r₁) ∧
            SameWeakAnchorErrors S D₀ α O Us ((s ∘ r) ∘ s₁ ∘ r₁) A₀ ∧
            SameClassicalPhysicalErrors S D₀ α O ((s ∘ r) ∘ s₁ ∘ r₁) F₁ ∧
            SameContinuousPhysicalErrors S D₀ α O ((s ∘ r) ∘ s₁ ∘ r₁) F₁ ∧
            ∃ r₂ : ℕ → ℕ, StrictMono r₂ ∧ StrictMono (((s ∘ r) ∘ s₁ ∘ r₁) ∘ r₂) ∧
              SameAlignedPhysicalLimits S D₀ α O (((s ∘ r) ∘ s₁ ∘ r₁) ∘ r₂) F₁ ∧
              SameClassicalRatioLimits S D₀ α O (((s ∘ r) ∘ s₁ ∘ r₁) ∘ r₂) F₁ ((s₁ ∘ r₁) ∘ r₂) u₀ W p ∧
              ∃ r₃ : ℕ → ℕ, StrictMono r₃ ∧
                ∀ r₄ : ℕ → ℕ, StrictMono r₄ →
                let φ := ((s₁ ∘ r₁) ∘ r₂) ∘ r₃ ∘ r₄
                let ψ := (s ∘ r) ∘ φ
                StrictMono ψ ∧
                ∀ i₀ : ↥D₀,
                  let i := i₀.val
                  let K₀ := B
                  let w := p i₀
                  let as_ := as_ i
                  let enc := fun F : Fin 4 → V => (WithLp.toLp 2
                    (fun p : Fin 3 × Fin 4 => colorRead b₀ p.1 (F p.2)) : OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal.C)
                  let a := fun n z => enc (fun i => (as_ n i).val.1 z)
                  let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
                  ∀ (y : E4) (r₅ : ℝ), 0 < r₅ →
                    Metric.closedBall y r₅ ⊆ Metric.ball 0 (r₀ i) →
                    (∀ z ∈ Metric.ball y r₅, q i z ∈ closure (O i)) →
                  ∀ r₆ : ℝ, 0 < r₆ → r₆ < r₅ →
                  let D := Metric.ball y r₆
                  let muD := (volume : Measure E4).restrict D
                  ∃ (v : ℕ → Slots D) (q : Slots D),
                    (∀ n, OrderedWeakJets D 1 (v n) ∧
                      ((fun z => v n [] z) =ᵐ[muD] a (ψ n)) ∧
                      (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (ψ n) j)) ∧
                    OrderedWeakJets D 1 q ∧
                    (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
                    ∀ l : List (Fin 4), l.length ≤ 1 →
                      CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) ∧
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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCoverAndTheSameFourPhysicalRowsWithStrongThirdOrderConvergenceOnOneRefinement

universe u

theorem the_actual_interior_iteration_with_local_series_has_strong_third_order_convergence_in_the_same_gauges_on_one_common_refinement :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (b₀ : OrthonormalBasis (Fin 3) ℝ V),
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameActualInteriorIteration S x F b₀ →
    SameActualInteriorSeriesExtraction S x F b₀ := by
  intro Knot disk ν omega S x F b₀ hweak previous
  obtain ⟨θ₀, hθ₀, _, gain⟩ :=
    the_original_signed_coulomb_sequence_has_all_three_strong_orders_from_lipschitz_differences_of_its_sixteen_true_entries.{u} b₀
  unfold SameActualInteriorIteration at previous
  unfold SameActualInteriorSeriesExtraction
  intro G E J V hG m basisColor
  obtain ⟨X, tr, δ, C₀, E₁, Q, C₃, C₆, C_sec,
      htr, hclosed, hcomplete, hδ, hC₀, hE₁, hQ, hC₃, hC₆, hsec, extract⟩ :=
    previous hG
  refine ⟨X, tr, δ, C₀, E₁, Q, C₃, C₆, C_sec,
    htr, hclosed, hcomplete, hδ, hC₀, hE₁, hQ, hC₃, hC₆, hsec, ?_⟩

  -- Only the radii and the extraction may depend on the requested tolerance.
  intro θ hθ
  have hmin : 0 < min θ θ₀ := lt_min hθ hθ₀
  have physical := extract (min θ θ₀) hmin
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
  refine Exists.elim coreData (fun r₀ smallData => ?_)
  refine Exists.elim smallData (fun vs gaugeData => ?_)
  refine Exists.elim gaugeData (fun Us unitaryData => ?_)
  refine Exists.elim unitaryData (fun as_ allRows => ?_)
  have selected := allRows.2
  refine ⟨R, sgn₀, g, A, D, L, t, α, ρ, r₀, vs, Us, as_, ?_, selected.1, ?_⟩
  · intro i
    let P : Matrix (Fin 4) (Fin 4) ℝ :=
      fun a j => (L i (S4StereographicMetric.basis j)).ofLp a
    let h : MetricField := fun z => Pᵀ * (g i (α i z) * P)
    obtain ⟨hr, hr₈, hcore, hball, hbox, hsmooth, hzero, hinv⟩ := allRows.1 i
    exact ⟨hr, hr₈, hcore, hball, hbox, hsmooth, hzero,
      inverse_bound_at_larger_tolerance h (r₀ i) (min θ θ₀) θ (min_le_left _ _) hinv⟩
  intro B₀ V₀ q lifts
  refine Exists.elim selected.2 (fun O windowData => ?_)
  refine Exists.elim windowData (fun D₀ coverData => ?_)
  have compactData := coverData.2.2.2
  have hlifts := compactData.2.2.1
  have hweights := compactData.2.2.2.1
  have hselections := compactData.2.2.2.2
  refine ⟨O, D₀, coverData.1, coverData.2.1, coverData.2.2.1,
    compactData.1, compactData.2.1, hlifts, hweights, ?_⟩

  -- Keep all witnesses of the classical comparison. In particular, the
  -- refinement below is arbitrary and does not enter the ratio extraction.
  intro s hs
  refine Exists.elim (hselections s hs) (fun r representatives => ?_)
  refine Exists.elim representatives (fun W limits => ?_)
  refine Exists.elim limits (fun p rows => ?_)
  refine Exists.elim rows (fun R₀ referenceData => ?_)
  refine Exists.elim referenceData (fun F₁ fieldData => ?_)
  refine Exists.elim fieldData (fun u₀ chosen => ?_)
  have hchosen := chosen.1
  have hstrict := chosen.2.1
  have hcomposite := chosen.2.2.1
  have old := chosen.2.2.2.1
  have readings := chosen.2.2.2.2.2.2.2.2
  refine ⟨r, W, p, R₀, F₁, u₀, hchosen, hstrict, hcomposite, ?_, chosen.2.2.2.2⟩
  intro Ω₀ raw enc Y
  refine Exists.elim old (fun read readData => ?_)
  refine Exists.elim readData (fun w seqData => ?_)
  refine Exists.elim seqData (fun z data₀ => ?_)
  refine ⟨read, w, z, data₀.1, data₀.2.1, data₀.2.2.1, data₀.2.2.2.1, ?_⟩
  intro a b stage Y₁ finiteRows control supply triple finalRows ctl diff packet series
  let : Countable ↥D₀ := coverData.2.1.to_subtype
  have windows (i : ↥D₀) : IsOpen (Ω₀ i) ∧ Ω₀ i ⊆ B₀ :=
    ⟨Metric.isOpen_ball, Metric.ball_subset_ball (allRows.1 i.val).2.1.le⟩
  have common :=
    the_same_physical_rows_give_the_final_second_order_bounds_and_a_single_refinement_of_all_sixteen_force_entries
      Ω₀ read w z Y₁ W p windows
      (fun i n x => (data₀.2.1 i n x).trans (data₀.1 i (fun j => W i n j x)).symm)
      (fun i x => (data₀.2.2.1 i x).trans (data₀.1 i (fun j => p i j x)).symm)
      data₀.2.2.2.2 supply series
  refine Exists.elim common.2.2.2.2 (fun σ joint => ?_)
  refine ⟨σ, joint.1, hcomposite.comp joint.1, ?_⟩
  intro i y hy
  refine Exists.elim (joint.2 i y hy) (fun d localData => ?_)
  have hd := localData.1
  have hsub := localData.2.1
  have hsmall : Metric.ball y d ⊆ B₀ :=
    Metric.ball_subset_closedBall.trans (hsub.trans (windows i).2)
  have hu (n : ℕ) : u₀ i (σ n) =ᵐ[(volume : Measure E4).restrict (Metric.ball y d)]
      Us i.val (s (r (σ n))) :=
    ae_restrict_of_ae_restrict_of_subset hsmall ((hchosen i).2.2 (σ n)).1
  let P₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    fun a j => (L i.val (S4StereographicMetric.basis j)).ofLp a
  let h : MetricField := fun z => P₀ᵀ * (g i.val (α i.val z) * P₀)
  obtain ⟨hr, hr₈, _, hball, hbox, hsmooth, _, hinv⟩ := allRows.1 i.val
  have third := gain S x F hG i.val (R i.val) (sgn₀ i.val) (g i.val) (A i.val) (D i.val)
    3 b₀ X tr δ C₀ E₁ Q C₃ C₆ C_sec (ord i.val) (ell i.val)
    (L i.val) (t i.val) (α i.val) (ρ i.val) (vs i.val) (Us i.val) (as_ i.val)
    htr hweak (selected.1 i.val).1 (selected.1 i.val).2.2.2.2.2.1
    (r₀ i.val) hr hr₈ hball hbox hsmooth
    (inverse_bound_at_larger_tolerance h (r₀ i.val) (min θ θ₀) θ₀ (min_le_right _ _) hinv)
    ((s ∘ r) ∘ σ) (fun n => W i (σ n)) (p i)
    (fun n => readings.1 i (σ n))
    (fun j => (readings.2.1 i j).comp joint.1.tendsto_atTop)
    y d hd hsub (fun n => u₀ i (σ n)) hu (localData.2.2 d hd le_rfl)
  refine ⟨d, hd, hsub, ?_⟩
  intro τ hτ r₂ hr₂ hlt D₂ muD aa da ψ
  refine Exists.elim (third r₂ hr₂ hlt) (fun v limitData => ?_)
  refine Exists.elim limitData (fun q₂ jets => ?_)
  refine ⟨v ∘ τ, q₂, (fun n => jets.1 (τ n)), jets.2.1, jets.2.2.1, ?_⟩
  intro l hl
  have conv := (jets.2.2.2 l hl).2.comp hτ.tendsto_atTop
  exact ⟨conv.cauchySeq, conv⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCoverAndTheSameFourPhysicalRowsWithStrongThirdOrderConvergenceOnOneRefinement

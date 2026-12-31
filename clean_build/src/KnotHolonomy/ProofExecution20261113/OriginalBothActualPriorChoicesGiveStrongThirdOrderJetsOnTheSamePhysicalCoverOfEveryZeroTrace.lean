import KnotHolonomy.ProofExecution20261113.OriginalTheWholePhysicalZeroHasItsTwoJointForcingsAtEveryOrderOnEveryGenuineLift
import KnotHolonomy.ProofExecution20261113.OriginalTheActualCoverAndTheSameFourPhysicalRowsWithStrongThirdOrderConvergenceOnOneRefinement
import KnotHolonomy.ProofExecution20261113.OriginalTheActualStrongFirstExtractionAlsoContainsTheFullInteriorIterationInItsSameChosenGauges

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


open OriginalTheWholePhysicalZeroHasItsTwoJointForcingsAtEveryOrderOnEveryGenuineLift OriginalTheActualCoverAndTheSameFourPhysicalRowsWithStrongThirdOrderConvergenceOnOneRefinement
open scoped Classical
set_option maxRecDepth 214000
set_option synthInstance.maxSize 9600
set_option synthInstance.maxHeartbeats 10200000
set_option maxHeartbeats 1680000000
def KnotHolonomy.ProofExecution20261113.OriginalBothActualPriorChoicesGiveStrongThirdOrderJetsOnTheSamePhysicalCoverOfEveryZeroTrace.SameActualStrongThirdExtraction.{u}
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
         let enc := fun F : Fin 4 → V => (WithLp.toLp 2
           (fun p : Fin 3 × Fin 4 => colorRead b₀ p.1 (F p.2)) : OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal.C)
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

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualPriorChoicesGiveStrongThirdOrderJetsOnTheSamePhysicalCoverOfEveryZeroTrace

universe u

theorem one_choice_before_the_zeros_gives_strong_third_order_convergence_on_the_same_actual_physical_cover :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let M := Completion.Ambient disk
    ∀ (hG : S.GeometryConditions), 0 < ν → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (P₀ : FamilyAt Knot) (cut bump : Bool → ℝ → ℝ),
    (∀ s i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
      ((P₀ s).generator i).disk_density.density z = 0) →
    (∀ s, ContDiff ℝ ∞ (cut s) ∧ ContDiff ℝ ∞ (bump s) ∧
      ∀ t ≤ 1, cut s t = 0 ∧ bump s t = 0) →
    ∀ (old : ∀ e : Bool, IntrinsicGenerator (ASDGeometry.endKnot (K := Knot) e) → ℝ)
      (VP : ∀ e, SmoothGradientOutput ν (P₀ e))
      (initial : ℕ → ℕ → ℝ≥0),
      ∃ (Q : FamilyAt Knot) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
        (VQ : ∀ e, SmoothGradientOutput ν (Q e)),
      (∀ e : Bool, let P := P₀ e
        let R := Q e
        let T := T₀ e
        R.generator = P.generator ∧
        (∀ i, P.weight i ≤ R.weight i ∧ old e (R.generator i) ≤ R.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ p i, coefficient P (T p) i = coefficient R p i) ∧
        (∀ p A, seriesValue P (T p) A = seriesValue R p A) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T p) A) ∧
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := Knot) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        ∀ j, ∃ b : ℕ, ∀ i, b ≤ i → (initial i j : ℝ) ≤ R.weight i) ∧
    ∀ (_fallback : P) (Z : ℕ → Atom S) (old : ℕ → ℕ → ℝ≥0),
    ∃ further : ℕ → ℕ → ℝ≥0,
      (∀ a : ℕ, ∃ b : ℕ, ∀ i, further i b = old i a) ∧
    ∀ (value : ℕ → ℝ≥0) (B₁ : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further B₁ Ω →
    ∀ C₄ : Set M, IsCompact C₄ →
      (∀ h, ∀ a ∈ originalWholeLoopImage S (Z h), a.val ∈ C₄) →
    ∀ (fixed transition : Bool → Perturbation),
    let path := fun e t => cut e t • fixed e + bump e t • transition e
    ∀ (γ : ℝ) (ε C M₁ Lend B : Bool → ℝ) (b : Coefficients)
      (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle)
      (a : ℕ → ℕ → ActualCore S) (y : ℕ → ℕ → EquationSpace S)
      (Fc W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle)
      (b₀ : OrthonormalBasis (Fin 3) ℝ V),
      (∀ j, actualFullZeroTrace S Q VQ path γ ε C M₁ Lend B Ω b (x j) (a j) (y j) (Fc j) (W j)) →
      (∀ j, sameNativeWeakCurvature S (x j) (F j)) →
      SameActualStrongFirstExtraction S x F b₀ →
      SameActualStrongThirdExtraction S x F b₀ := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro M hG hν hnormal hflat hframes P₀ cut bump hdisk hcut old VP initial
  obtain ⟨Q, T₀, VQ, hQ, prior⟩ :=
    one_prior_choice_of_both_budgets_supplies_the_two_actual_forcings_and_the_last_packets
      S hG hν hnormal hflat hframes P₀ cut bump hdisk hcut old VP initial
  refine ⟨Q, T₀, VQ, hQ, ?_⟩
  intro fallback Z previous
  obtain ⟨further, keep, forces⟩ := prior fallback Z previous
  refine ⟨further, keep, ?_⟩
  intro value B₁ Ω htable C₄ hC₄ himage fixed transition path γ ε C₅ M₁ Lend B₅ b
    x F cores traces Fc tails b₀ hzero hweak first
  have iteration :=
    the_actual_strong_first_extraction_retains_the_same_refinements_and_supplies_all_six_interior_steps
      S x F b₀ hweak first
  have full :=
    the_actual_interior_iteration_with_local_series_has_strong_third_order_convergence_in_the_same_gauges_on_one_common_refinement
      S x F b₀ hweak iteration
  unfold SameActualInteriorSeriesExtraction at full
  unfold SameActualStrongThirdExtraction
  intro G' E' J' V hG' m basisColor
  obtain ⟨X, tr, δ, C₀, E₁, Q₄, C₃, C₆, C_sec,
      htr, hclosed, hcomplete, hδ, hC₀, hE₁, hQ₄, hC₃, hC₆, hsec, extract⟩ :=
    full hG'
  refine ⟨X, tr, δ, C₀, E₁, Q₄, C₃, C₆, C_sec,
    htr, hclosed, hcomplete, hδ, hC₀, hE₁, hQ₄, hC₃, hC₆, hsec, ?_⟩
  intro θ hθ
  have physical := extract θ hθ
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
  refine ⟨R, sgn₀, g, A, D, L, t, α, ρ, r₀, vs, Us, as_, allRows.1, selected.1, ?_⟩
  intro B₀ V₀ q lifts
  refine Exists.elim selected.2 (fun O windowData => ?_)
  refine Exists.elim windowData (fun D₀ coverData => ?_)
  have compactData := coverData.2.2.2
  have hlifts := compactData.2.2.1
  have hweights := compactData.2.2.2.1
  have hselections := compactData.2.2.2.2
  refine ⟨O, D₀, coverData.1, coverData.2.1, coverData.2.2.1,
    compactData.1, compactData.2.1, hlifts, hweights, ?_⟩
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
  refine ⟨r, W, p, R₀, F₁, u₀, hchosen, hstrict, hcomposite, ?_, chosen.2.2.2.2⟩
  intro Ω₀ enc
  obtain ⟨read, w, z, hread, hw, _, _, conditional⟩ := old
  have sub (i : ↥D₀) : Ω₀ i ⊆ B₀ :=
    Metric.ball_subset_ball (allRows.1 i.val).2.1.le
  have cover : ∀ a : M, ∃ i : ↥D₀, ∃ y ∈ Ω₀ i, q i.val y = a := by
    intro a
    obtain ⟨j, hj, ha⟩ := coverData.2.2.1 a
    have eq := (compactData.2.1 j).2.2.2 (closure (O j))
      (coverData.1 j).2.2.1 (Set.Subset.refl _)
    obtain ⟨y, hy, he⟩ := (show a ∈ q j '' lifts j (closure (O j)) from
      by rw [eq.2.2.1]; exact subset_closure ha)
    have hr := (allRows.1 j).1
    exact ⟨⟨j,hj⟩, y, Metric.ball_subset_ball (show r₀ j / 4 ≤ r₀ j by linarith)
      (hlifts j hy), he⟩
  have atlas := forces value B₁ Ω htable (fun j : ↥D₀ => j.val)
    (fun j => R j.val) (fun j => L j.val) (fun j => t j.val)
    (fun j => α j.val) (fun j => O j.val) Ω₀ (by
      intro j lift
      have rows := (selected.1 j.val).2.2.2.2.2.2
      have affine := rows.2.2.1
      refine ⟨rows.1, affine, rows.2.2.2.1, ?_, Metric.isOpen_ball, sub j, ?_,
        (compactData.2.1 j.val).1⟩
      · intro K hK hs
        have data := (compactData.2.1 j.val).2.2.2 K hK hs
        exact ⟨data.2.1, data.2.2.1⟩
      · have he : (α j.val : E4 → E4) =
            fun y => L j.val ((L j.val).symm (ctr j.val) + t j.val • y) := funext affine
        rw [he]
        have hscale := (show ContDiff ℝ ∞ (fun _ : E4 => t j.val) from contDiff_const).smul
          (show ContDiff ℝ ∞ (id : E4 → E4) from contDiff_id)
        exact (L j.val).contDiff.comp (contDiff_const.add hscale))
    C₄ hC₄ himage cover
    (fun j => (compactData.2.1 j.val).2.2.1.mono ((sub j).trans (compactData.2.1 j.val).1))
  let row := fun i n y => (read i).symm (w i n y)
  have pointwise (i : ↥D₀) (n : ℕ) (y : E4) (hy : y ∈ B₀) :
      row i n y = fun k => W i n k ⟨y, Metric.ball_subset_closedBall hy⟩ := by
    apply (read i).injective
    exact ((read i).apply_symm_apply _).trans
      ((hw i n ⟨y, Metric.ball_subset_closedBall hy⟩).trans (hread i
        (fun k => W i n k ⟨y, Metric.ball_subset_closedBall hy⟩)).symm)
  have localForces (i : ↥D₀) (y : E4) (hy : y ∈ Ω₀ i) (k l : Fin 4)
      (p' : ℝ) (hp : p' = 1/4 ∨ p' = 7/12 ∨ p' = 11/12 ∨ p' = 1)
      (step : Prop) :=
    atlas i y hy k l p' hp step x F (fun j => A j.val)
      (fun j => ⟨R j, A j, (selected.1 j).2.1⟩)
      (fun j => (selected.1 j.val).2.1)
      (fun j => ⟨sgn₀ j.val, g j.val, D j.val, (selected.1 j.val).1⟩)
      (sgn₀ i.val) (g i.val) (D i.val) 3 b₀ X tr δ C₀ E₁ Q₄ C₃ C₆ C_sec
      (ord i.val) (ell i.val) (ρ i.val) (vs i.val) (Us i.val) (as_ i.val)
      (selected.1 i.val).1 (selected.1 i.val).2.2.2.2.2.1
      fixed transition γ ε C₅ M₁ Lend B₅ b cores traces Fc tails hzero hweak
      (s ∘ r) F₁ u₀ row (by
        intro j n G₀
        have small : Ω₀ j ⊆ Metric.closedBall (0 : E4) (1/4) :=
          (sub j).trans ((Metric.ball_subset_ball (show (1/8 : ℝ) ≤ 1/4 by norm_num)).trans
            Metric.ball_subset_closedBall)
        have fields := (hchosen j).2.1 (s (r n))
        have gauge := (hchosen j).2.2 n
        refine ⟨fun d => (fields.1 d).mono small,
          ae_restrict_of_ae_restrict_of_subset small fields.2.1,
          gauge.2.1.mono (sub j), ?_⟩
        intro z hz d
        rw [pointwise j n z (sub j hz)]
        exact gauge.2.2.1 z (sub j hz) d)
  refine conditional ?_ ?_
  · intro p' hp step finite i k l y hy
    have stages : p' = 1/4 ∨ p' = 7/12 ∨ p' = 11/12 ∨ p' = 1 := by
      rcases hp with (h | h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    obtain ⟨U, c, d, f, g', ho, hu, hs, hc, hd, hf, hg, he, _⟩ :=
      localForces i y hy k l p' stages step (by
        intro j K hK hsub
        obtain ⟨c, hc, bounds⟩ := (finite.2 ({()} : Finset Unit) (fun _ => j)
          (fun _ => K) (fun _ _ => ⟨hK,hsub⟩)).exists
        exact ⟨c, hc, (bounds () (Finset.mem_singleton_self _) K (Set.Subset.refl _)).1⟩)
    exact ⟨U, c, d, f, g', ho, hu, hs, hc, hd, hf, hg, he⟩
  · intro finite finalRows i k l y hy
    obtain ⟨U, _, _, f, g', ho, hu, hs, _, _, _, _, he, packets⟩ :=
      localForces i y hy k l 1 (Or.inr (Or.inr (Or.inr rfl))) True (by
        intro j K hK hsub
        obtain ⟨c, hc, bounds⟩ := (finite.2 ({()} : Finset Unit) (fun _ => j)
          (fun _ => K) (fun _ _ => ⟨hK,hsub⟩)).exists
        exact ⟨c, hc, (bounds () (Finset.mem_singleton_self _) K (Set.Subset.refl _)).1⟩)
    have pair := packets rfl trivial (fun j K hK hsub =>
      (finalRows j K hK hsub).mono fun _ h => (h.2 K (Set.Subset.refl _)).1)
    exact ⟨U, f, g', ho, hu, hs, pair.1, pair.2, he⟩

end KnotHolonomy.ProofExecution20261113.OriginalBothActualPriorChoicesGiveStrongThirdOrderJetsOnTheSamePhysicalCoverOfEveryZeroTrace

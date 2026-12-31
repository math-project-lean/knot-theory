import KnotHolonomy.ProofExecution20261113.OriginalTheCommonPhysicalAtlasUsesItsActualSelfDualEntriesForAllSixInteriorGains
import KnotHolonomy.ProofExecution20261113.OriginalOneCommonRefinementOfTheActualPhysicalGaugesHasStrongFirstDerivativesOnEveryInnerWindow
import KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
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

def KnotHolonomy.ProofExecution20261113.OriginalTheActualStrongFirstExtractionAlsoContainsTheFullInteriorIterationInItsSameChosenGauges.SameActualInteriorIteration.{u}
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
           let Dw := fun i n => fderiv ℝ (w i n)
           let Dz := fun i => fderiv ℝ (z i)
           let stage := fun p : ℝ => p = 1/4 ∨ p = 7/12 ∨ p = 11/12
           let H := fun p => ∀ i, SameInteriorHolderLimit (Ω₀ i) p (w i) (z i)
           let J₁ := fun p => ∀ i, SameInteriorHolderLimit (Ω₀ i) p (Dw i) (Dz i)
           let first := ∀ i, (∀ n, ∀ x ∈ Ω₀ i, DifferentiableAt ℝ (w i n) x) ∧
             ∀ x ∈ Ω₀ i, DifferentiableAt ℝ (z i) x
           let entries := fun (p : ℝ) (nextStep : Prop) =>
             ∀ i k l, ∃ f : ℕ → E4 → V,
               (∀ n, f n =ᵐ[(volume : Measure E4).restrict (Ω₀ i)]
                 fun z => actualAd (u₀ i n z) (Y i n z k l)) ∧
               SameInteriorHolderBounds (Ω₀ i) p f ∧
               (nextStep → (∀ n, ∀ x ∈ Ω₀ i, DifferentiableAt ℝ (f n) x) ∧
                 SameInteriorHolderBounds (Ω₀ i) p (fun n => fderiv ℝ (f n)))
           H (1/4) ∧
           ((∀ p, stage p → H p → entries p False) →
             (∀ p, stage p → H p) ∧ first ∧ J₁ (1/4) ∧
             ((∀ p, stage p → H p → first → J₁ p → entries p True) →
               (∀ p, stage p → J₁ p) ∧
               ∀ i, (∀ n, ∀ x ∈ Ω₀ i, DifferentiableAt ℝ (Dw i n) x) ∧
                 (∀ x ∈ Ω₀ i, DifferentiableAt ℝ (Dz i) x) ∧
                 SameInteriorHolderLimit (Ω₀ i) (1/4)
                   (fun n => fderiv ℝ (Dw i n)) (fderiv ℝ (Dz i))))) ∧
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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualStrongFirstExtractionAlsoContainsTheFullInteriorIterationInItsSameChosenGauges

universe u

private theorem core_in_reference_ball (r : ℝ) (hr : r < 1/8) :
    Metric.ball (0 : E4) r ⊆ Metric.ball (0 : E4) (1/8) := by
  intro z hz
  exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans hr)

private theorem open_core_estimates
    (h : MetricField) (r θ θ₀ : ℝ) (hr : r < 1/8)
    (hsmooth : ContDiffOn ℝ ∞ h (Metric.ball 0 r))
    (hinv : ∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ min θ θ₀) :
    IsOpen (Metric.ball (0 : E4) r) ∧
    Metric.ball (0 : E4) r ⊆ Metric.ball (0 : E4) (1/8) ∧
    ContDiffOn ℝ ∞ h (Metric.ball 0 r) ∧
    (∀ z ∈ Metric.ball (0 : E4) r, (h z).PosDef) ∧
    (∀ z ∈ Metric.ball (0 : E4) r, ∀ j k : Fin 4,
      |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ₀) := by
  have bound :=
    inverse_bound_at_larger_tolerance h r (min θ θ₀) θ₀ (min_le_right _ _) hinv
  refine ⟨Metric.isOpen_ball, core_in_reference_ball r hr, hsmooth, ?_, ?_⟩
  · intro z hz
    exact (bound z (Metric.ball_subset_closedBall hz)).1
  · intro z hz
    exact (bound z (Metric.ball_subset_closedBall hz)).2

/-- Changing the gauge reading changes only the a.e. identity. In particular,
the derivative estimate continues to concern the original representative. -/
private theorem same_entry_on_core
    (Ω B₀ : Set E4) (hΩ : Ω ⊆ B₀)
    (u U : ℕ → E4 → SU2) (Y : ℕ → E4 → V)
    (heq : ∀ n, u n =ᵐ[(volume : Measure E4).restrict B₀] U n)
    (p : ℝ) (nextStep : Prop)
    (entry : ∃ f : ℕ → E4 → V,
      (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] fun z => actualAd (u n z) (Y n z)) ∧
      SameInteriorHolderBounds Ω p f ∧
      (nextStep → (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (f n) x) ∧
        SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (f n)))) :
    ∃ f : ℕ → E4 → V,
      (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] fun z => actualAd (U n z) (Y n z)) ∧
      SameInteriorHolderBounds Ω p f ∧
      (nextStep → (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (f n) x) ∧
        SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (f n))) := by
  obtain ⟨f, hf, hb, hd⟩ := entry
  refine ⟨f, ?_, hb, hd⟩
  intro n
  have hu : u n =ᵐ[(volume : Measure E4).restrict Ω] U n :=
    ae_restrict_of_ae_restrict_of_subset hΩ (heq n)
  filter_upwards [hf n, hu] with z hz huz
  exact hz.trans (congrArg (fun a => actualAd a (Y n z)) huz)

theorem the_actual_strong_first_extraction_retains_the_same_refinements_and_supplies_all_six_interior_steps :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (b₀ : OrthonormalBasis (Fin 3) ℝ V),
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameActualStrongFirstExtraction S x F b₀ →
    SameActualInteriorIteration S x F b₀ := by
  intro Knot disk ν omega S x F b₀ hweak previous
  obtain ⟨θ₀, hθ₀, gains⟩ :=
    one_threshold_before_the_actual_charts_transfers_six_gains_from_the_sixteen_self_dual_entries_in_the_same_gauges.{u}
  unfold SameActualStrongFirstExtraction at previous
  unfold SameActualInteriorIteration
  intro G E J V hG m basisColor
  obtain ⟨X, tr, δ, C₀, E₁, Q, C₃, C₆, C_sec,
      htr, hclosed, hcomplete, hδ, hC₀, hE₁, hQ, hC₃, hC₆, hsec, extract⟩ :=
    previous hG 3 b₀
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
  -- Retain the compact comparisons, both projected systems, every further
  -- refinement and all restricted readings without reselecting any witness.
  have readings := chosen.2.2.2.2.2.2.2
  refine ⟨r, W, p, R₀, F₁, u₀, hchosen, hstrict, hcomposite, ?_, chosen.2.2.2⟩
  intro Ω₀ raw enc Y
  have atlas := gains S x F hG (fun i : ULift.{u} ↥D₀ => i.down.val)
    X tr δ C₀ E₁ Q C₃ C₆ C_sec
    (fun i => ord i.down.val) (fun i => ell i.down.val)
    (fun i => R i.down.val) (fun i => sgn₀ i.down.val) (fun i => g i.down.val)
    (fun i => A i.down.val) (fun i => D i.down.val)
    (fun i => L i.down.val) (fun i => t i.down.val) (fun i => α i.down.val) (fun i => ρ i.down.val)
    (fun i => vs i.down.val) (fun i => Us i.down.val) (fun i => as_ i.down.val) b₀
    hweak (fun i => (selected.1 i.down.val).1)
    hδ.le hE₁.le hQ hC₃.le hC₆.le hsec.le htr
    (fun i => (selected.1 i.down.val).2.2.2.2.2.1)
    (s ∘ r) (fun j => W j.down) (fun j => p j.down)
    (fun j => readings.1 j.down) (fun j => readings.2.1 j.down)
    (fun j => readings.2.2.1 j.down)
  obtain ⟨read, w, z, hread, hw, hz, hae, localGains⟩ := atlas
  let up : ↥D₀ → ULift.{u} ↥D₀ := ULift.up
  refine ⟨(fun i => read (up i)), (fun i => w (up i)), (fun i => z (up i)),
    (fun i => hread (up i)), (fun i => hw (up i)),
    (fun i => hz (up i)), (fun i => hae (up i)), ?_⟩
  intro Dw Dz stage H J₁ first entries
  have iterations := localGains (fun j => Ω₀ j.down) (by
    intro j
    let i := j.down
    let P₀ : Matrix (Fin 4) (Fin 4) ℝ :=
      fun a k => (L i.val (S4StereographicMetric.basis k)).ofLp a
    let h : MetricField := fun z => P₀ᵀ * (g i.val (α i.val z) * P₀)
    have core := allRows.1 i.val
    exact open_core_estimates h (r₀ i.val) θ θ₀ core.2.1
      core.2.2.2.2.2.1 core.2.2.2.2.2.2.2)
  have transfer (q : ℝ) (nextStep : Prop) (supply : entries q nextStep)
      (i : ↥D₀) (k l : Fin 4) :=
    same_entry_on_core (Ω₀ i) B₀
      (core_in_reference_ball (r₀ i.val) (allRows.1 i.val).2.1)
      (u₀ i) (fun n => Us i.val (s (r n))) (fun n z => Y i n z k l)
      (fun n => ((hchosen i).2.2 n).1) q nextStep (supply i k l)
  refine ⟨(fun i => iterations.1 (up i)), ?_⟩
  intro supplyValues
  have gained := iterations.2 (by
    intro q hq hvalues j
    exact transfer q False (supplyValues q hq (fun i => hvalues (up i))) j.down)
  refine ⟨(fun q hq i => gained.1 q hq (up i)),
    (fun i => gained.2.1 (up i)), (fun i => gained.2.2.1 (up i)), ?_⟩
  intro supplyDerivatives
  have finished := gained.2.2.2 (by
    intro q hq hvalues hfirst hderivatives j
    exact transfer q True
      (supplyDerivatives q hq (fun i => hvalues (up i))
        (fun i => hfirst (up i)) (fun i => hderivatives (up i))) j.down)
  exact ⟨(fun q hq i => finished.1 q hq (up i)), fun i => finished.2 (up i)⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheActualStrongFirstExtractionAlsoContainsTheFullInteriorIterationInItsSameChosenGauges

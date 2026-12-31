import KnotHolonomy.ProofExecution20261113.OriginalSmallInversePhysicalCoresHaveTheSameCompactComparisonsAndVanishingWeakErrors
import KnotHolonomy.ProofExecution20261113.OriginalWeakAnchorComparisonsReadClassicallyOnTheSamePhysicalBundle
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSubsequenceHasAllItsOrderedSlotsAndClassicalComparisonErrorsOnEveryCompactCore
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalAnchorComparisonsAgreeOnAllLiftsOfAnOpenNeighborhood
import KnotHolonomy.ProofExecution20261113.OriginalCompactExhaustionYieldsOneSubsequenceWithAllActualAlignedLimits
import KnotHolonomy.ProofExecution20261113.OriginalTheActualAlignedSubsequenceHasCoulombGaugeRatiosWithClassicalLimits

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
open private original_coefficients_on_the_open_core refined_representatives_on_the_same_core
  one_chart_with_its_original_jet_and_selected_readings from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalSubsequenceHasAllItsOrderedSlotsAndClassicalComparisonErrorsOnEveryCompactCore
set_option maxHeartbeats 277000000
set_option maxRecDepth 63500
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
def KnotHolonomy.ProofExecution20261113.OriginalSmallMetricAlignmentAndCoulombRatiosUseTheSamePhysicalSubsequence.SameSmallPhysicalRatioExtraction.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) : Prop :=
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
    ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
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
            SameClassicalPhysicalErrors S D₀ α O ((s ∘ r) ∘ s₁ ∘ r₁) F₁ ∧
            SameContinuousPhysicalErrors S D₀ α O ((s ∘ r) ∘ s₁ ∘ r₁) F₁ ∧
            ∃ r₂ : ℕ → ℕ, StrictMono r₂ ∧ StrictMono (((s ∘ r) ∘ s₁ ∘ r₁) ∘ r₂) ∧
              SameAlignedPhysicalLimits S D₀ α O (((s ∘ r) ∘ s₁ ∘ r₁) ∘ r₂) F₁ ∧
              SameClassicalRatioLimits S D₀ α O (((s ∘ r) ∘ s₁ ∘ r₁) ∘ r₂) F₁ ((s₁ ∘ r₁) ∘ r₂) u₀ W p) ∧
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

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallMetricAlignmentAndCoulombRatiosUseTheSamePhysicalSubsequence

universe u

private theorem energyNonnegative :
    0 ≤ (15/16 : ℝ) * (4 * Real.pi^2) :=
  mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))

private theorem energyStrict :
    (15/16 : ℝ) * (4 * Real.pi^2) < 4 * Real.pi^2 := by
  have h : 0 < 4 * Real.pi^2 := mul_pos (by norm_num) (pow_pos Real.pi_pos _)
  exact (mul_lt_mul_of_pos_right (show (15/16 : ℝ) < 1 by norm_num) h).trans_eq
    (one_mul _)

private theorem naturalMultiplicity {ν : ℕ} (hν : 0 < (ν : ℝ)) : 0 < ν := by
  exact_mod_cast hν


-- The bound is uniform over every weak representative.  Specialize it
-- to the given F, keeping the same constant for the whole sequence.
private theorem selfDualBoundForChosenForms
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (H : ASDClosedGraph.TwoForm S.bundle),
      sameNativeWeakCurvature S (x n) H →
      ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q‖ ≤ M) →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (F n)) q‖ ≤ M := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hx hbudget
  obtain ⟨M, hM, hbound⟩ := hbudget
  exact ⟨M, hM, fun n => hbound n (F n) (hx n)⟩

-- The original coefficients and the chosen gauges have different indices.
-- The exhaustion refines both by the same final map; the two input rows
-- in the differential equation then agree by reduction of composition.
private theorem align_with_the_chosen_gauges
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (s r s₁ r₁ : ℕ → ℕ)
    (F₁ : ↥D₀ → ℕ → Fin 4 → E4 → V)
    (u₀ : ↥D₀ → ℕ → E4 → SU2)
    (W : ↥D₀ → ℕ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V))
    (p : ↥D₀ → Fin 4 → (↥(Metric.closedBall (0 : E4) (1/8)) →ᵇ V)) :
    let B₀ := Metric.ball (0 : E4) (1 / 8)
    let e := S4StereographicMetric.basis
    let ψ := (s ∘ r) ∘ s₁ ∘ r₁
    StrictMono s₁ → StrictMono r₁ → StrictMono ψ →
    (∀ i n j, ContinuousOn (F₁ i n j) B₀) →
    (∀ i j, Tendsto (fun n => W i n j) atTop (𝓝 (p i j))) →
    (∀ i n, ContDiffOn ℝ 1 (fun z => (u₀ i n z : Matrix2)) B₀ ∧
      ∀ z, ∀ hz : z ∈ B₀, ∀ j,
        fderiv ℝ (fun y => (u₀ i n y : Matrix2)) z (e j) =
          (u₀ i n z : Matrix2) * matrixRead (F₁ i (s (r n)) j z) -
          matrixRead (W i n j ⟨z,Metric.ball_subset_closedBall hz⟩) * (u₀ i n z : Matrix2)) →
    SameContinuousPhysicalErrors S D₀ α O ψ F₁ →
    ∃ r₂ : ℕ → ℕ, StrictMono r₂ ∧ StrictMono (ψ ∘ r₂) ∧
      SameAlignedPhysicalLimits S D₀ α O (ψ ∘ r₂) F₁ ∧
      SameClassicalRatioLimits S D₀ α O (ψ ∘ r₂) F₁ ((s₁ ∘ r₁) ∘ r₂) u₀ W p := by
  intro B₀ e ψ hs₁ hr₁ hstrict hF hlim heq herr
  obtain ⟨r₂, hr₂, hfinal, haligned⟩ :=
    a_single_strict_subsequence_aligns_the_actual_connections_on_every_compact_body_in_the_original_completion
      S D₀ α O ψ F₁ hstrict hF herr
  let ϕ := (s₁ ∘ r₁) ∘ r₂
  have hϕ : StrictMono ϕ := (hs₁.comp hr₁).comp hr₂
  refine ⟨r₂, hr₂, hfinal, haligned, ?_⟩
  refine on_every_actual_physical_core_the_same_aligned_sequence_has_all_its_actual_coulomb_ratio_limits
    S D₀ α O (ψ ∘ r₂) F₁ ϕ u₀ W p hfinal hϕ hlim ?_ haligned
  intro i n
  exact heq i (ϕ n)

theorem the_actual_weak_curvature_escape_has_small_inverse_cores_and_their_classically_converging_coulomb_ratios :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    0 < (ν : ℝ) →
    ∀ (f : ℕ → PhysicalBodyRead S),
      (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
      (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
      (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ (15/16 : ℝ) * (4 * Real.pi^2)) →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (H : ASDClosedGraph.TwoForm S.bundle),
        sameNativeWeakCurvature S (x n) H →
        ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H) q‖ ≤ M) →
      SameSmallPhysicalRatioExtraction S x F := by
  intro Knot disk ν omega S x F
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hν f hx hf hmass hbudget
  obtain ⟨M, hM, hself⟩ := selfDualBoundForChosenForms S x F hx hbudget
  unfold SameSmallPhysicalRatioExtraction
  intro G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J V
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m basisColor
  obtain ⟨X, tr, δ, C₀, E₁, Q, C₃, C₆, C_sec,
      htr, hclosed, hcomplete, hδ, hC₀, hE₁, hQ, hC₃, hC₆, hsec, extract⟩ :=
    the_same_small_inverse_cores_retain_all_anchored_classical_and_weak_comparisons_on_the_actual_subsequence.{u}
      m basisColor
  refine ⟨X, tr, δ, C₀, E₁, Q, C₃, C₆, C_sec,
    htr, hclosed, hcomplete, hδ, hC₀, hE₁, hQ, hC₃, hC₆, hsec, ?_⟩

  -- Only the radii and the extraction may depend on the requested tolerance.
  intro θ hθ
  have hnat := naturalMultiplicity hν
  have physical := extract θ hθ S hG hnat x F f M
    ((15/16 : ℝ) * (4 * Real.pi^2)) hM energyNonnegative energyStrict
    hx hf hmass hself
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
  have hweights := compactData.2.2.1
  have hselections := compactData.2.2.2
  refine ⟨O, D₀, coverData.1, coverData.2.1, coverData.2.2.1,
    compactData.1, compactData.2.1, hweights, ?_⟩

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

  -- Restrict the actual compact lift statement before choosing any subsequence.
  have hlifts : ∀ i K, IsCompact K → K ⊆ closure (O i) →
      lifts i K ⊆ B₀ ∧ q i '' lifts i K = K := by
    intro i K hK hsub
    have hlocal := (compactData.2.1 i).2.2.2 K hK hsub
    exact ⟨hlocal.2.1, hlocal.2.2.1⟩
  have hcontinuous :=
    the_same_actual_pointwise_defect_is_realized_by_one_continuous_comparison_on_a_whole_neighborhood_of_each_compact_core
      S hG x R A L t α O horiginal hscale hlifts D₀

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
      S hG hnat x i.val (R i.val) (A i.val)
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

  have hclassical :=
    one_family_of_classical_special_unitary_readings_has_the_actual_pointwise_defect_and_the_same_fiber_values
      S D₀ α O Us ψ A₀ F₁ u₁ hF hu hweak
  have herr := hcontinuous ψ F₁ hclassical
  refine ⟨hclassical, herr, ?_⟩
  refine align_with_the_chosen_gauges S D₀ α O s r s₁ r₁ F₁ u₀ W p
    hs₁ hr₁ hstrict (fun i n => (hF i n).1) htail.2.1 ?_ herr
  intro i n
  have hsample := (hchosen i).2.2 n
  exact ⟨hsample.2.1, hsample.2.2.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmallMetricAlignmentAndCoulombRatiosUseTheSamePhysicalSubsequence

import KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint
import KnotHolonomy.ProofExecution20261113.OriginalAllPhysicalCentersKeepTheSmallInverseErrorBeforeAnyCountableChoice
import KnotHolonomy.ProofExecution20261113.OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCoverControlsTheActualLocalSamplesAndEveryBufferedTransition
import KnotHolonomy.ProofExecution20261113.OriginalCompactChartFamiliesShareFinitelyManyGenuineBufferedLifts
import KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalChartsHaveTheSameWeakAndUniformGaugeComparisons
import KnotHolonomy.ProofExecution20261113.OriginalOrbifoldPartitionWeightsAreSmoothAndHaveZeroTotalDerivativeInEachActualCore
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeComparisonsComeWithOneSubordinateFamilyOfNormalizedWeights
import KnotHolonomy.ProofExecution20261113.OriginalCompactWeightSupportsHaveActualOrientedAnchorNeighborhoods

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
open OriginalSmallActualCurvatureYieldsSimultaneousWeakComparisonsOnEveryFiniteCollectionOfCores OriginalOrbifoldPartitionWeightsAreSmoothAndHaveZeroTotalDerivativeInEachActualCore
open OriginalPhysicalGaugeComparisonsComeWithOneSubordinateFamilyOfNormalizedWeights OriginalCompactWeightSupportsHaveActualOrientedAnchorNeighborhoods OriginalAllPhysicalCentersKeepTheSmallInverseErrorBeforeAnyCountableChoice
open private transitions_on_the_selected_centers from
  KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCoverControlsTheActualLocalSamplesAndEveryBufferedTransition
open private finite_buffers_for_physical_lifts from
  KnotHolonomy.ProofExecution20261113.OriginalCompactChartFamiliesShareFinitelyManyGenuineBufferedLifts
open private smooth_physical_rescaling bound_all_core_derivatives from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeComparisonsComeWithOneSubordinateFamilyOfNormalizedWeights
open private finite_anchor_cover pointwise_anchor from
  KnotHolonomy.ProofExecution20261113.OriginalCompactWeightSupportsHaveActualOrientedAnchorNeighborhoods
set_option maxHeartbeats 230000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalAtlasRetainsSmallInverseGramsInAllAnchoredCompactComparisons

universe u

private theorem normalized_core_in_chart
    (c : E4) (R : ℝ) (α : E4 ≃ₜ E4) (valid valid₀ : Set E4)
    (hα : α '' ClosedBall ⊆ Metric.ball c R)
    (hd : Metric.closedBall c R ⊆ valid) (hv : valid ⊆ valid₀) :
    α '' Metric.ball 0 (1 / 8 : ℝ) ⊆ valid₀ := by
  have inner : Metric.ball (0 : E4) (1 / 8 : ℝ) ⊆ ClosedBall :=
    Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num : (1 / 8 : ℝ) ≤ 1))
  have inside := (Set.image_mono inner).trans hα
  exact ((inside.trans Metric.ball_subset_closedBall).trans hd).trans hv

private theorem selected_windows_cover.{v,w} {I : Type v} {Y : Type w}
    [TopologicalSpace Y] (O : I → Set Y) (D : Set I)
    (ho : ∀ i, IsOpen (O i)) (hc : ∀ z, ∃ i ∈ D, z ∈ O i) :
    (∀ i : ↥D, IsOpen (O i.val)) ∧ ∀ z, ∃ i : ↥D, z ∈ O i.val := by
  refine ⟨fun i => ho i.val, ?_⟩
  intro z
  obtain ⟨i, hi, hz⟩ := hc z
  exact ⟨⟨i, hi⟩, hz⟩

private theorem paired_lifts_on_selected_windows.{v,w}
    {I : Type v} {Y : Type w} [TopologicalSpace Y]
    (B : Set E4) (q : I → E4 → Y) (O : I → Set Y) (V₀ : I → Set E4)
    (D : Set I)
    (hl : ∀ i, ∀ Z : Set Y, IsCompact Z → Z ⊆ closure (O i) →
      IsCompact (V₀ i ∩ q i ⁻¹' Z) ∧ V₀ i ∩ q i ⁻¹' Z ⊆ B ∧
      q i '' (V₀ i ∩ q i ⁻¹' Z) = Z ∧
      ∀ j, Z ⊆ closure (O j) → ∀ x ∈ V₀ i ∩ q i ⁻¹' Z, ∃ y ∈ B, q i x = q j y) :
    ∀ i j : ↥D, ∀ Z : Set Y, IsCompact Z → Z ⊆ closure (O i.val) →
      IsCompact (V₀ i.val ∩ q i.val ⁻¹' Z) ∧ V₀ i.val ∩ q i.val ⁻¹' Z ⊆ B ∧
      (Z ⊆ closure (O j.val) → ∀ x ∈ V₀ i.val ∩ q i.val ⁻¹' Z,
        ∃ y ∈ B, q i.val x = q j.val y) := by
  intro i j Z hZ hleft
  have h := hl i.val Z hZ hleft
  exact ⟨h.1, h.2.1, h.2.2.2 j.val⟩

theorem all_actual_small_inverse_metric_cores_share_the_same_countable_lifts_weights_anchors_and_comparisons :
  (
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < δ ∧ 0 < C₀ ∧ 0 < E₁ ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
    ∀ θ : ℝ, 0 < θ →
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
        (p : ∀ _ : ↥D₀, Fin 4 → (↥(B) →ᵇ V)),
        StrictMono r ∧ StrictMono (s ∘ r) ∧
        SameCompactFrameComparisons S (fun i : ↥D₀ => i.val)
          (fun i => A i.val) (fun i => L i.val) (fun i => t i.val) (fun i => α i.val)
          (fun i => a i.val) (fun i => Us i.val) (s ∘ r) (fun i => O i.val) ∧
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
  have witnesses :=
    the_original_weak_curvature_and_both_physical_row_and_jet_formulas_supply_one_family_of_arbitrary_windows.{u}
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
  intro θ hθ Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG hν x F f M E₀ hM hE hsmall hx hf hmass hself
  have family :=
    bounds.2.2.2 (Knot := Knot) (disk := disk) (ν := ν) (omega := omega)
      S hG hν x F f M E₀ hM hE hsmall hx hf hmass hself
  intro P I C χ T ctr valid ord ell base valid₀ proj
  refine Exists.elim family (fun R hR => ?_)
  refine Exists.elim hR (fun sgn₀ hsgn => ?_)
  refine Exists.elim hsgn (fun g hg => ?_)
  refine Exists.elim hg (fun A hA => ?_)
  refine Exists.elim hA (fun D physical => ?_)
  let K := fun i => Metric.closedBall (ctr i) (R i)
  let U := fun i => Metric.ball (ctr i) (R i)
  have windows (i : I) := (physical i).2.2.2.2.2
  have requested (i : I) : IsOpen (U i) ∧ ctr i ∈ U i ∧ (0 : ℝ) < 1 :=
    ⟨Metric.isOpen_ball, Metric.mem_ball_self (physical i).2.2.1, zero_lt_one⟩
  have gauges :=
    the_same_actual_gauges_have_small_inverse_grams_before_every_countable_subcover_and_every_subsequence_choice
      m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell sgn₀ ctr K U g A D
      windows θ hθ U (fun _ => 1) requested
  refine Exists.elim gauges (fun L hL => ?_)
  refine Exists.elim hL (fun t ht => ?_)
  refine Exists.elim ht (fun α hα => ?_)
  refine Exists.elim hα (fun ρ hρ => ?_)
  refine Exists.elim hρ (fun r₀ hsmallRadius => ?_)
  refine Exists.elim hsmallRadius (fun vs hvs => ?_)
  refine Exists.elim hvs (fun Us hUs => ?_)
  refine Exists.elim hUs (fun as_ chosen => ?_)
  have selected := chosen.2.1
  have validSubset (i : I) : valid i ⊆ valid₀ i := by
    cases i with
    | inl a => exact fun _ hz => hz.1
    | inr s => exact fun _ hz => hz
  have axis (s : Completion.Surface disk) :
      ASDGeometry.normalProjection (ctr (.inr s)) = 0 :=
    (physical (.inr s)).2.2.2.2.1 s rfl
  let B₀ : Set (Model 4) := Metric.ball 0 (1 / 8 : ℝ)
  have core (i : I) : 0 < ρ i ∧ Metric.closedBall (ctr i) (ρ i) ⊆
      α i '' B₀ ∧ α i '' B₀ ⊆ valid₀ i := by
    have images := (selected i).2.2.2.2
    have small := images.2.2
    exact ⟨small.1, small.2.1, normalized_core_in_chart (ctr i) (R i) (α i)
      (valid i) (valid₀ i) images.2.1 (physical i).2.2.2.1 (validSubset i)⟩
  have cover :=
    the_actual_normalized_lifts_of_compact_overlap_sets_are_compact_inside_both_prescribed_cores.{u}
      S hG hν α ρ axis core
  refine Exists.elim cover (fun O hO => ?_)
  refine Exists.elim hO (fun D₀ subcover => ?_)
  let e := S4StereographicMetric.basis
  let A₀ := fun (i : I) (n : ℕ) (j : Fin 4) (x : E4) =>
    t i • ∑ k : Fin 4, (L i (e j)).ofLp k • A i n k (α i x)
  let a := fun i n j (x : E4) => (as_ i n j).val.1 x
  have rows :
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
            matrixRead (a i n j x) * (Us i n x : Matrix2)) := by
    intro i
    have source := physical i
    have geometry := source.2.2
    have gauge := selected i
    have scale := gauge.2
    have images := scale.2.2.2
    refine ⟨source.1, source.2.1, geometry.1, geometry.2.1, geometry.2.2.1,
      gauge.1, scale.1, scale.2.1, scale.2.2.1, images.2.1, ?_⟩
    set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact images.2.2
  let V₀ := fun i => α i ⁻¹' valid₀ i
  let q := fun i => proj i ∘ α i
  let lifts := fun i (Z : Set (Completion.Ambient disk)) => V₀ i ∩ q i ⁻¹' Z
  have hcount := subcover.2.1
  have hlifts := subcover.2.2.2.2
  refine ⟨R, sgn₀, g, A, D, L, t, α, ρ, r₀, vs, Us, as_, chosen.1, rows, O, D₀,
    subcover.1, hcount, subcover.2.2.1, subcover.2.2.2.1, hlifts, ?_, ?_⟩
  · letI := G.ambientSecondCountable
    letI : LocallyCompactSpace (Completion.Ambient disk) :=
      ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient disk)
    let neighborhoods := fun i : ↥D₀ => O i.val
    have hc := selected_windows_cover O D₀ (fun i => (subcover.1 i).1) subcover.2.2.1
    have hpartition :=
      the_same_finite_orbifold_weights_have_their_actual_smooth_normalized_rows_and_zero_total_derivative
        S hν hG neighborhoods hc.1 hc.2
    refine Exists.elim hpartition (fun η partitionData => ?_)
    have allWindows := partitionData.2.2.2
    unfold SameAnchoredCoreWeights
    refine ⟨η, partitionData.1, partitionData.2.1, partitionData.2.2.1,
      allWindows.1, ?_⟩
    intro Z hZ
    refine Exists.elim (allWindows.2 Z hZ) (fun J₀ finiteData => ?_)
    refine Exists.elim finiteData (fun σ labels => ?_)
    refine Exists.elim labels (fun Y localData => ?_)
    have localRows := localData.2.2.2
    refine ⟨J₀, σ, Y, localData.1, localData.2.1, localData.2.2.1,
      localRows.1, localRows.2.1, ?_, ?_⟩
    · let label := fun n : ↥J₀ => (σ n).val
      let good := fun W : Set (Completion.Ambient disk) =>
        IsCompact (closure W) ∧ closure W ⊆ Y ∧
          ∃ n₀ : ↥J₀, closure W ⊆ O (label n₀) ∧
            ∀ n : ↥J₀, Disjoint (closure W) (tsupport (η n.val)) ∨
              (closure W ⊆ O (label n) ∧
                ∀ a : P, label n₀ = .inl a → ∃ b : P, label n = .inl b)
      refine finite_anchor_cover good hZ ?_
      intro p hp
      have hpY := localData.2.1 hp
      exact pointwise_anchor label O (fun n => η n.val)
        (fun i => (subcover.1 i).1) localData.2.2.1 localData.1 p hpY
        (localRows.2.1 p hpY)
    intro i
    have hformula : ∀ z, α i z = L i ((L i).symm (ctr i) + t i • z) :=
      (rows i).2.2.2.2.2.2.2.2.1
    have hα := smooth_physical_rescaling (L i) (ctr i) (t i) (α i) hformula
    have pulled := localRows.2.2 i (α i) hα
    have hclosure : IsCompact (closure (O i)) :=
      (subcover.1 i).2.2.1
    have hclosedLift :=
      (hlifts i).2.2.2 (closure (O i)) hclosure (Subset.rfl)
    have hin : lifts i (closure (O i)) ⊆ V₀ i :=
      fun _ hx => hx.1
    have hweights := pulled.2.2.2
    refine ⟨hα, pulled.1, pulled.2.1, pulled.2.2.1, hweights.1, hweights.2,
      hclosedLift.1, hclosedLift.2.1, ?_⟩
    exact bound_all_core_derivatives (J := J₀) pulled.1 hclosedLift.1 hin
      (fun n => η n.val ∘ q i) (fun n => (hweights.1 n).1)
  · intro s hs
    obtain ⟨r, W, p, hr, hW, hp, hholder, hsub⟩ := chosen.2.2 D₀ hcount s hs
    have hsr : StrictMono (s ∘ r) := hs.comp hr
    refine ⟨r, W, p, hr, hsr, ?_, hW, hp, hholder, hsub⟩
    have hatlas := transitions_on_the_selected_centers.{u} m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
      S hG x F R sgn₀ g A D L t α ρ vs Us as_ rows D₀ hcount s r hsr W p hsub
    refine each_finite_part_of_the_actual_atlas_has_one_family_of_late_comparisons_in_its_true_transported_frames
      S (fun i : ↥D₀ => i.val)
      (fun i => A i.val) (fun i => L i.val) (fun i => t i.val) (fun i => α i.val)
      (fun i => a i.val) (fun i => Us i.val) (s ∘ r) (fun i => O i.val) ?_
    unfold SamePhysicalAtlasLimits at hatlas
    unfold SameFinitePhysicalAtlas
    refine Exists.elim hatlas (fun Λ atlas => ?_)
    have horient := atlas.2.1
    have hcover := atlas.2.2.2.1
    have rest := atlas.2.2.2.2
    have hgeom := rest.2.1
    refine ⟨Λ, atlas.1, horient, atlas.2.2.1, hcover, ?_, rest⟩
    refine Exists.elim rest.2.2.2.2.2 (fun hKO _ => ?_)
    let orient := fun i j : ↥D₀ =>
      ∀ a : P, i.val = .inl a → ∃ b : P, j.val = .inl b
    let src := fun e : ↥Λ => e.val.1.1
    let dst := fun e : ↥Λ => e.val.1.2
    let change := fun e : ↥Λ => e.val.2.1.1
    let inner := fun e : ↥Λ => Metric.closedBall e.val.2.2.1 e.val.2.2.2
    let outer := fun e : ↥Λ => Metric.ball e.val.2.2.1 (2 * e.val.2.2.2)
    refine finite_buffers_for_physical_lifts B₀ (fun i : ↥D₀ => q i.val)
      (fun i => O i.val) (fun i => V₀ i.val) src dst orient change inner outer
      (fun i => (subcover.1 i.val).2.2.1) (fun i => (hlifts i.val).1)
      (paired_lifts_on_selected_windows B₀ q O V₀ D₀ (fun i => (hlifts i).2.2.2))
      hKO ?_ (fun e => (horient e).2.2) hcover
    intro e
    have h := (hgeom e).2.2.2
    exact ⟨h.1, h.2.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalAtlasRetainsSmallInverseGramsInAllAnchoredCompactComparisons

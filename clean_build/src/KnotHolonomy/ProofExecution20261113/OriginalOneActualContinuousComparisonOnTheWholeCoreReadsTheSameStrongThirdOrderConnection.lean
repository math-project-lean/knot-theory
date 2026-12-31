import KnotHolonomy.ProofExecution20261113.OriginalEveryStrongPhysicalAnchorActsInOneActualFamilyOfDeterminantPreservingFiberComparisons
import KnotHolonomy.ProofExecution20261113.OriginalEveryStrongNormalizedGaugeReturnsToItsActualFixedPhysicalFrameWithAllConnectionRows
import KnotHolonomy.ProofExecution20261113.OriginalPointwisePhysicalLiftsGiveASingleContinuousActionOnTheWholeOpenCore
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalAnchorComparisonsAgreeOnAllLiftsOfAnOpenNeighborhood
import KnotHolonomy.ProofExecution20261113.OriginalStrongGaugeComparisonsOnTheActualCoverGiveOneNormalizedActedConnectionOnEachAnchor
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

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
open OriginalStrongGaugeComparisonsOnTheActualCoverGiveOneNormalizedActedConnectionOnEachAnchor OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalNormalizedAnchorsAreOnePointwiseComparisonOnTheActualComplexBundle

open OriginalEveryStrongPhysicalAnchorActsInOneActualFamilyOfDeterminantPreservingFiberComparisons OriginalEveryStrongNormalizedGaugeReturnsToItsActualFixedPhysicalFrameWithAllConnectionRows OriginalPointwisePhysicalLiftsGiveASingleContinuousActionOnTheWholeOpenCore
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open private open_neighborhood_of_covered_points selected_windows_fit_the_descent
  separate_frame_and_reading from KnotHolonomy.ProofExecution20261113.OriginalPhysicalAnchorComparisonsAgreeOnAllLiftsOfAnOpenNeighborhood
set_option maxHeartbeats 1250000000
set_option maxRecDepth 181000
set_option synthInstance.maxHeartbeats 5500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency.types false
def KnotHolonomy.ProofExecution20261113.OriginalOneActualContinuousComparisonOnTheWholeCoreReadsTheSameStrongThirdOrderConnection.SameStrongContinuousLifts.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (ψ : ℕ → ℕ) (F : ↥D₀ → ℕ → Fin 4 → E4 → V) : Prop :=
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
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    let V₀ := fun i => α i ⁻¹' valid i
    let q := fun i => proj i ∘ α i
    let e := S4StereographicMetric.basis
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ Z : Set M, IsCompact Z →
      ∃ (C₀ : Finset (Set M)) (τ : ↥C₀ → ↥D₀),
        (∀ p ∈ Z, ∃ W : ↥C₀, p ∈ W.val) ∧
        (∀ W : ↥C₀,
          let i := (τ W).val
          let X := V₀ i ∩ q i ⁻¹' W.val
          IsOpen W.val ∧ IsCompact (closure W.val) ∧ closure W.val ⊆ O i ∧
            IsOpen X ∧ X ⊆ B₂) ∧
        let U := {p : P | ∃ W : ↥C₀, p.val ∈ W.val}
        let X₀ := ASDWeightedGauge.OriginalTotal E
        let Z₀ := (fun z : X₀ => z.proj) ⁻¹' U
        IsOpen U ∧ (∀ p : P, p.val ∈ Z → p ∈ U) ∧
        ∃ N₀ : ℕ, ∀ t : ℕ → ℕ, StrictMono t → (∀ n, N₀ ≤ t n) →
          ∃ g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
            (∀ n p v w, E.Hermitian p (g n p v) (g n p w) = E.Hermitian p v w) ∧
            (∀ n p v w, E.Determinant p (g n p v) (g n p w) = E.Determinant p v w) ∧
            (∀ n, ContinuousOn (fun z : X₀ => (⟨z.proj, g n z.proj z.snd⟩ : X₀)) Z₀ ∧
              ContinuousOn (fun z : X₀ => (⟨z.proj, (g n z.proj).symm z.snd⟩ : X₀)) Z₀) ∧
            ∀ W : ↥C₀,
              let i := (τ W).val
              let X := V₀ i ∩ q i ⁻¹' W.val
              ∃ (Y : ℕ → E4 → Matrix2) (c : Fin 4 → ℕ → E4 → Matrix2),
                (∀ n, ContDiffOn ℝ 1 (Y n) X ∧
                  (∀ z ∈ X, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                    ∀ j, fderiv ℝ (Y n) z (e j) + c j n z * Y n z =
                      Y n z * matrixRead (F (τ W) (ψ (t n)) j z)) ∧
                  (∀ᵐ z ∂(volume : Measure E4).restrict X,
                    ∃ p : P, q i z = p.val ∧ ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A) ∧
                  ∀ z ∈ X, ∀ p : P, q i z = p.val →
                    ∀ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i z) p A →
                      ∀ v, op (Y n z) (A v) = A (g n p v)) ∧
                ∀ x ∈ X, (∀ n, StrongWithRowsAt 3 x (fun _ => Y n)) ∧
                  ∀ j, StrongReadAt 3 x (c j)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualContinuousComparisonOnTheWholeCoreReadsTheSameStrongThirdOrderConnection

universe u

theorem one_family_of_true_continuous_comparisons_on_each_core_keeps_all_strong_rows_and_every_lift :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk))
    (U₁ : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → ℕ → E4 → SU2)
    (ψ : ℕ → ℕ) (b : ↥D₀ → ℕ → Fin 4 → E4 → Matrix2),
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
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    let q := fun i => proj i ∘ α i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → Model 4 → V)
      (L : I → Model 4 ≃L[ℝ] Model 4) (t : I → ℝ),
      let lifts := fun i (K : Set M) => (α i ⁻¹' valid i) ∩ q i ⁻¹' K
      (∀ i,
        SameOriginalChartRows S x i (R i) (A₀ i) ∧ 0 < t i ∧
        (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i) ∧
        ∀ K : Set M, IsCompact K → K ⊆ closure (O i) →
          lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      SameStrongAnchorReadings S D₀ α O U₁ ψ b →
      SameStrongCoreEdges S D₀ α O U₁ ψ b →
      3 ≤ S.order - 1 →
      ∀ (R₀ : ↥D₀ → Fin 4 → E4 → V)
        (F H : ↥D₀ → ℕ → Fin 4 → E4 → V)
        (u₀ : ↥D₀ → ℕ → E4 → SU2),
        let Ω := Metric.ball (0 : E4) (1/2 : ℝ)
        let K₀ := Metric.closedBall (0 : E4) (1/4 : ℝ)
        let e := S4StereographicMetric.basis
        let basis := stdOrthonormalBasis ℝ V
        (∀ i : ↥D₀, (∀ j, ContDiffOn ℝ ∞ (R₀ i j) Ω) ∧
          (∀ n, (∀ j, ContinuousOn (F i n j) K₀) ∧
            (∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ j, F i n j z = H i n j z) ∧
            ∃ J₀ : List (Fin 4) → Lp (FullRead 1) 2 ((volume : Measure E4).restrict Ω),
              OrderedWeakJets Ω (S.order - 1) J₀ ∧
              ∀ᵐ z ∂(volume : Measure E4).restrict Ω, ∀ j (c : Fin Colors),
                (J₀ [] z).ofLp (![j], c) = basis.repr (H i n j z - R₀ i j z) c) ∧
          ∀ n, (u₀ i n =ᵐ[(volume : Measure E4).restrict B₂] U₁ i.val (ψ n)) ∧
            ContDiffOn ℝ 1 (fun z => (u₀ i n z : Matrix2)) B₂ ∧
            (∀ z ∈ B₂, ∀ j,
              fderiv ℝ (fun y => (u₀ i n y : Matrix2)) z (e j) =
                (u₀ i n z : Matrix2) * matrixRead (F i (ψ n) j z) -
                  b i n j z * (u₀ i n z : Matrix2))) →
        SameStrongContinuousLifts S D₀ α O ψ F := by
  intro Knot disk ν omega S D₀ α O U₁ ψ b G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M B₂ q hG
    x R A₀ L t lifts hbase anchors edges hk R₀ F H u₀ Ω K₀ e basis hdata
  have hphysical :=
    all_the_high_anchor_rows_are_read_on_the_same_actual_physical_fibers_of_the_original_comparison
      S D₀ α O U₁ ψ b hG x R A₀ L t hbase anchors
  have hBK : B₂ ⊆ K₀ :=
    Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num : (1/8 : ℝ) ≤ 1/4))
  let r := fun (i : ↥D₀) (n : ℕ) (a : Fin 4) (z : E4) =>
    if z ∈ K₀ then F i (ψ n) a z else H i (ψ n) a z
  have hr : ∀ i n a, ∀ z ∈ K₀, r i n a z = F i (ψ n) a z := by
    intro i n a z hz
    exact ite_eq_left hz
  have hjets : ∀ i n, (∀ a, ContinuousOn (r i n a) K₀) ∧
      ∃ J₀ : List (Fin 4) → Lp (FullRead 1) 2 ((volume : Measure E4).restrict Ω),
        OrderedWeakJets Ω (S.order - 1) J₀ ∧
        ∀ᵐ z ∂(volume : Measure E4).restrict Ω, ∀ a (c : Fin Colors),
          (J₀ [] z).ofLp (![a], c) = basis.repr (r i n a z - R₀ i a z) c := by
    intro i n
    obtain ⟨hc, he, J₀, hj, hval⟩ := (hdata i).2.1 (ψ n)
    refine ⟨fun a => (hc a).congr (fun z hz => hr i n a z hz), J₀, hj, ?_⟩
    have hK : MeasurableSet K₀ := Metric.isClosed_closedBall.measurableSet
    have hae := (ae_restrict_iff' hK).mp he
    filter_upwards [hval, ae_restrict_of_ae (s := Ω) hae] with z hz heq
    intro a c
    have he' : r i n a z = H i (ψ n) a z := by
      by_cases hm : z ∈ K₀
      · exact (hr i n a z hm).trans (heq hm a)
      · exact ite_eq_right hm
    rw [he']
    exact hz a c
  let u := fun (i : ↥D₀) (n : ℕ) (z : E4) => (u₀ i n z : Matrix2)
  have hdu : ∀ i n, ∀ z ∈ B₂, ∀ a,
      fderiv ℝ (u i n) z (e a) =
        u i n z * matrixRead (r i n a z) - b i n a z * u i n z := by
    intro i n z hz a
    rw [hr i n a z (hBK hz)]
    exact ((hdata i).2.2 n).2.2 z hz a
  unfold SameStrongContinuousLifts
  intro G' E' J' P' I' C' χ' T' proj' obs' valid' M' B' Frame V₀ q' e' op Z hZ
  obtain ⟨C₀, τ, hcover, hwindows, hlate⟩ := hphysical Z hZ
  refine ⟨C₀, τ, hcover, hwindows, ?_⟩
  intro U X₀ Z₀
  let j := fun W : ↥C₀ => (τ W).val
  let windows := fun W : ↥C₀ => W.val
  let X := fun W : ↥C₀ => lifts (j W) (windows W)
  obtain ⟨hU, hZU⟩ :=
    open_neighborhood_of_covered_points
      (fun p : P => p.val) continuous_subtype_val Z windows hcover (fun W => (hwindows W).1)
  have hfit : ∀ W : ↥C₀,
      windows W ⊆ closure (O (j W)) ∧ IsOpen (X W) ∧ X W ⊆ B₂ :=
    selected_windows_fit_the_descent windows
      (fun W => O (j W)) X B₂ hwindows
  obtain ⟨N₀, hN⟩ := hlate 1 one_pos
  refine ⟨hU, hZU, N₀, ?_⟩
  intro seq hseq htail
  obtain ⟨g, _, _, hlocal⟩ := hN N₀ le_rfl seq hseq htail
  let A := fun W : ↥C₀ => Classical.choose (hlocal W)
  have hA := fun W : ↥C₀ => Classical.choose_spec (hlocal W)
  let Y := fun (W : ↥C₀) (n : ℕ) (z : E4) =>
    star (u (τ W) N₀ z) * A W n z * u (τ W) (seq n) z
  let c := fun (W : ↥C₀) (a : Fin 4) (n : ℕ) (z : E4) =>
    (Y W n z * matrixRead (r (τ W) (seq n) a z) -
      fderiv ℝ (Y W n) z (e a)) * star (Y W n z)
  let Good := fun W : ↥C₀ => ∀ n, ContDiffOn ℝ 1 (Y W n) (X W) ∧
    ∀ z ∈ X W, Y W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ a, fderiv ℝ (Y W n) z (e a) + c W a n z * Y W n z =
        Y W n z * matrixRead (F (τ W) (ψ (seq n)) a z)
  have hpoint : ∀ W, ∀ y ∈ X W, Good W ∧
      (∀ n, StrongWithRowsAt 3 y (fun _ => Y W n)) ∧
      ∀ a, StrongReadAt 3 y (c W a) := by
    intro W y hy
    have hsub := (hfit W).2.2
    obtain ⟨_, hs⟩ := edges {τ W} 1 one_pos
    have hq : q (j W) y ∈ closure (O (j W)) := (hfit W).1 hy.2
    have hb := (hs (τ W) (Finset.mem_singleton_self _) y (hsub hy) hq).1 id strictMono_id
    obtain ⟨hstrong, hacted⟩ := (hA W).2 y hy
    obtain ⟨hfixed, hclass, hread⟩ :=
      the_actual_inverse_middle_forward_gauge_carries_the_original_connection_to_strong_third_order_rows
        (S.order - 1) hk y (hsub hy) (R₀ (τ W)) (r (τ W))
        (fun a n => b (τ W) n a) (u (τ W)) (hdata (τ W)).1 (hjets (τ W)) hb
        (fun n => ((hdata (τ W)).2.2 n).2.1) (hdu (τ W))
        (fun n z _ => (u₀ (τ W) n z).property)
        (X W) (hfit W).2.1 hy hsub N₀ seq (A W)
        (fun n => ((hA W).1 n).1) (fun n z hz => (((hA W).1 n).2.1 z hz).1)
        hstrong hacted
    refine ⟨?_, hfixed, hread⟩
    intro n
    refine ⟨(hclass n).1, ?_⟩
    intro z hz
    refine ⟨((hclass n).2 z hz).1, ?_⟩
    intro a
    rw [← hr (τ W) (seq n) a z (hBK (hsub hz))]
    exact ((hclass n).2 z hz).2 a
  have hgood : ∀ W, Good W := by
    intro W
    by_cases h : (X W).Nonempty
    · obtain ⟨y, hy⟩ := h
      exact (hpoint W y hy).1
    · intro n
      exact ⟨fun z hz => (h ⟨z, hz⟩).elim, fun z hz => (h ⟨z, hz⟩).elim⟩
  let B := fun p : P => E.Fiber p ≃ₗᵢ[ℂ] SU2Model
  let overPoint := fun (W : ↥C₀) (z : E4) (p : P) =>
    q (j W) z = p.val
  let frame := fun (W : ↥C₀) (z : E4) =>
    Frame (j W) (α (j W) z)
  let read := fun (W : ↥C₀) (n : ℕ) (z : E4) (p : P) (a : B p) =>
    ∀ v, op (Y W n z) (a v) = a (g n p v)
  have hraw : ∀ W n, ∀ᵐ z ∂(volume : Measure E4).restrict (X W),
      ∃ p : P, overPoint W z p ∧ (∃ a, frame W z p a) ∧
        ∀ a, frame W z p a → read W n z p a := by
    intro W n
    have he : ∀ k, ∀ᵐ z ∂(volume : Measure E4).restrict (X W),
        u₀ (τ W) k z = U₁ (j W) (ψ k) z := fun k =>
      ae_restrict_of_ae_restrict_of_subset (hfit W).2.2 (((hdata (τ W)).2.2 k).1)
    filter_upwards [((hA W).1 n).2.2, he N₀, he (seq n)] with z hz hl hr'
    obtain ⟨p, hp, ha, hact⟩ := hz
    refine ⟨p, hp, ha, ?_⟩
    intro a hframe v
    change op (star (u₀ (τ W) N₀ z : Matrix2) * A W n z *
      (u₀ (τ W) (seq n) z : Matrix2)) (a v) = a (g n p v)
    rw [hl, hr']
    exact hact a hframe v
  have hsplit := fun W n =>
    separate_frame_and_reading B (X W)
      (overPoint W) (frame W) (read W n) (hraw W n)
  have hdescent : ∀ n, ∀ W : ↥C₀,
      ContDiffOn ℝ 1 (Y W n) (X W) ∧
      (∀ z ∈ X W, Y W n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ᵐ z ∂(volume : Measure E4).restrict (X W),
        ∃ p : P, overPoint W z p ∧
          ∀ a : B p, frame W z p a → read W n z p a := by
    intro n W
    exact ⟨(hgood W n).1, fun z hz => ((hgood W n).2 z hz).1, (hsplit W n).2⟩
  have hex := fun n : ℕ =>
    one_comparison_on_the_actual_open_core_reads_every_lift_exactly_and_has_both_continuous_total_actions
      S hG x R A₀ L t α O (fun i => (hbase i).1)
      (fun i => ⟨(hbase i).2.1, (hbase i).2.2.1, (hbase i).2.2.2.1⟩)
      (fun i => (hbase i).2.2.2.2)
      (ι := ↥C₀) j windows (fun W => Y W n) (g n) hfit (hdescent n)
  let f := fun n => Classical.choose (hex n)
  have hf := fun n => Classical.choose_spec (hex n)
  refine ⟨f, fun n => (hf n).1, fun n => (hf n).2.1, ?_, ?_⟩
  · intro n
    exact ⟨(hf n).2.2.2.1, (hf n).2.2.2.2.1⟩
  intro W
  refine ⟨Y W, c W, ?_, fun y hy => (hpoint W y hy).2⟩
  intro n
  refine ⟨(hgood W n).1, (hgood W n).2, (hsplit W n).1, ?_⟩
  intro z hz p hp a ha
  exact (hf n).2.2.2.2.2 W z hz p hp a ha

end KnotHolonomy.ProofExecution20261113.OriginalOneActualContinuousComparisonOnTheWholeCoreReadsTheSameStrongThirdOrderConnection

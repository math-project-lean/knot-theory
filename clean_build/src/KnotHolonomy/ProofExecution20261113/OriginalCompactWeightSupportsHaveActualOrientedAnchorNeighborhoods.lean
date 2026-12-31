import KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeComparisonsComeWithOneSubordinateFamilyOfNormalizedWeights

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
open OriginalPhysicalGaugeComparisonsComeWithOneSubordinateFamilyOfNormalizedWeights
def KnotHolonomy.ProofExecution20261113.OriginalCompactWeightSupportsHaveActualOrientedAnchorNeighborhoods.SameAnchoredCoreWeights.{u}
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (D₀ : Set (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk))
    (α : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → E4 ≃ₜ E4)
    (O : (ASDGeometry.Complement S.completion ⊕ Completion.Surface disk) → Set (Completion.Ambient disk)) : Prop :=
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    let SmoothLift := fun (b : M → ℝ) =>
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let Φ := ASDGeometry.uniformizingMap G ν C.chart
        ContDiffOn ℝ ∞ (b ∘ Φ) U ∧
          ∀ a : ℤ, Set.EqOn ((b ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (b ∘ Φ) U
    let I₀ := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let valid := fun i : I₀ => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let proj := fun i : I₀ => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let V₀ := fun i => α i ⁻¹' valid i
    let q := fun i => proj i ∘ α i
    let A := fun i => V₀ i ∩ q i ⁻¹' closure (O i)
    ∃ η : ℕ → M → ℝ,
      LocallyFinite (fun n => tsupport (η n)) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (η n) ∧ HasCompactSupport (η n) ∧
        (∀ p, 0 ≤ η n p ∧ η n p ≤ 1) ∧ SmoothLift (η n)) ∧
      (∀ p, ∑ᶠ n, η n p = 1) ∧
      (∀ n, (tsupport (η n)).Nonempty → ∃ i : ↥D₀, tsupport (η n) ⊆ O i.val) ∧
      ∀ Z : Set M, IsCompact Z →
        ∃ (J : Finset ℕ) (σ : ↥J → ↥D₀) (Y : Set M),
          IsOpen Y ∧ Z ⊆ Y ∧
          (∀ n : ↥J, tsupport (η n.val) ⊆ O (σ n).val) ∧
          (∀ n ∉ J, Disjoint Y (tsupport (η n))) ∧
          (∀ p ∈ Y, ∑ n : ↥J, η n.val p = 1) ∧
          (∃ C₀ : Finset (Set M),
            (∀ p ∈ Z, ∃ W ∈ C₀, p ∈ W) ∧
            ∀ W ∈ C₀, IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ Y ∧
              ∃ n₀ : ↥J, closure W ⊆ O (σ n₀).val ∧
                ∀ n : ↥J, Disjoint (closure W) (tsupport (η n.val)) ∨
                  (closure W ⊆ O (σ n).val ∧
                    ∀ a : P, (σ n₀).val = .inl a → ∃ b : P, (σ n).val = .inl b)) ∧
          ∀ i : I₀,
            let W := V₀ i ∩ q i ⁻¹' Y
            let w := fun n : ↥J => η n.val ∘ q i
            ContDiff ℝ ∞ (α i) ∧ IsOpen (V₀ i) ∧ ContinuousOn (q i) (V₀ i) ∧ IsOpen W ∧
            (∀ n, ContDiffOn ℝ ∞ (w n) (V₀ i) ∧
              tsupport (w n) ∩ V₀ i ⊆ q i ⁻¹' tsupport (η n.val) ∧
              tsupport (w n) ∩ V₀ i ⊆ q i ⁻¹' O (σ n).val ∧
              (∀ x, 0 ≤ w n x ∧ w n x ≤ 1)) ∧
            (∀ x ∈ W, (∑ n, w n x) = 1 ∧ (∑ n, fderiv ℝ (w n) x) = 0) ∧
            IsCompact (A i) ∧ A i ⊆ Metric.ball 0 (1 / 8 : ℝ) ∧
            ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ x ∈ A i, ‖fderiv ℝ (w n) x‖ ≤ C

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactWeightSupportsHaveActualOrientedAnchorNeighborhoods

universe u

private theorem choose_oriented_label
    {P Q N : Type*} (label : N → P ⊕ Q) (active : N → Prop)
    (hne : ∃ n, active n) :
    ∃ n₀, active n₀ ∧ ∀ n, active n →
      ∀ a : P, label n₀ = .inl a → ∃ b : P, label n = .inl b := by
  by_cases h : ∃ n, active n ∧ ∃ c : Q, label n = .inr c
  · obtain ⟨n₀, hn₀, c, hc⟩ := h
    refine ⟨n₀, hn₀, ?_⟩
    intro n hn a ha
    rw [hc] at ha
    cases ha
  · obtain ⟨n₀, hn₀⟩ := hne
    refine ⟨n₀, hn₀, ?_⟩
    intro n hn a ha
    cases he : label n with
    | inl b => exact ⟨b, rfl⟩
    | inr c => exact (h ⟨n, hn, c, he⟩).elim

private theorem pointwise_anchor
    {M P Q N : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [Fintype N] (label : N → P ⊕ Q) (O : P ⊕ Q → Set M)
    (η : N → M → ℝ) (hO : ∀ i, IsOpen (O i))
    (hsub : ∀ n, tsupport (η n) ⊆ O (label n))
    {Y : Set M} (hY : IsOpen Y) (p : M) (hp : p ∈ Y)
    (hsum : ∑ n, η n p = 1) :
    ∃ W : Set M, p ∈ W ∧ IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ Y ∧
      ∃ n₀, closure W ⊆ O (label n₀) ∧
        ∀ n, Disjoint (closure W) (tsupport (η n)) ∨
          (closure W ⊆ O (label n) ∧
            ∀ a : P, label n₀ = .inl a → ∃ b : P, label n = .inl b) := by
  have hne : ∃ n, p ∈ tsupport (η n) := by
    by_contra h
    have hz : ∑ n, η n p = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      by_contra hn
      exact h ⟨n, subset_tsupport (η n) hn⟩
    exact zero_ne_one (hz.symm.trans hsum)
  obtain ⟨n₀, hn₀, hdir⟩ :=
    choose_oriented_label label (fun n => p ∈ tsupport (η n)) hne
  let R := fun n => if p ∈ tsupport (η n) then O (label n) else (tsupport (η n))ᶜ
  have hR : ∀ n, IsOpen (R n) := by
    intro n
    by_cases hn : p ∈ tsupport (η n)
    · simpa only [R, ite_eq_left hn] using hO (label n)
    · simpa only [R, ite_eq_right hn] using (isClosed_tsupport (η n)).isOpen_compl
  have hpR : p ∈ ⋂ n, R n := by
    refine Set.mem_iInter.mpr ?_
    intro n
    by_cases hn : p ∈ tsupport (η n)
    · simpa only [R, ite_eq_left hn] using hsub n hn
    · simpa only [R, ite_eq_right hn, Set.mem_compl_iff] using hn
  have hU : IsOpen (Y ∩ ⋂ n, R n) := hY.inter (isOpen_iInter_of_finite hR)
  have hpU : ({p} : Set M) ⊆ Y ∩ ⋂ n, R n :=
    Set.singleton_subset_iff.mpr ⟨hp, hpR⟩
  obtain ⟨W, hW, hpW, hcl, hc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hU hpU
  have hinside : ∀ n, closure W ⊆ R n :=
    fun n _ hx => Set.mem_iInter.mp (hcl hx).2 n
  refine ⟨W, hpW (Set.mem_singleton p), hW, hc, fun _ hx => (hcl hx).1,
    n₀, ?_, ?_⟩
  · simpa only [R, ite_eq_left hn₀] using hinside n₀
  intro n
  by_cases hn : p ∈ tsupport (η n)
  · right
    refine ⟨?_, hdir n hn⟩
    simpa only [R, ite_eq_left hn] using hinside n
  · left
    have hmiss : closure W ⊆ (tsupport (η n))ᶜ := by
      simpa only [R, ite_eq_right hn] using hinside n
    exact Set.disjoint_left.mpr (fun _ hx hy => hmiss hx hy)

private theorem finite_anchor_cover
    {M : Type*} [TopologicalSpace M] (good : Set M → Prop)
    {Z : Set M} (hZ : IsCompact Z)
    (h : ∀ p ∈ Z, ∃ W, p ∈ W ∧ IsOpen W ∧ good W) :
    ∃ C : Finset (Set M), (∀ p ∈ Z, ∃ W ∈ C, p ∈ W) ∧
      ∀ W ∈ C, IsOpen W ∧ good W := by
  have hpoint : ∀ p : ↥Z, ∃ W, p.val ∈ W ∧ IsOpen W ∧ good W :=
    fun p => h p.val p.property
  choose U hp ho hg using hpoint
  have hcov : Z ⊆ ⋃ p, U p := by
    intro p hmem
    exact Set.mem_iUnion.mpr ⟨⟨p, hmem⟩, hp ⟨p, hmem⟩⟩
  obtain ⟨T, hT⟩ := hZ.elim_finite_subcover U ho hcov
  refine ⟨T.image U, ?_, ?_⟩
  · intro p hmem
    obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp (hT hmem)
    exact ⟨U i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, hpi⟩
  · intro W hW
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨ho i, hg i⟩

theorem a_single_finite_family_of_ordinary_or_centered_anchors_sees_every_active_weight_in_the_allowed_direction :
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
  have initial :=
    the_original_weak_curvature_has_one_family_of_physical_comparisons_and_bounded_partition_derivatives_on_each_core.{u}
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
  have hlifts := compactData.2.1
  refine ⟨O, D₀, coverData.1, coverData.2.1, coverData.2.2.1,
    compactData.1, hlifts, ?_, compactData.2.2.2⟩
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace (Completion.Ambient disk) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient disk)
  have weights := compactData.2.2.1
  unfold SameSubordinateCoreWeights at weights
  unfold SameAnchoredCoreWeights
  refine Exists.elim weights (fun η rows => ?_)
  refine ⟨η, rows.1, rows.2.1, rows.2.2.1, rows.2.2.2.1, ?_⟩
  intro Z hZ
  refine Exists.elim (rows.2.2.2.2 Z hZ) (fun J₀ chosen => ?_)
  refine Exists.elim chosen (fun σ labelled => ?_)
  refine Exists.elim labelled (fun Y localData => ?_)
  have tailRows := localData.2.2.2
  refine ⟨J₀, σ, Y, localData.1, localData.2.1, localData.2.2.1,
    tailRows.1, tailRows.2.1, ?_, tailRows.2.2⟩
  let label := fun n : ↥J₀ => (σ n).val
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
    (fun i => (coverData.1 i).1) localData.2.2.1 localData.1 p hpY
    (tailRows.2.1 p hpY)


end KnotHolonomy.ProofExecution20261113.OriginalCompactWeightSupportsHaveActualOrientedAnchorNeighborhoods

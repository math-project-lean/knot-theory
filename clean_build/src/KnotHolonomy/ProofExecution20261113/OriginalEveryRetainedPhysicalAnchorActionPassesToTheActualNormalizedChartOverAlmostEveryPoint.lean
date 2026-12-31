import KnotHolonomy.ProofExecution20261113.OriginalAllLateOrientedComparisonsReadEveryOtherLiftSimultaneouslyAlmostEverywhere
import KnotHolonomy.ProofExecution20261113.OriginalAnActualUnitaryFrameAndSimultaneousGoodLiftsExistOverAlmostEveryPointOfEachNormalizedChart
import KnotHolonomy.ProofExecution20261113.OriginalUniversalComparisonReadingsTransferActualPointwiseActionsOnEveryFurtherTail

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
open OriginalCompactPhysicalPairsAdmitOneClassicalComparisonInEitherPermittedTargetLift OriginalUniversalComparisonReadingsTransferActualPointwiseActionsOnEveryFurtherTail
set_option maxHeartbeats 120000000
set_option maxRecDepth 55000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalAllLateOrientedComparisonsReadEveryOtherLiftSimultaneouslyAlmostEverywhere OriginalAnActualUnitaryFrameAndSimultaneousGoodLiftsExistOverAlmostEveryPointOfEachNormalizedChart
set_option maxHeartbeats 211000000
set_option maxRecDepth 66000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryRetainedPhysicalAnchorActionPassesToTheActualNormalizedChartOverAlmostEveryPoint

universe u

/-- The order condition rules out precisely a regular source facing a
branched target. Reversing such a pair always supplies the allowed order. -/
private theorem somePermittedOrder
    {P : Type*} {T : Type*} (i j : P ⊕ T) :
    (∀ a : P, i = .inl a → ∃ b : P, j = .inl b) ∨
    (∀ a : P, j = .inl a → ∃ b : P, i = .inl b) := by
  cases i with
  | inl a =>
    right
    intro _ _
    exact ⟨a, rfl⟩
  | inr s =>
    left
    intro a ha
    cases ha

/-- The two pointwise tests look in opposite directions. In the reverse
case the original source point must itself be a lift inside the ball. -/
private theorem readingAtTwoGoodPoints
    {P : Type*} {T : Type*} {X : Type*} {Γ : Type*} [TopologicalSpace X]
    (i j : P ⊕ T)
    (D F : Set X)
    (q r : Model 4 → X)
    (B : Set (Model 4))
    (z y : Model 4)
    (a b : Γ → Model 4 → V)
    (U Y : ℕ → Model 4 → SU2)
    (hz : z ∈ B) (hy : y ∈ B)
    (hx : q z ∈ closure D)
    (hw : r y ∈ F)
    (he : r y = q z)
    (hf : (∀ c : P, i = .inl c → ∃ d : P, j = .inl d) →
      q z ∈ closure D ∩ closure F →
      ∀ w ∈ B, r w = q z →
        SameLateRelativeReadings (fun γ => a γ z) (fun γ => b γ w)
          (fun n => U n z) (fun n => Y n w))
    (hr : (∀ c : P, j = .inl c → ∃ d : P, i = .inl d) →
      r y ∈ closure F ∩ closure D →
      ∀ w ∈ B, q w = r y →
        SameLateRelativeReadings (fun γ => b γ y) (fun γ => a γ w)
          (fun n => Y n y) (fun n => U n w)) :
    SameLateRelativeReadings (fun γ => a γ z) (fun γ => b γ y)
      (fun n => U n z) (fun n => Y n y) ∨
    SameLateRelativeReadings (fun γ => b γ y) (fun γ => a γ z)
      (fun n => Y n y) (fun n => U n z) := by
  have hF : r y ∈ closure F := subset_closure hw
  rcases somePermittedOrder i j with hij | hji
  · have hcommon : q z ∈ closure D ∩ closure F := by
      refine ⟨hx, ?_⟩
      rw [← he]
      exact hF
    exact Or.inl (hf hij hcommon y hy he)
  · have hcommon : r y ∈ closure F ∩ closure D := by
      refine ⟨hF, ?_⟩
      rw [he]
      exact hx
    exact Or.inr (hr hji hcommon z hz he.symm)

/-- A single test per source point, including the original ball membership.
Agreement at every index is imposed before any delay is specified. -/
private theorem retainAllRepresentatives
    (B : Set (Model 4))
    (hB : MeasurableSet B)
    (R : Model 4 → Prop)
    (U Y : ℕ → Model 4 → SU2)
    (hR : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B, R z)
    (hUY : ∀ n, U n =ᵐ[(volume : Measure (Model 4)).restrict B] Y n) :
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B,
      z ∈ B ∧ R z ∧ ∀ n, U n z = Y n z := by
  have hagree : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B,
      ∀ n, U n z = Y n z := by
    apply ae_all_iff.2
    intro n
    exact hUY n
  filter_upwards [ae_restrict_mem hB, hR, hagree] with z hz hread heq
  exact ⟨hz, hread, heq⟩

/-- The anchor sequence already uses the retained indices. Rewrite its
whole tail before invoking the comparison theorem at the original indices. -/
private theorem transferRetainedAction
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A B : W ≃ₗᵢ[ℂ] SU2Model)
    {Γ : Type*}
    (a b : Γ → V)
    (Z : Γ → (W →L[ℂ] W))
    (ha : ∀ γ w, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A w) = A (Z γ w))
    (hb : ∀ γ w, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B w) = B (Z γ w))
    (U Y Y₀ : ℕ → SU2)
    (hread : SameLateRelativeReadings a b U Y ∨ SameLateRelativeReadings b a Y U)
    (s : ℕ → ℕ)
    (hs : StrictMono s)
    (heq : ∀ n, Y₀ n = Y (s n))
    (d : ℕ)
    (g : ℕ → W ≃L[ℂ] W)
    (Q : ℕ → Matrix2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ n w, op (Q n) (B w) = B (g n w)) →
    CauchySeq (fun n => (Y₀ (d + n) : Matrix2) * star (Q n)) →
    ∃ M : ℕ → Matrix2, (∀ n w, op (M n) (A w) = A (g n w)) ∧
      CauchySeq (fun n => (U (s (d + n)) : Matrix2) * star (M n)) := by
  intro op hQ hc
  have htail :
      (fun n => (Y₀ (d + n) : Matrix2) * star (Q n)) =
      (fun n => (Y (s (d + n)) : Matrix2) * star (Q n)) := by
    funext n
    rw [heq (d + n)]
  rw [htail] at hc
  exact one_of_the_two_universal_late_readings_transports_the_gauge_ratio_along_any_further_subsequence
    A B a b Z ha hb U Y hread s hs d Q g hQ hc

theorem almost_every_point_of_each_countable_chart_carries_all_the_actual_shifted_anchor_actions_in_its_own_frame :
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
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → Model 4 → V)
      (L : I → Model 4 ≃L[ℝ] Model 4) (t : I → ℝ) (α : I → Model 4 ≃ₜ Model 4)
      (O : I → Set M) (D₀ : Set I),
      let q := fun i => proj i ∘ α i
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun i (K : Set M) => ((α i) ⁻¹' valid i) ∩ (q i) ⁻¹' K
      D₀.Countable →
      (∀ i, SameOriginalChartRows S x i (R i) (A₀ i)) →
      (∀ i, 0 < t i ∧ (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i)) →
      (∀ i (K : Set M), IsCompact K → K ⊆ closure (O i) →
        lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      (∀ i, ContinuousOn (q i) B₂) →
      ∀ (Us : I → ℕ → Model 4 → SU2) (ψ s : ℕ → ℕ)
        (u₀ : ↥D₀ → ℕ → Model 4 → SU2),
        let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
        StrictMono s →
        SameClassicalCoreComparisons S (fun i : ↥D₀ => i.val) (fun i => α i.val)
          (fun i => Us i.val) ψ (fun i => O i.val) →
        (∀ i n, u₀ i n =ᵐ[(volume : Measure (Model 4)).restrict B₂] Us i.val (ψ (s n))) →
        ∀ i : ↥D₀, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₂,
          q i.val z ∈ closure (O i.val) →
          ∃ a : P, q i.val z = a.val ∧
            ∃ A : E.Fiber a ≃ₗᵢ[ℂ] SU2Model, Frame i.val (α i.val z) a A ∧
              ∀ (d : ℕ) (g : ℕ → E.Fiber a ≃L[ℂ] E.Fiber a),
                (∃ j : ↥D₀, a.val ∈ O j.val ∧
                  ∀ y ∈ B₂, q j.val y = a.val → ∀ B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model,
                    Frame j.val (α j.val y) a B →
                    ∃ Q : ℕ → Matrix2, (∀ n w, op (Q n) (B w) = B (g n w)) ∧
                      CauchySeq (fun n => (u₀ j (d + n) y : Matrix2) * star (Q n))) →
                ∃ M : ℕ → Matrix2, (∀ n w, op (M n) (A w) = A (g n w)) ∧
                  CauchySeq (fun n => (Us i.val (ψ (s (d + n))) z : Matrix2) * star (M n)) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs valid M Frame
    hG x R A₀ L t α O D₀ q B₂ lifts
    hcount hrows hnorm hlifts hcont
    Us ψ s u₀ op hs hcore hagree
  let : Countable ↥D₀ := hcount.to_subtype
  let U := fun (i : ↥D₀) (n : ℕ) => Us i.val (ψ n)
  let readAt := fun (i : ↥D₀) (γ : ASDAdjoint.Section E) (z : Model 4) =>
    obs i.val γ (α i.val z)
  let orient := fun (i j : ↥D₀) =>
    ∀ a : P, i.val = .inl a → ∃ b : P, j.val = .inl b
  let Reads := fun (i : ↥D₀) (z : Model 4) =>
    ∀ j : ↥D₀, orient i j →
      q i.val z ∈ closure (O i.val) ∩ closure (O j.val) →
      ∀ y ∈ B₂, q j.val y = q i.val z →
        SameLateRelativeReadings
          (fun γ => readAt i γ z) (fun γ => readAt j γ y)
          (fun n => U i n z) (fun n => U j n y)
  have hread : ∀ i : ↥D₀,
      ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₂, Reads i z :=
    the_actual_classical_comparisons_give_late_relative_readings_of_all_lifts_on_one_full_measure_set
      S (fun i : ↥D₀ => i.val) (fun i => α i.val)
      (fun i => Us i.val) ψ (fun i => O i.val)
      (fun i => hcont i.val) hcore
  let P₀ := fun (i : ↥D₀) (z : Model 4) =>
    z ∈ B₂ ∧ Reads i z ∧ ∀ n, u₀ i n z = U i (s n) z
  have hP₀ : ∀ i : ↥D₀,
      ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₂, P₀ i z := by
    intro i
    exact retainAllRepresentatives B₂ Metric.isOpen_ball.measurableSet
      (Reads i) (u₀ i) (fun n => U i (s n)) (hread i) (hagree i)
  have hgood :=
    the_actual_countable_atlas_has_all_its_good_lifts_and_unitary_frames_over_the_same_full_measure_set
      S hG x R A₀ L t α O D₀ hcount hrows hnorm hlifts P₀ hP₀
  intro i
  refine (hgood i).mono ?_
  intro z hz hzO
  obtain ⟨hzP, a, hza, ⟨A, hA⟩, htargets⟩ := hz
  refine ⟨a, hza, A, hA, ?_⟩
  intro d g hanchor
  obtain ⟨j, hj, haction⟩ := hanchor
  obtain ⟨y, hy, hya, hyP, B, hB⟩ := htargets j (subset_closure hj)
  obtain ⟨Q, hQ, hc⟩ := haction y hy hya B hB
  have he : q j.val y = q i.val z := hya.trans hza.symm
  have hw : q j.val y ∈ O j.val := by
    have hpoint : q j.val y = a.val := hya
    rw [hpoint]
    exact hj
  have hcompare :=
    readingAtTwoGoodPoints i.val j.val (O i.val) (O j.val)
      (q i.val) (q j.val) B₂ z y (readAt i) (readAt j)
      (U i) (U j) hzP.1 hy hzO hw he (hzP.2.1 j) (hyP.2.1 i)
  let Z := fun γ : ASDAdjoint.Section E =>
    ASDAdjoint.AdjointFiber.toEnd (E.Fiber a) (γ a)
  exact transferRetainedAction A B
    (fun γ => readAt i γ z) (fun γ => readAt j γ y) Z hA hB
    (fun n => U i n z) (fun n => U j n y) (fun n => u₀ j n y)
    hcompare s hs hyP.2.2 d g Q hQ hc

end KnotHolonomy.ProofExecution20261113.OriginalEveryRetainedPhysicalAnchorActionPassesToTheActualNormalizedChartOverAlmostEveryPoint

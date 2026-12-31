import KnotHolonomy.ProofExecution20261113.OriginalCompactPhysicalPairsAdmitOneClassicalComparisonInEitherPermittedTargetLift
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

namespace KnotHolonomy.ProofExecution20261113.OriginalAllLateOrientedComparisonsReadEveryOtherLiftSimultaneouslyAlmostEverywhere

universe u v

/-- Only the restriction of the chart map to the open ball is continuous.
The discarded part of that ball is open in the ambient source. -/
private theorem measurableComparisonRegion
    {X : Type u} [TopologicalSpace X]
    (B : Set E4) (hB : IsOpen B)
    (q : E4 → X) (hq : ContinuousOn q B)
    (A D : Set X) :
    MeasurableSet (B ∩ q ⁻¹' (closure A ∩ closure D)) := by
  let C := closure A ∩ closure D
  have hC : IsClosed C := isClosed_closure.inter isClosed_closure
  have hopen : IsOpen (B ∩ q ⁻¹' Cᶜ) :=
    hq.isOpen_inter_preimage hB hC.isOpen_compl
  have heq : B ∩ q ⁻¹' C = B \ (B ∩ q ⁻¹' Cᶜ) := by
    ext z
    constructor
    · rintro ⟨hz, hqz⟩
      exact ⟨hz, fun h => h.2 hqz⟩
    · rintro ⟨hz, hout⟩
      refine ⟨hz, ?_⟩
      by_contra h
      exact hout ⟨hz, h⟩
  change MeasurableSet (B ∩ q ⁻¹' C)
  rw [heq]
  exact hB.measurableSet.diff hopen.measurableSet

/-- Use the two representatives only at this pair of sample times.
The reading predicate still includes every possible target lift. -/
private theorem readComparisonOnBall
    (B D : Set E4)
    (hB : MeasurableSet B)
    (hZ : MeasurableSet (B ∩ D))
    (A C G₀ : E4 → SU2)
    (H : E4 → Matrix2)
    (R : E4 → SU2 → Prop)
    (δ : ℝ)
    (hsmall : ∀ z ∈ B ∩ D, ‖H z - 1‖ < δ)
    (hrep : ∀ᵐ z ∂(volume : Measure E4).restrict (B ∩ D),
      (∀ g, R z g ↔ g = G₀ z) ∧
      H z = (A z : Matrix2) * (G₀ z : Matrix2) * star (C z : Matrix2)) :
    ∀ᵐ z ∂(volume : Measure E4).restrict B,
      z ∈ D →
        ∃ g : SU2,
          ‖(A z : Matrix2) * (g : Matrix2) * star (C z : Matrix2) - 1‖ < δ ∧
          R z g := by
  apply (ae_restrict_iff' hB).2
  have hfull := (ae_restrict_iff' hZ).1 hrep
  refine hfull.mono ?_
  intro z hz hzB hzD
  have hzZ : z ∈ B ∩ D := ⟨hzB, hzD⟩
  obtain ⟨hread, heq⟩ := hz hzZ
  refine ⟨G₀ z, ?_, (hread (G₀ z)).2 rfl⟩
  have hb := hsmall z hzZ
  rw [heq] at hb
  exact hb

/-- Fix one precision and its common cutoff. The two lower bounds
are supplied only after both natural-number intersections. -/
private theorem allLateSamplePairs
    (ρ : Measure E4)
    (N : ℕ)
    (Q : ℕ → ℕ → E4 → Prop)
    (h : ∀ m ≥ N, ∀ n ≥ N, ∀ᵐ z ∂ρ, Q m n z) :
    ∀ᵐ z ∂ρ, ∀ m ≥ N, ∀ n ≥ N, Q m n z := by
  have hpairs : ∀ᵐ z ∂ρ, ∀ m n : ℕ, N ≤ m → N ≤ n → Q m n z := by
    apply ae_all_iff.2
    intro m
    apply ae_all_iff.2
    intro n
    by_cases hm : N ≤ m
    · by_cases hn : N ≤ n
      · exact (h m hm n hn).mono fun _ hz _ _ => hz
      · exact Eventually.of_forall fun _ _ hle => (hn hle).elim
    · exact Eventually.of_forall fun _ hle => (hm hle).elim
  exact hpairs.mono fun _ hz m hm n hn => hz m n hm hn

/-- The threshold can depend on the precision. There is no need to
choose representatives simultaneously as functions of the precision. -/
private theorem allPrecisionsOnBall
    (ρ : Measure E4)
    (D : Set E4)
    (U : ℕ → E4 → SU2)
    (R : ℕ → ℕ → E4 → SU2 → Prop)
    (h : ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ∀ᵐ z ∂ρ, z ∈ D →
          ∃ g : SU2,
            ‖(U m z : Matrix2) * (g : Matrix2) * star (U n z : Matrix2) - 1‖ < δ ∧
            R m n z g) :
    ∀ᵐ z ∂ρ, z ∈ D →
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          ∃ g : SU2,
            ‖(U m z : Matrix2) * (g : Matrix2) * star (U n z : Matrix2) - 1‖ < ε ∧
            R m n z g := by
  let δ := fun k : ℕ => 1 / ((k : ℝ) + 1)
  let Q := fun (k m n : ℕ) (z : E4) =>
    z ∈ D →
      ∃ g : SU2,
        ‖(U m z : Matrix2) * (g : Matrix2) * star (U n z : Matrix2) - 1‖ < δ k ∧
        R m n z g
  have hcount : ∀ᵐ z ∂ρ, ∀ k : ℕ,
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Q k m n z := by
    apply ae_all_iff.2
    intro k
    have hpos : 0 < δ k := by
      dsimp only [δ]
      positivity
    obtain ⟨N, hN⟩ := h (δ k) hpos
    have hpairs := allLateSamplePairs ρ N (Q k) hN
    exact hpairs.mono fun _ hz => ⟨N, hz⟩
  refine hcount.mono ?_
  intro z hz hzD ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hz k
  refine ⟨N, ?_⟩
  intro m hm n hn
  obtain ⟨g, hg, hr⟩ := hN m hm n hn hzD
  exact ⟨g, lt_trans hg hk, hr⟩

/-- Specialize the universal reading at a lift after fixing the source
point. This step needs no measure on the fiber of the chart. -/
private theorem lateReadingsAtEachLift
    {Γ : Type u} {X : Type v}
    (B : Set E4)
    (q : E4 → X) (x : X)
    (a : Γ → V) (b : Γ → E4 → V)
    (U : ℕ → SU2) (Y : ℕ → E4 → SU2)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ∃ g : SU2,
          ‖(U m : Matrix2) * (g : Matrix2) * star (U n : Matrix2) - 1‖ < ε ∧
          ∀ y ∈ B, q y = x →
            ∀ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
              (∀ γ, a γ = σ (b γ y)) →
              (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) →
              (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) →
              (∀ M N, T₂ (M * N) = T₂ M * T₂ N) →
              (g : Matrix2) = T₂ (star (Y m y : Matrix2) * (Y n y : Matrix2))) :
    ∀ y ∈ B, q y = x →
      SameLateRelativeReadings a (fun γ => b γ y) U (fun n => Y n y) := by
  intro y hy hxy ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  obtain ⟨g, hsmall, hread⟩ := hN m hm n hn
  exact ⟨g, hsmall, hread y hy hxy⟩

theorem the_actual_classical_comparisons_give_late_relative_readings_of_all_lifts_on_one_full_measure_set :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    {J₀ : Type v} [Countable J₀] (ζ : J₀ → ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (α : J₀ → E4 ≃ₜ E4) (U₁ : J₀ → ℕ → E4 → SU2)
    (ψ : ℕ → ℕ) (Ubase : J₀ → Set (Completion.Ambient disk)),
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
    let readFrame := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
      let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let obs := fun i (γ : ASDAdjoint.Section E) z => readFrame (ζ i) γ (α i z)
      let orient := fun i j => ∀ a : P, ζ i = .inl a → ∃ b : P, ζ j = .inl b
      let q₀ := fun i => proj (ζ i) ∘ α i
      let U := fun i => U₁ i ∘ ψ
      (∀ i, ContinuousOn (q₀ i) B₂) →
      SameClassicalCoreComparisons S ζ α U₁ ψ Ubase →
      ∀ i, ∀ᵐ z ∂(volume : Measure E4).restrict B₂,
        ∀ j, orient i j → q₀ i z ∈ closure (Ubase i) ∩ closure (Ubase j) →
          ∀ y ∈ B₂, q₀ j y = q₀ i z →
            SameLateRelativeReadings (fun γ => obs i γ z) (fun γ => obs j γ y)
              (fun n => U i n z) (fun n => U j n y) := by
  intro Knot disk ν omega S J₀ instCount ζ α U₁ ψ Ubase G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T proj readFrame B₂ obs orient q₀ U hcont hcore i
  classical
  have hB : IsOpen B₂ := Metric.isOpen_ball
  apply ae_all_iff.2
  intro j
  by_cases hor : orient i j
  · let D := q₀ i ⁻¹' (closure (Ubase i) ∩ closure (Ubase j))
    have hZ : MeasurableSet (B₂ ∩ D) :=
      measurableComparisonRegion B₂ hB (q₀ i) (hcont i) (Ubase i) (Ubase j)
    let R := fun (m n : ℕ) (z : E4) (g : SU2) =>
      ∀ y ∈ B₂, q₀ j y = q₀ i z →
        ∀ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
          (∀ γ, obs i γ z = σ (obs j γ y)) →
          (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) →
          (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) →
          (∀ M N, T₂ (M * N) = T₂ M * T₂ N) →
          (g : Matrix2) = T₂ (star (U j m y : Matrix2) * (U j n y : Matrix2))
    let S₀ : Finset J₀ := {i, j}
    have hi : i ∈ S₀ := Finset.mem_insert_self _ _
    have hj : j ∈ S₀ := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hp :
        ∀ δ : ℝ, 0 < δ →
          ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
            ∀ᵐ z ∂(volume : Measure E4).restrict B₂, z ∈ D →
              ∃ g : SU2,
                ‖(U i m z : Matrix2) * (g : Matrix2) * star (U i n z : Matrix2) - 1‖ < δ ∧
                R m n z g := by
      intro δ hδ
      obtain ⟨N, hN⟩ := hcore S₀ δ hδ
      refine ⟨N, ?_⟩
      intro m hm n hn
      obtain ⟨G₀, H, hbound, hrep⟩ := hN m hm n hn i hi j hj hor
      have hsmall : ∀ z ∈ B₂ ∩ D, ‖H z - 1‖ < δ :=
        fun z hz => (hbound z hz).2.1
      exact readComparisonOnBall B₂ D hB.measurableSet hZ
        (U i m) (U i n) G₀ H (R m n) δ hsmall hrep
    have hall := allPrecisionsOnBall
      ((volume : Measure E4).restrict B₂) D (U i) R hp
    refine hall.mono ?_
    intro z hz _ hzD
    exact lateReadingsAtEachLift B₂ (q₀ j) (q₀ i z)
      (fun γ => obs i γ z) (obs j)
      (fun n => U i n z) (U j) (hz hzD)
  · exact Eventually.of_forall fun _ h => (hor h).elim

end KnotHolonomy.ProofExecution20261113.OriginalAllLateOrientedComparisonsReadEveryOtherLiftSimultaneouslyAlmostEverywhere

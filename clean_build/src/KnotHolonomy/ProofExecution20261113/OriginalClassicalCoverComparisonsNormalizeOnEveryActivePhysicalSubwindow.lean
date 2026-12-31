import KnotHolonomy.ProofExecution20261113.OriginalActiveChartReadingsGiveAUniqueNormalizedComparisonAtEachAnchor
import KnotHolonomy.ProofExecution20261113.OriginalCompactPhysicalPairsAdmitOneClassicalComparisonInEitherPermittedTargetLift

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

namespace KnotHolonomy.ProofExecution20261113.OriginalClassicalCoverComparisonsNormalizeOnEveryActivePhysicalSubwindow

universe u v

private theorem rightFrameMatrix (g : SU2) :
    ((g⁻¹ : SU2) : Matrix2) = star (g : Matrix2) := by
  have hl : ((g⁻¹ : SU2) : Matrix2) * (g : Matrix2) = 1 := by
    change ((g⁻¹ * g : SU2) : Matrix2) = 1
    exact congrArg (fun u : SU2 => (u : Matrix2)) (inv_mul_cancel g)
  have hr : (g : Matrix2) * star (g : Matrix2) = 1 :=
    Unitary.mul_star_self_of_mem g.property.1
  exact left_inv_eq_right_inv hl hr

theorem one_common_index_normalizes_the_actual_active_gauge_readings_on_every_subwindow_of_the_selected_finite_family :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    {J₀ : Type v} (ζ : J₀ → ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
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
      let Z := fun i j => B₂ ∩ q₀ i ⁻¹' (closure (Ubase i) ∩ closure (Ubase j))
      let U := fun i => U₁ i ∘ ψ
      let e := S4StereographicMetric.basis
      let Reads := fun i j m n (z : E4) (g : SU2) =>
        ∀ y ∈ B₂, q₀ j y = q₀ i z →
        ∀ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
          (∀ γ, obs i γ z = σ (obs j γ y)) →
          (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) →
          (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) →
          (∀ M N, T₂ (M * N) = T₂ M * T₂ N) →
          (g : Matrix2) = T₂ (star (U j m y : Matrix2) * (U j n y : Matrix2))
      SameClassicalCoreComparisons S ζ α U₁ ψ Ubase →
      ∀ {ι : Type} [Fintype ι] (σ : ι → J₀) (C₀ : ℝ), 0 ≤ C₀ →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀, ∀ i₀ : ι,
      let i := σ i₀
      let L := U i m
      let R := fun z => (U i n z)⁻¹
      let P := fun k => Reads i (σ k) m n
      ∀ (W : Set E4) (w : ι → E4 → ℝ),
      let μ₀ := (volume : Measure E4).restrict W
      let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
      IsOpen W →
      (∀ k, ContDiffOn ℝ ∞ (w k) W ∧ ∀ x ∈ W, 0 ≤ w k x ∧ w k x ≤ 1 ∧
        ‖fderiv ℝ (w k) x‖ ≤ C₀) →
      (∀ x ∈ W, (∑ k, w k x) = 1 ∧ (∑ k, fderiv ℝ (w k) x) = 0) →
      (∀ k, (∀ x ∈ W, w k x = 0) ∨ (orient i (σ k) ∧ W ⊆ Z i (σ k))) →
      ∃ (Q H : E4 → Matrix2),
        ContDiffOn ℝ 1 (N ∘ H) W ∧
        (∀ x ∈ W, 0 < (H x).det.re ∧ N (H x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          ‖N (H x) - 1‖ < ε ∧ ∀ k, ‖fderiv ℝ (N ∘ H) x (e k)‖ < ε) ∧
        ∀ᵐ x ∂μ₀,
          (∀ i, w i x ≠ 0 → ∃! g, P i x g) ∧
          (∀ U : ι → SU2, (∀ i, w i x ≠ 0 → P i x (U i)) →
            Q x = ∑ i, w i x • (U i : Matrix2)) ∧
          H x = (L x : Matrix2) * Q x * (R x : Matrix2) ∧
          0 < (Q x).det.re ∧ N (Q x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          N (H x) = (L x : Matrix2) * N (Q x) * (R x : Matrix2) ∧
          N (Q x) = star (L x : Matrix2) * N (H x) * star (R x : Matrix2) := by
  intro Knot disk ν omega S J₀ ζ α U₁ ψ Ubase
  intro G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P'
  letI : MeasurableSpace P' := borel _
  intro I' C' χ' T proj readFrame B₂ obs orient q₀ Z U e Reads
  intro hcore ι inst σ C₀ hC ε hε
  obtain ⟨δ, hδ, hnormalize⟩ :=
    exactly_the_active_quotient_readings_determine_the_same_weighted_gauge_and_its_small_classical_comparison
      (ι := ι) C₀ hC ε hε
  let S₀ : Finset J₀ := Finset.univ.image σ
  have hmem : ∀ k, σ k ∈ S₀ := by
    intro k
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  unfold SameClassicalCoreComparisons at hcore
  obtain ⟨N₀, hlate⟩ := hcore S₀ δ hδ
  refine ⟨N₀, ?_⟩
  intro m hm n hn i₀ i L R P W w μ₀ N hW hw hpartition hactive
  refine hnormalize W w P L R hW hw hpartition ?_
  intro k
  rcases hactive k with hzero | ⟨horient, hsub⟩
  · exact Or.inl hzero
  obtain ⟨G₀, H, hsmall, hread⟩ :=
    hlate m hm n hn i (hmem i₀) (σ k) (hmem k) horient
  refine Or.inr ⟨G₀, H, ?_, ?_⟩
  · intro z hz
    exact hsmall z (hsub hz)
  · have hlocal := ae_restrict_of_ae_restrict_of_subset hsub hread
    filter_upwards [hlocal] with z hz
    refine ⟨hz.1, ?_⟩
    have hr : (R z : Matrix2) = star (U i n z : Matrix2) :=
      rightFrameMatrix (U i n z)
    rw [hr]
    exact hz.2

end KnotHolonomy.ProofExecution20261113.OriginalClassicalCoverComparisonsNormalizeOnEveryActivePhysicalSubwindow

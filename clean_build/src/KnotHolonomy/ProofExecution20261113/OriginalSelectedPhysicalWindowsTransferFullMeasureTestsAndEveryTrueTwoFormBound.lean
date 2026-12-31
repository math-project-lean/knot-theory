import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartsKeepExactLocalEnergyAndPhysicalComponentBounds
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalReadBoundsAllActualCoverComponentsOnCompactWindows
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall
import KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives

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
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ σ MetricField)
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
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
set_option maxRecDepth 49000
set_option maxHeartbeats 131000000
set_option synthInstance.maxSize 4096
open OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartsKeepExactLocalEnergyAndPhysicalComponentBounds KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart KnotHolonomy.ProofExecution20261113.OriginalPhysicalReadBoundsAllActualCoverComponentsOnCompactWindows KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
open private pull_rows_to_selected_ball from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 194000000
set_option maxRecDepth 58000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalWindowsTransferFullMeasureTestsAndEveryTrueTwoFormBound

universe u

private theorem scale_pair_bound
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (t B D : ℝ) (w : W) (hw : ‖w‖ ≤ 16 * B * D) :
    ‖t ^ 2 • w‖ ≤ (t ^ 2 * (16 * B)) * D := by
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg t), mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg t)

private theorem ordinary_tests :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (a : ASDGeometry.Complement S.completion)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ),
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
    let χ := extChartAt (𝓡 4) a
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
    let row := fun (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l])
    SameFullPhysicalInput S x F hG (.inl a) R σ₀ g A D →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ASDGeometry.Complement G → Prop, (∀ᵐ q ∂S.measure, p q) →
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict (Metric.closedBall (χ a) R),
      z ∈ U ∧ ∃ q : ASDGeometry.Complement G, χ.symm z = q ∧ p q ∧
        ∀ (Y : ASDClosedGraph.TwoForm E) (j l : Fin 4),
          ‖t ^ 2 • (∑ b : Fin 4, ∑ d : Fin 4, (P b j * P d l) • row Y z b d)‖ ≤
            M * ‖readOriginalFullCurvature S Y q‖ := by
  intro Knot disk ν omega S x F hG a R σ₀ g A D P t G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro χ T U row window
  refine Exists.elim window (fun ρ tail₀ => ?_)
  refine Exists.elim tail₀ (fun sgn tail₁ => ?_)
  refine Exists.elim tail₁ (fun gram tail₂ => ?_)
  refine Exists.elim tail₂ (fun r tail₃ => ?_)
  refine Exists.elim tail₃ (fun h tail₄ => ?_)
  refine Exists.elim tail₄ (fun k tail₅ => ?_)
  refine Exists.elim tail₅ (fun Fref ordinary => ?_)
  let K := Metric.closedBall (χ a) ρ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ U := ordinary.2.1
  have metric := ordinary.2.2.2
  have reference := metric.2.2.2.2
  have realization := reference.2.2
  have hR : R = ρ := realization.2.1
  obtain ⟨_, _, _, _, _, hcompact⟩ :=
    the_same_ordinary_physical_chart_keeps_its_exact_energy_and_all_linear_component_bounds
      S hG a
  obtain ⟨B, hB, components⟩ := (hcompact K hK hKU).2 P
  have htransfer :=
    (the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments
      S hG a K hK (fun _ hz => (hKU hz).1)).1
  refine ⟨t ^ 2 * (16 * B), mul_nonneg (sq_nonneg t) (mul_nonneg (by norm_num) hB), ?_⟩
  intro p hp
  rw [hR]
  filter_upwards [ae_restrict_mem hK.measurableSet, htransfer p hp] with z hz htest
  refine ⟨hKU hz, χ.symm z, rfl, htest, ?_⟩
  intro Y j l
  exact scale_pair_bound t B _ _ (components Y z _ hz le_rfl j l)

private theorem centered_tests :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (s : Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ),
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
    let C := S.atlas.charts s
    let c := C.chart.chart.symm (Completion.surfaceMap disk s)
    let row := fun (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0
    0 < ν →
    SameFullPhysicalInput S x F hG (.inr s) R σ₀ g A D →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ASDGeometry.Complement G → Prop, (∀ᵐ q ∂S.measure, p q) →
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict (Metric.closedBall c R),
      z ∈ atCover S s ∧ ∃ q : ASDGeometry.Complement G,
        (∃ hz : z ∈ atCover S s, ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩ = q) ∧ p q ∧
        ∀ (Y : ASDClosedGraph.TwoForm E) (j l : Fin 4),
          ‖t ^ 2 • (∑ b : Fin 4, ∑ d : Fin 4, (P b j * P d l) • row Y z b d)‖ ≤
            M * ‖readOriginalFullCurvature S Y q‖ := by
  intro Knot disk ν omega S x F hG s R σ₀ g A D P t G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro C c row hν window
  refine Exists.elim window (fun ρ radius => ?_)
  have hρ : 0 < ρ := radius.1
  have hπ : ρ < Real.pi := radius.2.1
  have hc : ASDGeometry.normalProjection c = 0 := radius.2.2.1
  let U := ASDGeometry.uniformizingSource G ν C.chart
  have hclosed : Metric.closedBall c ρ ⊆ U := radius.2.2.2.1
  refine Exists.elim radius.2.2.2.2 (fun sgn tail₀ => ?_)
  refine Exists.elim tail₀ (fun A' tail₁ => ?_)
  refine Exists.elim tail₁ (fun D' cover => ?_)
  have hR : R = ρ / 2 := cover.2.2.1
  let K := Metric.closedBall c (ρ / 2)
  let Ω := Metric.ball c ρ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKΩ : K ⊆ Ω := Metric.closedBall_subset_ball (half_lt_self hρ)
  obtain ⟨_, _, _, compact_bounds⟩ :=
    the_original_physical_read_controls_all_cover_components_uniformly_on_compact_windows
      S hG s ρ hν hρ hπ hclosed
  obtain ⟨B, hB, components⟩ := compact_bounds K P hK
  refine ⟨t ^ 2 * (16 * B), mul_nonneg (sq_nonneg t) (mul_nonneg (by norm_num) hB), ?_⟩
  intro p hp
  let d := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let η := ((volume : Measure (Model 4)).restrict Ω).withDensity (fun z => ENNReal.ofReal (d z))
  obtain ⟨_, hd, hpos, _, q, hq, hmap, hagree⟩ :=
    the_same_original_centered_cover_ball_has_its_actual_full_physical_packet
      S hG s c ρ hc hρ hclosed
  have hm : ∀ᵐ y ∂Measure.map q η, p y := by
    rw [hmap]
    exact ae_restrict_of_ae hp
  have hη : ∀ᵐ z ∂η, ∃ hz : z ∈ atCover S s,
      p (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩) := by
    filter_upwards [hagree, ae_of_ae_map hq.aemeasurable hm] with z hz htest
    obtain ⟨hz, _, heq⟩ := hz
    exact ⟨hz, heq ▸ htest⟩
  unfold η at hη
  rw [ae_withDensity_iff hd.continuous.measurable.ennreal_ofReal] at hη
  have htest : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K,
      ∃ hz : z ∈ atCover S s, p (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩) :=
    ae_mono (Measure.restrict_mono hKΩ le_rfl)
      (hη.mono fun z hz => hz (ENNReal.ofReal_pos.mpr (hpos z)).ne')
  rw [hR]
  filter_upwards [ae_restrict_mem hK.measurableSet, htest] with z hz hy
  obtain ⟨hmem, hpz⟩ := hy
  let y : ↥(atCover S s) := ⟨z,hmem⟩
  refine ⟨hmem, ASDAdjoint.coverPoint ν C.chart y, ⟨hmem, rfl⟩, hpz, ?_⟩
  intro Y j l
  have he (b d : Fin 4) : row Y z b d = actualOrdered S s Y y b d := by
    unfold row
    rw [dite_eq_left hmem]
  simp only [he]
  exact scale_pair_bound t B _ _ (components Y y _ hz le_rfl j l)

private theorem tests_on_the_whole_physical_window :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V)
    (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ),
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
    let ctr := Sum.elim (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a) a)
      (fun s => (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let dom := Sum.elim
      (fun a : ASDGeometry.Complement G =>
        let χ := extChartAt (𝓡 4) a
        let T := trivializationAt V (ASDAdjoint.Fiber E) a
        χ.target ∩ (χ.symm ⁻¹' T.baseSet))
      (fun s => atCover S s) i
    let read := fun (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (S4StereographicMetric.basis j)).ofLp a
    let FL := fun (Y : ASDClosedGraph.TwoForm E) z (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • read Y z a b
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    0 < ν →
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ASDGeometry.Complement G → Prop, (∀ᵐ q ∂S.measure, p q) →
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict (Metric.closedBall ctr R),
      z ∈ dom ∧ ∃ q : ASDGeometry.Complement G, above z q ∧ p q ∧
        ∀ (Y : ASDClosedGraph.TwoForm E) (j l : Fin 4),
          ‖t ^ 2 • FL Y z j l‖ ≤ M * ‖readOriginalFullCurvature S Y q‖ := by
  intro Knot disk ν omega S x F hG i R σ₀ g A D L t
  cases i with
  | inl a =>
    intro G
    let _ := G.ambientT2
    let _ := G.ambientCharts
    let _ := G.ambientManifold
    intro E J V
    let _ := J.fiberBundle
    let _ := J.vectorBundle
    let _ := J.smoothBundle
    let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
    intro ctr dom read P FL above _ window
    exact ordinary_tests S x F hG a R σ₀ g A D P t window
  | inr s =>
    intro G
    let _ := G.ambientT2
    let _ := G.ambientCharts
    let _ := G.ambientManifold
    intro E J V
    let _ := J.fiberBundle
    let _ := J.vectorBundle
    let _ := J.smoothBundle
    let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
    intro ctr dom read P FL above hν window
    exact centered_tests S x F hG s R σ₀ g A D P t hν window

theorem one_uniform_constant_controls_all_rescaled_components_over_the_original_physical_full_measure_set :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V)
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ)
    (ord ell : ℕ)
    (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → Model 4 → SU2) (as_ : ℕ → Fin 4 → X),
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
    let ctr := Sum.elim (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a) a)
      (fun s => (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let dom := Sum.elim
      (fun a : ASDGeometry.Complement G =>
        let χ := extChartAt (𝓡 4) a
        let T := trivializationAt V (ASDAdjoint.Fiber E) a
        χ.target ∩ (χ.symm ⁻¹' T.baseSet))
      (fun s => atCover S s) i
    let read := fun (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (S4StereographicMetric.basis j)).ofLp a
    let FL := fun (Y : ASDClosedGraph.TwoForm E) z (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • read Y z a b
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    0 < ν →
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr R) (Metric.ball ctr R) g A D L t α ρ vs Us as_ →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ASDGeometry.Complement G → Prop, (∀ᵐ q ∂S.measure, p q) →
    ∀ᵐ z ∂μ, α z ∈ dom ∧ α z ∈ Metric.ball ctr R ∧
      ∃ q : ASDGeometry.Complement G, above (α z) q ∧ p q ∧
        ∀ (Y : ASDClosedGraph.TwoForm E) (j l : Fin 4),
          ‖t ^ 2 • FL Y (α z) j l‖ ≤ M * ‖readOriginalFullCurvature S Y q‖ := by
  intro Knot disk ν omega S x F hG i R σ₀ g A D
    inst₂ inst₄ m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell L t α ρ vs Us as_ G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr dom read P FL above hν hw hgauge
  obtain ⟨M, hM, htests⟩ :=
    tests_on_the_whole_physical_window S x F hG i R σ₀ g A D L t hν hw
  obtain ⟨_, _, _, e, _, hα, _, hd, _, _, _, _, _, _, himage, _⟩ :=
    hgauge.2.2.2.2.2.2.2.2.2
  have hmap : MapsTo α Ball (Metric.ball ctr R) := by
    intro z hz
    rw [hα]
    exact himage ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  refine ⟨M, hM, ?_⟩
  intro p hp
  have hpull := pull_rows_to_selected_ball α ctr R hd hmap _ (htests p hp)
  filter_upwards [hpull] with z hz
  exact ⟨hz.2.1, hz.1, hz.2.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalWindowsTransferFullMeasureTestsAndEveryTrueTwoFormBound

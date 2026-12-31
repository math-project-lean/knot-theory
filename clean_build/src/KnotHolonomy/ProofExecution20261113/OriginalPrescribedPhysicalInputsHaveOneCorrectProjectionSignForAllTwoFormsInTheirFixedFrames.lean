import KnotHolonomy.ProofExecution20261113.OriginalOneActualOrientationReadsThePhysicalProjectionEverywhereOnBothKindsOfWindows
import KnotHolonomy.ProofExecution20261113.OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint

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
open OriginalOneActualOrientationReadsThePhysicalProjectionEverywhereOnBothKindsOfWindows

namespace KnotHolonomy.ProofExecution20261113.OriginalPrescribedPhysicalInputsHaveOneCorrectProjectionSignForAllTwoFormsInTheirFixedFrames

universe u

theorem on_the_original_physical_window_the_true_self_dual_part_is_the_same_signed_projection_in_the_given_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V) (L : Model 4 ≃L[ℝ] Model 4),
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
    let h := fun z => Pᵀ * (g z * P)
    let FL := fun (Y : ASDClosedGraph.TwoForm E) z (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • read Y z a b
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    P.det ≠ 0 →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∀ (Y : ASDClosedGraph.TwoForm E) z, z ∈ Metric.closedBall ctr R → z ∈ dom →
      ∀ p : Fin 6,
        ε • positiveProjectedPair (h z) (nativePairRead (FL Y z)) p +
          ((1 - ε) / 2) • nativePairRead (FL Y z) p =
        nativePairRead (FL (ASDClosedGraph.selfDualPart E S.metricData.metric Y) z) p := by
  intro Knot disk ν omega S x F hG i R σ₀ g A D L G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  obtain ⟨hOrd, hAxis⟩ :=
    each_fixed_linear_frame_has_one_true_projection_sign_for_all_fields_on_the_original_ordinary_or_axis_ball
      S hG
  cases i with
  | inl a =>
    intro ctr dom read P h FL hInput hP
    obtain ⟨r, sign, gram, ref, u, du, Fref, hr, hU, _, _, _, _, hmetric, _, _, _,
      hRadius, _, hg, _, _⟩ := hInput
    obtain ⟨ε, hε, hread⟩ := hOrd a r hr hU L hP
    refine ⟨ε, hε, ?_⟩
    intro Y z hz _ p
    rw [hRadius] at hz
    have ht := (hU hz).1
    unfold h
    rw [hg, hmetric z ht]
    exact hread Y z hz p
  | inr s =>
    intro ctr dom read P h FL hInput hP
    obtain ⟨r, hr, _, _, hU, sign, rows, derivatives, _, _, hRadius, _, hg, _, _⟩ := hInput
    obtain ⟨ε, hε, hread⟩ := hAxis s ctr r hr hU L hP
    refine ⟨ε, hε, ?_⟩
    intro Y z hz hdom p
    rw [hRadius] at hz
    have hz' : z ∈ Metric.ball ctr r :=
      Metric.closedBall_subset_ball (half_lt_self hr) hz
    have hw : z ∈ atCover S s := hdom
    let w : ↥(atCover S s) := ⟨z, hw⟩
    have hrow (B : ASDClosedGraph.TwoForm E) (j k : Fin 4) :
        read B z j k = actualOrdered S s B w j k := by
      change (if hm : z ∈ atCover S s then actualOrdered S s B ⟨z,hm⟩ j k else 0) = _
      rw [dite_eq_left hw]
    unfold h FL
    simp only [hg, hrow]
    exact hread Y w hz' p

end KnotHolonomy.ProofExecution20261113.OriginalPrescribedPhysicalInputsHaveOneCorrectProjectionSignForAllTwoFormsInTheirFixedFrames

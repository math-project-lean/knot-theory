import KnotHolonomy.ProofExecution20261113.OriginalPrescribedWeakPhysicalWindowsReadTheActualFullCurvatureInBothFrames
import KnotHolonomy.ProofExecution20261113.OriginalPrescribedPhysicalInputsHaveOneCorrectProjectionSignForAllTwoFormsInTheirFixedFrames
import KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualCurvatureEnergyDensity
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
open OriginalPrescribedWeakPhysicalWindowsReadTheActualFullCurvatureInBothFrames OriginalPrescribedPhysicalInputsHaveOneCorrectProjectionSignForAllTwoFormsInTheirFixedFrames
open KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualCurvatureEnergyDensity
open KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives

namespace KnotHolonomy.ProofExecution20261113.OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall

universe u

private theorem pull_rows_to_selected_ball
    (α : Model 4 ≃ₜ Model 4) (c : Model 4) (R : ℝ)
    (hd : ContDiff ℝ ∞ α.symm) (hm : MapsTo α Ball (Metric.ball c R))
    (Q : Model 4 → Prop)
    (hQ : ∀ᵐ y ∂(volume : Measure (Model 4)).restrict (Metric.closedBall c R), Q y) :
    ∀ᵐ z ∂μ, α z ∈ Metric.ball c R ∧ Q (α z) := by
  let N := {y | ¬ (y ∈ Metric.closedBall c R → Q y)}
  have hnull : (volume : Measure (Model 4)) N = 0 :=
    ae_iff.mp ((ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mp hQ)
  have hdiff : DifferentiableOn ℝ α.symm N :=
    (hd.differentiable (by simp)).differentiableOn
  have hbad : (volume : Measure (Model 4)) (α.symm '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hnull
  unfold μ
  apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
  apply ae_iff.mpr
  refine measure_mono_null ?_ hbad
  intro z hz
  refine ⟨α z, ?_, α.symm_apply_apply z⟩
  change ¬ (α z ∈ Metric.closedBall c R → Q (α z))
  change ¬ (z ∈ Ball → α z ∈ Metric.ball c R ∧ Q (α z)) at hz
  intro hu
  apply hz
  intro hball
  have hy := hm hball
  exact ⟨hy, hu (Metric.ball_subset_closedBall hy)⟩

private theorem full_input_gram_positive
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V)
    (hw : SameFullPhysicalInput S x F hG i R σ₀ g A D) (z : Model 4) :
    (g z).PosDef := by
  cases i with
  | inl a =>
    obtain ⟨r, sign, gram, ref, v, dv, Fref, _, _, _, _, hpos, _, _, _, _, _,
      _, _, hg, _, _⟩ := hw
    rw [hg]
    exact hpos z
  | inr s =>
    obtain ⟨r, _, _, _, _, sign, rows, derivatives, _, _, _, _, hg, _, _⟩ := hw
    rw [hg]
    exact CFCMetricReadout.metricGram_posDef
      (actualCoverSmoothMetric ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hG.metric.2.1.2.1 s)) z

theorem one_fixed_sign_on_the_selected_ball_identifies_all_actual_signed_rows_with_the_self_dual_field :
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
    let h := fun z => Pᵀ * (g z * P)
    let FL := fun (Y : ASDClosedGraph.TwoForm E) z (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • read Y z a b
    let VA := fun n (z : Model 4) (j : Fin 4) => ∑ a : Fin 4, P a j • A n a (α z)
    let VJ := fun n (z : Model 4) (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • D n a b (α z)
    let H := fun n z => nativePairRead (curvatureRow (VA n z) (VJ n z))
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr R) (Metric.ball ctr R) g A D L t α ρ vs Us as_ →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∀ n, ∀ᵐ z ∂μ, α z ∈ dom ∧ α z ∈ Metric.ball ctr R ∧
      ∀ p : Fin 6,
        ε • positiveProjectedPair (h (α z)) (H n z) p + ((1 - ε) / 2) • H n z p =
          nativePairRead (FL (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) (α z)) p := by
  intro Knot disk ν omega S x F hG i R σ₀ g A D _ _ m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
    ord ell L t α ρ vs Us as_ G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr dom read P h FL VA VJ H hF hw hgauge
  have horient : 0 < σ₀ * P.det := hgauge.1
  have hdet : P.det ≠ 0 := by
    intro he
    rw [he, mul_zero] at horient
    exact (lt_irrefl _ horient)
  obtain ⟨ε, hε, hproject⟩ :=
    on_the_original_physical_window_the_true_self_dual_part_is_the_same_signed_projection_in_the_given_frame
      S x F hG i R σ₀ g A D L hw hdet
  refine ⟨ε, hε, ?_⟩
  obtain ⟨M, _, _, e, _, hα, _, hd, _, _, _, _, _, _, himage, _⟩ :=
    hgauge.2.2.2.2.2.2.2.2.2
  have hmap : MapsTo α Ball (Metric.ball ctr R) := by
    intro z hz
    rw [hα]
    exact himage ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  intro n
  have hraw :=
    the_exact_prescribed_weak_jets_recover_the_same_original_curvature_almost_everywhere_on_each_whole_ball
      S x F hG i R σ₀ g A D hF hw n
  have hpull := pull_rows_to_selected_ball α ctr R hd hmap _ hraw
  filter_upwards [hpull] with z hz
  obtain ⟨hball, hdom, hrow⟩ := hz
  refine ⟨hdom, hball, ?_⟩
  have hpos := full_input_gram_positive S x F hG i R σ₀ g A D hw (α z)
  have hlinear :=
    (the_actual_linear_pullback_preserves_the_ordered_curvature_contraction_and_density
      (g (α z)) P (fun a => A n a (α z)) (fun a b => D n a b (α z)) hpos hdet).2.1
  have hmatrix : curvatureRow (VA n z) (VJ n z) = FL (F n) (α z) := by
    funext j l
    refine (hlinear j l).trans ?_
    unfold FL
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [hrow a b]
  have hpair : H n z = nativePairRead (FL (F n) (α z)) :=
    congrArg nativePairRead hmatrix
  rw [hpair]
  exact hproject (F n) (α z) (Metric.ball_subset_closedBall hball) hdom

end KnotHolonomy.ProofExecution20261113.OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall

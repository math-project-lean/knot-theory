import KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalWindowsTransferFullMeasureTestsAndEveryTrueTwoFormBound
import KnotHolonomy.ProofExecution20261113.OriginalEveryZeroTraceAllowsSimultaneousDiagonalActualCurvatureControl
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

open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalSelectedPhysicalWindowsTransferFullMeasureTestsAndEveryTrueTwoFormBound OriginalEveryZeroTraceAllowsSimultaneousDiagonalActualCurvatureControl
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 560000000
set_option maxRecDepth 103000
set_option synthInstance.maxHeartbeats 4780000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualZeroTraceDeterminesAllSixteenGaugedEntriesFromTheBodyAndTimedLimits

universe u

private theorem identify_entry
    {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : H →L[ℝ] K) (f : H) (a w : ℕ → H) (d : ℕ → ℕ) (r b c : K)
    (hd : Tendsto d atTop atTop)
    (hz : Tendsto (fun j => f + (a (d j) + w (d j))) atTop (𝓝 0))
    (hf : T f = r)
    (ha : Tendsto (fun j => T (a j)) atTop (𝓝 b))
    (hw : Tendsto (fun j => T (w j)) atTop (𝓝 c)) :
    r = -(b + c) := by
  have h : Tendsto (fun j => T (f + (a (d j) + w (d j)))) atTop (𝓝 (T 0)) :=
    (T.continuous.tendsto 0).comp hz
  have h₀ : Tendsto (fun j => r + (T (a (d j)) + T (w (d j)))) atTop (𝓝 0) := by
    simpa only [map_zero, map_add, hf] using h
  have hr : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
  have he : r + (b + c) = 0 :=
    tendsto_nhds_unique (hr.add ((ha.add hw).comp hd)) h₀
  exact eq_neg_of_add_eq_zero_left he

theorem on_the_same_physical_lift_the_two_actual_limits_sum_to_the_negative_gauged_self_dual_entry :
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
    let read := fun (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let proj := Sum.elim
      (fun (p : ASDGeometry.Complement G) (z : Model 4) => ((extChartAt (𝓡 4) p).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart) i
    let q := proj ∘ α
    0 < ν →
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr R) (Metric.ball ctr R) g A D L t α ρ vs Us as_ →
    ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ («Π₀» : FamilyAt Knot) (grad : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
      (Ω : ActualCore S → Coefficients → PhysicalBodyRead S)
      (b : Coefficients) (a : ℕ → ℕ → ActualCore S)
      (y : ℕ → ℕ → EquationSpace S)
      (Fc W : ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle),
      (∀ j, actualFullZeroTrace S «Π₀» grad path γ ε C M L B Ω b
        (x j) (a j) (y j) (Fc j) (W j)) →
      (∀ j, sameNativeWeakCurvature S (x j) (F j)) →
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (s : ℕ → ℕ) (u₀ : ℕ → (Model 4) → SU2) (k l : Fin 4)
      (U : Set (Model 4)) (J₀ : ℕ → (Model 4) → ActualReadVector →L[ℝ] V) (A₁ A₂ : ℕ → (Model 4) → V),
    U ⊆ Ball → MeasurableSet U →
    (∀ z ∈ U, ∀ p : ASDGeometry.Complement G, q z = p.val → ∀ n,
      ∀ Y : ASDClosedGraph.TwoForm E,
        J₀ n z (readOriginalFullCurvature S Y p) = actualAd (u₀ n z) (read Y (α z) k l)) →
    (∀ᵐ p ∂S.measure, ∀ z ∈ U, q z = p.val → ∀ n,
      Tendsto (fun j => J₀ n z (Ω (a (s n) j) b p)) atTop (𝓝 (A₁ n z))) →
    (∀ᵐ p ∂S.measure, ∀ z ∈ U, q z = p.val → ∀ n,
      Tendsto (fun j => actualAd (u₀ n z) (read (plus (W (s n) j)) (α z) k l))
        atTop (𝓝 (A₂ n z))) →
    ∀ n, (fun z => actualAd (u₀ n z) (read (plus (F (s n))) (α z) k l))
      =ᵐ[(volume : Measure (Model 4)).restrict U] fun z => -(A₁ n z + A₂ n z) := by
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
  intro ctr read proj q hν hw hgauge hnormal hflat hframes
    «Π₀» grad path γ ε C M L' B Ω b a y Fc W htrace hweak plus
    s u₀ k l U J₀ A₁ A₂ hU hmeas hread hbody htimed n
  obtain ⟨N, hN⟩ :=
    all_sufficiently_far_core_choices_have_vanishing_pointwise_total_error_for_the_actual_sequence
      S hν hG hnormal hflat hframes «Π₀» grad path γ ε C M L' B Ω b
      (fun _ => x (s n)) (fun _ => a (s n)) (fun _ => y (s n))
      (fun _ => Fc (s n)) (fun _ => W (s n)) (fun _ => F (s n))
      (fun _ => htrace (s n)) (fun _ => hweak (s n)) (fun _ => 1) (fun _ => zero_lt_one)
  let d : ℕ → ℕ := fun j => max (N j) j
  have hd : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun j => le_max_right (N j) j) tendsto_id
  have hz := (hN d (fun j => le_max_left (N j) j)).2
  obtain ⟨_, _, transfer⟩ :=
    one_uniform_constant_controls_all_rescaled_components_over_the_original_physical_full_measure_set
      S x F hG i R σ₀ g A D m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
      L t α ρ vs Us as_ hν hw hgauge
  have hpull := transfer _ (hz.and (hbody.and htimed))
  have hle : (volume : Measure (Model 4)).restrict U ≤ μ := Measure.restrict_mono hU le_rfl
  filter_upwards [ae_restrict_mem hmeas, hpull.filter_mono (ae_mono hle)] with z hzU htest
  obtain ⟨_, _, p, habove, ⟨hzero, h₁, h₂⟩, _⟩ := htest
  have hproj : q z = p.val := by
    change proj (α z) = p.val
    unfold proj
    cases i with
    | inl r =>
      exact congrArg Subtype.val (show (extChartAt (𝓡 4) r).symm (α z) = p from habove)
    | inr r =>
      obtain ⟨hr, he⟩ := habove
      exact congrArg Subtype.val he
  refine identify_entry (J₀ n z) (readOriginalFullCurvature S (plus (F (s n))) p)
    (fun j => Ω (a (s n) j) b p)
    (fun j => readOriginalFullCurvature S (plus (W (s n) j)) p)
    d _ _ _ hd hzero (hread z hzU p hproj n _) (h₁ z hzU hproj n) ?_
  exact (h₂ z hzU hproj n).congr' (Eventually.of_forall fun j =>
    (hread z hzU p hproj n (plus (W (s n) j))).symm)

end KnotHolonomy.ProofExecution20261113.OriginalTheActualZeroTraceDeterminesAllSixteenGaugedEntriesFromTheBodyAndTimedLimits

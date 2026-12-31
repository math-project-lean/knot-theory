import KnotHolonomy.ProofExecution20261113.OriginalVanishingPhysicalSelfDualReadsSupplyZeroSignedForcingJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
open OriginalOrdinaryAndCenteredCoverGaugesReadOneActualPhysicalSequence
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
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
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalOrdinaryAndAxisGaugesFitAllTheActualPrescribedNeighborhoods OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalSelectedPhysicalWindowsTransferFullMeasureTestsAndEveryTrueTwoFormBound
open OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall
open private vanishing_from_full_measure_tests from
  KnotHolonomy.ProofExecution20261113.OriginalVanishingPhysicalSelfDualReadsSupplyZeroSignedForcingJets

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSignAndTheSameActualWeakJetsSurviveRestrictionToTheCenteredBall

universe u

-- Multiplying the projection by two recovers the unnormalised equation.
-- The two cases concern the one sign supplied for the entire sequence.
private theorem twice_positive (x y : V) :
    (2 : ℝ) • ((1 : ℝ) • ((1 / 2 : ℝ) • (x + y)) +
      ((1 - (1 : ℝ)) / 2) • x) = x + (1 : ℝ) • y := by
  rw [one_smul, sub_self, zero_div, zero_smul, add_zero, smul_smul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul]

private theorem twice_negative (x y : V) :
    (2 : ℝ) • ((-1 : ℝ) • ((1 / 2 : ℝ) • (x + y)) +
      ((1 - (-1 : ℝ)) / 2) • x) = x + (-1 : ℝ) • y := by
  rw [show (1 - (-1 : ℝ)) / 2 = 1 by norm_num, one_smul,
    neg_one_smul ℝ, smul_add, smul_neg, smul_smul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, two_smul ℝ, neg_one_smul ℝ]
  abel

private theorem twice_signed_projection
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (g : Matrix (Fin 4) (Fin 4) ℝ) (B : PairValues) (p : Fin 6) :
    (2 : ℝ) • (ε • positiveProjectedPair g B p + ((1 - ε) / 2) • B p) =
      B p + ε • (∑ q : Fin 6, physicalHodgeCoefficient g p q • B q) := by
  unfold positiveProjectedPair
  rcases hε with rfl | rfl
  · exact twice_positive _ _
  · exact twice_negative _ _

-- Dilation acts on every column in the physical Hodge matrix.
private theorem scale_hodge_row
    (r : ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) (B : PairValues) (p : Fin 6) :
    r • (∑ q : Fin 6, physicalHodgeCoefficient g p q • B q) =
      ∑ q : Fin 6, physicalHodgeCoefficient g p q • (r • B q) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro q _
  exact smul_comm r (physicalHodgeCoefficient g p q) (B q)

private theorem scaled_signed_equation
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (t : ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ)
    (B Y : PairValues) (p : Fin 6)
    (heq : ε • positiveProjectedPair g B p + ((1 - ε) / 2) • B p = Y p)
    (hzero : t ^ 2 • Y p = 0) :
    t ^ 2 • B p + ε • (∑ q : Fin 6,
      physicalHodgeCoefficient g p q • (t ^ 2 • B q)) = 0 := by
  calc
    _ = t ^ 2 • (B p + ε • (∑ q : Fin 6,
        physicalHodgeCoefficient g p q • B q)) := by
      rw [smul_add, smul_comm (t ^ 2) ε, scale_hodge_row (t ^ 2) g B p]
    _ = t ^ 2 • ((2 : ℝ) • Y p) := by
      rw [← twice_signed_projection ε hε g B p, heq]
    _ = 0 := by
      rw [smul_comm (t ^ 2) (2 : ℝ), hzero, smul_zero]

-- Use the selected input rows before the gauge transformation.  Both
-- components are read along the same affine chart, with no new choice of X.
set_option maxHeartbeats 5000000 in
private theorem selected_input_rows
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ) (ord ell : ℕ) (σ₀ : ℝ)
    (ctr : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (D : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X)
    (hselected : SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
      ord ell σ₀ ctr K U g A D L t α ρ vs Us as_) :
    let P : Matrix (Fin 4) (Fin 4) ℝ :=
      fun a j => (L (S4StereographicMetric.basis j)).ofLp a
    let VA := fun n (z : E4) (j : Fin 4) =>
      ∑ a : Fin 4, P a j • A n a (α z)
    let VJ := fun n (z : E4) (k j : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a k * P b j) • D n a b (α z)
    ∃ Axs : ℕ → Fin 4 → X, ∀ n,
      (∀ j, (fun z => (Axs n j).val.1 z) =ᵐ[μ] fun z => t • VA n z j) ∧
      (∀ k j, (fun z => (Axs n j).val.2 k z) =ᵐ[μ] fun z => t ^ 2 • VJ n z k j) := by
  intro P VA VJ
  obtain ⟨_M, _, _, _e, _, hα, _, _, _, _, _, _, _, _, _, hmetric⟩ :=
    hselected.2.2.2.2.2.2.2.2.2
  obtain ⟨_g, _G, _d, _normal, _, _, _, _, _, Axs, _Fs, _as₄, hrows, _⟩ := hmetric
  refine ⟨Axs, ?_⟩
  intro n
  constructor
  · intro j
    unfold VA
    rw [hα]
    exact (hrows n).1 j
  · intro k j
    unfold VJ
    rw [hα]
    exact (hrows n).2.1 k j


-- The two full-measure conditions need only be intersected for fixed n.
-- All six entries use that same intersection and the original global sign.
private theorem equation_on_the_same_ball
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (t : ℝ) (α : E4 ≃ₜ E4) (h : MetricField)
    (dom window : Set E4) (H Y : ℕ → E4 → PairValues)
    (hproject : ∀ n, ∀ᵐ z ∂μ, α z ∈ dom ∧ α z ∈ window ∧
      ∀ p : Fin 6,
        ε • positiveProjectedPair (h (α z)) (H n z) p + ((1 - ε) / 2) • H n z p =
          Y n z p)
    (hvanish : ∀ n, ∀ᵐ z ∂μ, ∀ p : Fin 6, t ^ 2 • Y n z p = 0) :
    ∀ n, ∀ᵐ z ∂μ, ∀ p : Fin 6,
      t ^ 2 • H n z p + ε • (∑ q : Fin 6,
        physicalHodgeCoefficient (h (α z)) p q • (t ^ 2 • H n z q)) = 0 := by
  intro n
  filter_upwards [hproject n, hvanish n] with z hz hy
  intro p
  exact scaled_signed_equation ε hε t (h (α z)) (H n z) (Y n z) p
    (hz.2.2 p) (hy p)

set_option maxHeartbeats 9000000 in
theorem one_physical_sign_and_the_same_actual_weak_jets_survive_restriction_to_the_centered_ball :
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
    let adj := S.adjoint
    letI := adj.fiberBundle
    letI := adj.vectorBundle
    letI := adj.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let ctr := Sum.elim (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a) a)
      (fun s => (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (S4StereographicMetric.basis j)).ofLp a
    let h := fun z => Pᵀ * (g z * P)
    let VA := fun n (z : Model 4) (j : Fin 4) => ∑ a : Fin 4, P a j • A n a (α z)
    let VJ := fun n (z : Model 4) (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • D n a b (α z)
    let H := fun n z => nativePairRead (curvatureRow (VA n z) (VJ n z))
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    0 < ν →
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr R) (Metric.ball ctr R) g A D L t α ρ vs Us as_ →
    ∀ Ω : Set (ASDGeometry.Complement G),
    (∀ z ∈ Ball, ∀ q, above (α z) q → q ∈ Ω) →
    (∀ n, ∀ᵐ q ∂S.measure, q ∈ Ω →
      readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q = 0) →
    ∃ ε : ℝ, |ε| = 1 ∧
      (∀ n, ∀ᵐ z ∂μ, ∀ p : Fin 6,
        t ^ 2 • H n z p + ε • (∑ q : Fin 6,
          physicalHodgeCoefficient (h (α z)) p q • (t ^ 2 • H n z q)) = 0) ∧
      ∃ Axs : ℕ → Fin 4 → X, ∀ n,
        (∀ j, (fun z => (Axs n j).val.1 z) =ᵐ[μ] fun z => t • VA n z j) ∧
        (∀ k j, (fun z => (Axs n j).val.2 k z) =ᵐ[μ] fun z => t ^ 2 • VJ n z k j) := by
  intro Knot disk ν omega S x F hG i R σ₀ g A D _ _ m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
    ord ell L t α ρ vs Us as_ G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E adj
  let _ := adj.fiberBundle
  let _ := adj.vectorBundle
  let _ := adj.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr P h VA VJ H above hν hF hfull hselected Ω hΩ hzero
  let V := ASDAdjoint.AdjointModel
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
  let FL := fun (Y : ASDClosedGraph.TwoForm E) z (j l : Fin 4) =>
    ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • read Y z a b
  let Y := fun n z =>
    nativePairRead (FL (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) (α z))
  obtain ⟨ε, hε, hproject⟩ :=
    one_fixed_sign_on_the_selected_ball_identifies_all_actual_signed_rows_with_the_self_dual_field
      S x F hG i R σ₀ g A D m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
      L t α ρ vs Us as_ hF hfull hselected
  have hvanish : ∀ n, ∀ᵐ z ∂μ, ∀ p : Fin 6, t ^ 2 • Y n z p = 0 :=
    vanishing_from_full_measure_tests S.measure (readOriginalFullCurvature S) FL
      (fun n => ASDClosedGraph.selfDualPart E S.metricData.metric (F n))
      t α dom (Metric.ball ctr R) above Ω hΩ hzero
      (one_uniform_constant_controls_all_rescaled_components_over_the_original_physical_full_measure_set
        S x F hG i R σ₀ g A D m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
        L t α ρ vs Us as_ hν hfull hselected)
  refine ⟨ε, ?_, ?_, ?_⟩
  · rcases hε with rfl | rfl
    · exact abs_one
    · rw [abs_neg, abs_one]
  · exact equation_on_the_same_ball ε hε t α h dom (Metric.ball ctr R) H Y
      hproject hvanish
  · exact selected_input_rows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
      σ₀ ctr (Metric.closedBall ctr R) (Metric.ball ctr R) g A D L t α ρ vs Us as_
      hselected

private theorem checkedExpected :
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
    let adj := S.adjoint
    letI := adj.fiberBundle
    letI := adj.vectorBundle
    letI := adj.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let ctr := Sum.elim (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a) a)
      (fun s => (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (S4StereographicMetric.basis j)).ofLp a
    let h := fun z => Pᵀ * (g z * P)
    let VA := fun n (z : Model 4) (j : Fin 4) => ∑ a : Fin 4, P a j • A n a (α z)
    let VJ := fun n (z : Model 4) (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • D n a b (α z)
    let H := fun n z => nativePairRead (curvatureRow (VA n z) (VJ n z))
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    0 < ν →
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr R) (Metric.ball ctr R) g A D L t α ρ vs Us as_ →
    ∀ Ω : Set (ASDGeometry.Complement G),
    (∀ z ∈ Ball, ∀ q, above (α z) q → q ∈ Ω) →
    (∀ n, ∀ᵐ q ∂S.measure, q ∈ Ω →
      readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q = 0) →
    ∃ ε : ℝ, |ε| = 1 ∧
      (∀ n, ∀ᵐ z ∂μ, ∀ p : Fin 6,
        t ^ 2 • H n z p + ε • (∑ q : Fin 6,
          physicalHodgeCoefficient (h (α z)) p q • (t ^ 2 • H n z q)) = 0) ∧
      ∃ Axs : ℕ → Fin 4 → X, ∀ n,
        (∀ j, (fun z => (Axs n j).val.1 z) =ᵐ[μ] fun z => t • VA n z j) ∧
        (∀ k j, (fun z => (Axs n j).val.2 k z) =ᵐ[μ] fun z => t ^ 2 • VJ n z k j) := one_physical_sign_and_the_same_actual_weak_jets_survive_restriction_to_the_centered_ball.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSignAndTheSameActualWeakJetsSurviveRestrictionToTheCenteredBall

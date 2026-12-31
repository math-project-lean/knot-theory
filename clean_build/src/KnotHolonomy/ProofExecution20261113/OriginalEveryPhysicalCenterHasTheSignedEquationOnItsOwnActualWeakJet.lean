import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSignAndTheSameActualWeakJetsSurviveRestrictionToTheCenteredBall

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
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (weakJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalOnePhysicalSignAndTheSameActualWeakJetsSurviveRestrictionToTheCenteredBall

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalCenterHasTheSignedEquationOnItsOwnActualWeakJet

universe u

private theorem scaled_bracket (t : ℝ) (v w : V) :
    bracket (t • v) (t • w) = t ^ 2 • bracket v w := by
  have hright : bracket (t • v) (t • w) = t • bracket (t • v) w :=
    map_smul (bracket (t • v)) t w
  have hleft : bracket (t • v) w = t • bracket v w :=
    map_smul (bracket.flip w) t v
  rw [hright, hleft, smul_smul, pow_two]

private theorem curvature_of_scaled_rows
    (t : ℝ) (A : Fin 4 → V) (D : Fin 4 → Fin 4 → V)
    (a : Fin 4 → V) (d : Fin 4 → Fin 4 → V)
    (ha : ∀ j, a j = t • A j) (hd : ∀ k j, d k j = t ^ 2 • D k j) :
    nativePairRead (curvatureRow a d) =
      fun p => t ^ 2 • nativePairRead (curvatureRow A D) p := by
  funext p
  unfold nativePairRead curvatureRow
  rw [ha, ha, hd, hd, scaled_bracket, smul_add, smul_sub]

private theorem weak_of_trace_graph
    [Fact (1 ≤ (2 : ℝ≥0∞))]
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (htr : actualTraceGraph X tr) (a : X) : weakJet a.val := by
  have ha : a.val ∈ (X : Set (Jet 2)) := a.property
  rw [htr.1] at ha
  exact ha

private theorem signed_equation_of_actual_rows
    (ε t : ℝ) (g : MetricField) (A : E4 → Fin 4 → V)
    (D : E4 → Fin 4 → Fin 4 → V) (J : Fin 4 → Jet 2)
    (ha : ∀ j, (fun z => (J j).1 z) =ᵐ[μ] fun z => t • A z j)
    (hd : ∀ k j, (fun z => (J j).2 k z) =ᵐ[μ] fun z => t ^ 2 • D z k j)
    (heq : ∀ᵐ z ∂μ, ∀ p : Fin 6,
      t ^ 2 • nativePairRead (curvatureRow (A z) (D z)) p +
        ε • (∑ q : Fin 6, physicalHodgeCoefficient (g z) p q •
          (t ^ 2 • nativePairRead (curvatureRow (A z) (D z)) q)) = 0) :
    ∀ᵐ z ∂μ,
      let K := nativePairRead (curvatureRow (fun j => (J j).1 z)
        (fun k j => (J j).2 k z))
      ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
        physicalHodgeCoefficient (g z) p q • K q) = 0 := by
  have hA : ∀ᵐ z ∂μ, ∀ j, (J j).1 z = t • A z j :=
    ae_all_iff.mpr ha
  have hD : ∀ᵐ z ∂μ, ∀ k j, (J j).2 k z = t ^ 2 • D z k j :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr (hd k)
  filter_upwards [hA, hD, heq] with z hz hdZ hsign
  intro K p
  have hk : K = fun q => t ^ 2 • nativePairRead (curvatureRow (A z) (D z)) q :=
    curvature_of_scaled_rows t (A z) (D z) (fun j => (J j).1 z)
      (fun k j => (J j).2 k z) hz hdZ
  rw [hk]
  exact hsign p

set_option maxHeartbeats 9000000 in
theorem every_physical_center_has_the_signed_equation_on_its_own_actual_weak_jet :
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
    actualTraceGraph X tr →
    ∃ ε : ℝ, |ε| = 1 ∧
      ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
        (∀ j, weakJet (J n j)) ∧
        (∀ j, (fun z => (J n j).1 z) =ᵐ[μ] fun z => t • VA n z j) ∧
        (∀ k j, (fun z => (J n j).2 k z) =ᵐ[μ] fun z => t ^ 2 • VJ n z k j) ∧
        ∀ᵐ z ∂μ,
          let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
            (fun k j => (J n j).2 k z))
          ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
            physicalHodgeCoefficient (h (α z)) p q • K q) = 0 := by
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
  intro ctr P h VA VJ above hν hF hfull hselected Ω hΩ hzero htr
  obtain ⟨ε, hε, hsign, Axs, hrows⟩ :=
    one_physical_sign_and_the_same_actual_weak_jets_survive_restriction_to_the_centered_ball
      S x F hG i R σ₀ g A D m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
      L t α ρ vs Us as_ hν hF hfull hselected Ω hΩ hzero
  refine ⟨ε, hε, fun n j => (Axs n j).val, ?_⟩
  intro n
  have ha := (hrows n).1
  have hd := (hrows n).2
  refine ⟨fun j => weak_of_trace_graph X tr htr (Axs n j), ha, hd, ?_⟩
  exact signed_equation_of_actual_rows ε t (fun z => h (α z)) (VA n) (VJ n)
    (fun j => (Axs n j).val) ha hd (hsign n)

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
    actualTraceGraph X tr →
    ∃ ε : ℝ, |ε| = 1 ∧
      ∃ J : ℕ → Fin 4 → Jet 2, ∀ n,
        (∀ j, weakJet (J n j)) ∧
        (∀ j, (fun z => (J n j).1 z) =ᵐ[μ] fun z => t • VA n z j) ∧
        (∀ k j, (fun z => (J n j).2 k z) =ᵐ[μ] fun z => t ^ 2 • VJ n z k j) ∧
        ∀ᵐ z ∂μ,
          let K := nativePairRead (curvatureRow (fun j => (J n j).1 z)
            (fun k j => (J n j).2 k z))
          ∀ p : Fin 6, K p + ε • (∑ q : Fin 6,
            physicalHodgeCoefficient (h (α z)) p q • K q) = 0 := every_physical_center_has_the_signed_equation_on_its_own_actual_weak_jet.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalCenterHasTheSignedEquationOnItsOwnActualWeakJet

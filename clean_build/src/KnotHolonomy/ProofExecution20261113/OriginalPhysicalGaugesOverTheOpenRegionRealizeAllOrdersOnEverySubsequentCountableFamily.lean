import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalCenterOverTheOpenRegionRetainsItsWholeChartAndAllLifts
import KnotHolonomy.ProofExecution20261113.OriginalFixedPhysicalGaugesGiveAllStrongOrdersOnEveryLaterCountableSubcover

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
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead)
open scoped BoundedContinuousFunction
open OriginalTheStrongSignedInteriorGainReadsTheActualSelfDualCurvatureOfTheChosenPhysicalSequence
open OriginalVanishingPhysicalSelfDualReadsSupplyZeroSignedForcingJets
open OriginalOneSelectedCoulombSubsequenceGainsEveryStrongOrderWithZeroProjection

open OriginalEveryPhysicalCenterOverTheOpenRegionRetainsItsWholeChartAndAllLifts
open OriginalFixedPhysicalGaugesGiveAllStrongOrdersOnEveryLaterCountableSubcover

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugesOverTheOpenRegionRealizeAllOrdersOnEverySubsequentCountableFamily

universe u

private theorem inverse_coordinates
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (c : E4)
    (ht : 0 < t) (hformula : ∀ z, α z = L (L.symm c + t • z)) :
    α 0 = c ∧ ∀ y, α.symm y = t⁻¹ • (L.symm y - L.symm c) := by
  constructor
  · rw [hformula, smul_zero, add_zero, L.apply_symm_apply]
  · intro y
    have hy : L.symm y = L.symm c + t • α.symm y := by
      calc
        L.symm y = L.symm (α (α.symm y)) := by rw [α.apply_symm_apply]
        _ = L.symm c + t • α.symm y := by rw [hformula, L.symm_apply_apply]
    rw [hy, add_sub_cancel_left, inv_smul_smul₀ ht.ne']

set_option maxHeartbeats 45000000 in
theorem physical_gauges_over_the_open_region_realize_all_orders_on_every_subsequent_countable_family :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V), ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V),
    letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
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
    let P := ASDGeometry.Complement G
    let μ₀ := S.measure
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (hG : S.GeometryConditions), 0 < ν →
    ∀ Ω : Set (Completion.Ambient disk), IsOpen Ω →
      let Ω₀ := {q : P | q.val ∈ Ω}
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 μ₀) (E₀ : ℝ),
        0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[μ₀] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω₀, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂μ₀, q ∈ Ω₀ → readOriginalFullCurvature S (plus (F n)) q = 0) →
        (∀ n, ∀ Q ⊆ Ω₀, (ν : ℝ) * (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂μ₀) ≤ E₀) →
      let I₀ := P ⊕ Completion.Surface disk
      let charts := fun s => S.atlas.charts s
      let χ := fun a : P => extChartAt (𝓡 4) a
      let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
      let ctr := fun i : I₀ => Sum.elim (fun a : P => χ a a)
        (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) i
      let valid := fun i : I₀ => Sum.elim
        (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet))
        (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) i
      let ord := fun i : I₀ => Sum.elim (fun _ => 1) (fun _ => ν) i
      let ell := fun i : I₀ => Sum.elim (fun _ => 0) (fun s => (charts s).ell) i
      let base := fun i : I₀ => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
      let I := {i : I₀ // base i ∈ Ω}
      let inside := fun (i : I₀) (r : ℝ) => Sum.elim
        (fun a : P => MapsTo (χ a).symm (Metric.closedBall (χ a a) r) Ω₀)
        (fun s : Completion.Surface disk =>
          let ψ := (charts s).chart.chart
          let c := ψ.symm (Completion.surfaceMap disk s)
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < Real.pi ∧ r = ρ / 2 ∧
            Metric.closedBall c ρ ⊆ ASDGeometry.uniformizingSource G ν (charts s).chart ∧
            {p : P | p.val ∈ ψ.target ∧ dist (ψ.symm p.val) c < ρ} ⊆ Ω₀) i
      let domain := fun i : I₀ => Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) i
      let chart := fun i : I => i.val
      let above := fun (i : I) (z : Model 4) (q : P) =>
        Sum.elim (fun a : P => (χ a).symm z = q)
          (fun s => ∃ hz : z ∈ atCover S s,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) (chart i)
      ∃ (R sgn₀ : I → ℝ) (g : I → MetricField)
        (A : I → ℕ → Fin 4 → Model 4 → V) (D₀ : I → ℕ → Fin 4 → Fin 4 → Model 4 → V),
      let K := fun i : I => Metric.closedBall (ctr i.val) (R i)
      let U := fun i : I => Metric.ball (ctr i.val) (R i)
      (∀ i : I,
        SameFullPhysicalInput S x F hG i.val (R i) (sgn₀ i) (g i) (A i) (D₀ i) ∧
        SameOriginalChartRows S x i.val (R i) (A i) ∧
        0 < R i ∧ K i ⊆ valid i.val ∧ inside i.val (R i) ∧
        (∀ s, i.val = .inr s → ASDGeometry.normalProjection (ctr i.val) = 0) ∧
        SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
          (ord i.val) (ell i.val) (sgn₀ i) (ctr i.val) (K i) (U i) (g i) (A i) (D₀ i)) ∧
      (∀ s, base (.inr s) ∈ Ω → ASDGeometry.normalProjection (ctr (.inr s)) = 0) ∧
      (∀ i, K i ⊆ domain i.val ∧
        (∀ z ∈ K i, ∀ q, above i z q → q ∈ Ω₀) ∧
        (∀ z ∈ U i, ∀ q, above i z q → q ∈ Ω₀)) ∧
      ∀ ε : ℝ, 0 < ε →
      let O := fun i : I => Metric.ball (ctr i.val) (R i / 2)
      ∃ (L : I → E4 ≃L[ℝ] E4) (t : I → ℝ) (α : I → E4 ≃ₜ E4) (ρ : I → ℝ)
        (vs : I → ℕ → GaugeSecondJet) (Us : I → ℕ → E4 → SU2) (as_ : I → ℕ → Fin 4 → X)
        (r d : I → ℝ),
      let e := S4StereographicMetric.basis
      let A₀ := fun (i : I) (n : ℕ) (j : Fin 4) (z : E4) =>
        t i • ∑ k : Fin 4, (L i (e j)).ofLp k • A i n k (α i z)
      let field := fun i n j (z : E4) => (as_ i n j).val.1 z
      let K₀ := Metric.closedBall (0 : E4) (1 / 8 : ℝ)
      let P : I → Matrix (Fin 4) (Fin 4) ℝ := fun i a j => (L i (e j)).ofLp a
      let h := fun i z => (P i)ᵀ * (g i (α i z) * P i)
      let enc := fun Y : Fin 4 → V => (WithLp.toLp 2
        (fun p : Fin 3 × Fin 4 => colorRead b p.1 (Y p.2)) : C)
      let a := fun i n z => enc (fun j => field i n j z)
      let da := fun i n j z => enc (fun l => (as_ i n l).val.2 j z)
      (∀ i, α i 0 = ctr i.val) ∧
      (∀ i, α i '' Metric.ball 0 (1 / 8 : ℝ) ⊆ domain i.val) ∧
      (∀ i, 0 < r i ∧ r i < 1 / 8) ∧
      (∀ i, (∀ y, (α i).symm y = (t i)⁻¹ • ((L i).symm y - (L i).symm (ctr i.val))) ∧
        α i '' ClosedBall ⊆ valid i.val ∧
        ∀ z ∈ ClosedBall, ∀ q, above i (α i z) q → q ∈ Ω₀) ∧
      (∀ i, SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
        (ord i.val) (ell i.val) (sgn₀ i) (ctr i.val) (K i) (U i) (g i) (A i) (D₀ i)
        (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i) ∧
        0 < t i ∧ t i < ε ∧ (∀ z, α i z = L i ((L i).symm (ctr i.val) + t i • z)) ∧
        α i '' ClosedBall ⊆ O i ∧ α i '' ClosedBall ⊆ U i ∧
        0 < ρ i ∧ Metric.closedBall (ctr i.val) (ρ i) ⊆ α i '' Metric.ball 0 (1 / 8 : ℝ) ∧
        (∀ k z, α i (integerDeck (ord i.val) k z) = ctr i.val + integerDeck (ord i.val) k (α i z - ctr i.val)) ∧
        ∀ n, weakMatrixSecond (vs i n) ∧ Measurable (Us i n) ∧
          ((fun z => (vs i n).1 z) =ᵐ[μ] fun z => (Us i n z : Matrix2)) ∧
          (∀ k : ℤ, (fun z => Us i n (integerDeck (ord i.val) k z)) =ᵐ[μ]
            fun z => integerLift (ord i.val) (ell i.val) k * Us i n z * (integerLift (ord i.val) (ell i.val) k)⁻¹) ∧
          ∀ᵐ z ∂μ, ∀ j, (vs i n).2.1 j z = (Us i n z : Matrix2) * matrixRead (A₀ i n j z) -
            matrixRead (field i n j z) * (Us i n z : Matrix2)) ∧
      (∀ i, (∀ z ∈ Ball, ∀ q, above i (α i z) q → q ∈ Ω₀) ∧
        0 < r i ∧ r i < 1 / 8 ∧
        Metric.closedBall (0 : E4) (r i) ⊆ Ball ∧
        Metric.closedBall (0 : E4) (r i) ⊆
          {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
        ContDiffOn ℝ ∞ (h i) (Metric.ball 0 (r i)) ∧
        (∀ z ∈ Metric.closedBall (0 : E4) (r i), (h i z).PosDef ∧
          ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h i z)⁻¹ j k| ≤ θ) ∧
        0 < d i ∧ d i < ρ i ∧
        Metric.closedBall (ctr i.val) (d i) ⊆ α i '' Metric.ball 0 (r i / 4) ∧
        α i '' Metric.closedBall 0 (r i / 4) ⊆ O i ∩ U i ∧
        Metric.closedBall (0 : E4) (r i / 4) ⊆ Metric.ball 0 (1 / 8 : ℝ)) ∧
      ∀ D : Set I, D.Countable →
      ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (σ : ℕ → ℕ) (W : ↥D → ℕ → Fin 4 → (↥K₀ →ᵇ V))
        (w : ↥D → Fin 4 → (↥K₀ →ᵇ V)),
        StrictMono σ ∧ StrictMono (s ∘ σ) ∧
        (∀ i n j, ∀ᵐ z ∂(volume : Measure E4).restrict K₀,
          ∀ hz : z ∈ K₀, W i n j ⟨z,hz⟩ = field i.val (s (σ n)) j z) ∧
        (∀ i j, Tendsto (fun n => W i n j) atTop (𝓝 (w i j))) ∧
        (∀ i, ∃ H : ℝ, 0 ≤ H ∧
          (∀ n j (z y : ↥K₀), ‖W i n j z‖ ≤ H ∧
            ‖W i n j z - W i n j y‖ ≤ H * dist z y ^ (1 / 3 : ℝ)) ∧
          ∀ j (z y : ↥K₀), ‖w i j z‖ ≤ H ∧
            ‖w i j z - w i j y‖ ≤ H * dist z y ^ (1 / 3 : ℝ)) ∧
        (∀ (i : ↥D) (T : Set E4) (hT : T ⊆ K₀),
          let incl : ↥T → ↥K₀ := fun z => ⟨z.1,hT z.2⟩
          ∃ (u : ℕ → Fin 4 → (↥T →ᵇ V)) (v : Fin 4 → (↥T →ᵇ V)),
            (∀ n j z, u n j z = W i n j (incl z)) ∧ (∀ j z, v j z = w i j (incl z)) ∧
            (∀ n j, ∀ᵐ z ∂(volume : Measure E4).restrict T,
              ∀ hz : z ∈ T, u n j ⟨z,hz⟩ = field i.val (s (σ n)) j z) ∧
            (∀ j, Tendsto (fun n => u n j) atTop (𝓝 (v j))) ∧
            ∀ τ : ℕ → ℕ, StrictMono τ →
              ∀ j, Tendsto (fun n => u (τ n) j) atTop (𝓝 (v j))) ∧
        ∀ i : ↥D,
          (∀ τ : ℕ → ℕ, StrictMono τ →
            (∀ n j, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
              W i (τ n) j ⟨z,hz⟩ = field i.val (s (σ (τ n))) j z) ∧
            ∀ j, Tendsto (fun n => W i (τ n) j) atTop (𝓝 (w i j))) ∧
          ∀ k : ℕ,
          let T := Metric.ball (0 : E4) (r i.val / 4)
          let muT := (volume : Measure E4).restrict T
          ∃ (v : ℕ → Slots T) (q : Slots T),
            (∀ n, OrderedWeakJets T (k+1) (v n) ∧
              ((fun z => v n [] z) =ᵐ[muT] a i.val (s (σ n))) ∧
              (∀ j, (fun z => v n [j] z) =ᵐ[muT] da i.val (s (σ n)) j)) ∧
            OrderedWeakJets T (k+1) q ∧
            (∀ᵐ z ∂muT, ∀ hz : z ∈ K₀, q [] z = enc (fun j => w i j ⟨z,hz⟩)) ∧
            (∀ l : List (Fin 4), l.length ≤ k+1 →
              CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) ∧
            ∃ B : ℝ, 0 ≤ B ∧
              (∀ l : List (Fin 4), l.length ≤ k+1 → ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B) ∧
              ∀ τ : ℕ → ℕ, StrictMono τ →
                (∀ n, OrderedWeakJets T (k+1) (v (τ n)) ∧
                  ((fun z => v (τ n) [] z) =ᵐ[muT] a i.val (s (σ (τ n)))) ∧
                  (∀ j, (fun z => v (τ n) [j] z) =ᵐ[muT] da i.val (s (σ (τ n))) j)) ∧
                ∀ l : List (Fin 4), l.length ≤ k+1 →
                  CauchySeq (fun n => v (τ n) l) ∧
                  Tendsto (fun n => v (τ n) l) atTop (𝓝 (q l)) ∧
                  ∀ n, ‖v (τ n) l‖ ≤ B := by
  intro b
  refine Exists.elim
    (fixed_physical_gauges_give_all_strong_orders_on_every_later_countable_subcover.{u} b)
    (fun θ hθ => ?_)
  refine ⟨θ, hθ.1, hθ.2.1, ?_⟩
  intro m basisColor
  have witnesses :=
    every_physical_center_over_the_open_region_retains_its_whole_chart_and_all_lifts.{u}
      m basisColor
  refine Exists.elim witnesses (fun X remaining0 => ?_)
  refine Exists.elim remaining0 (fun tr remaining1 => ?_)
  refine Exists.elim remaining1 (fun δ remaining2 => ?_)
  refine Exists.elim remaining2 (fun C₀ remaining3 => ?_)
  refine Exists.elim remaining3 (fun E₁ remaining4 => ?_)
  refine Exists.elim remaining4 (fun Q remaining5 => ?_)
  refine Exists.elim remaining5 (fun C₃ remaining6 => ?_)
  refine Exists.elim remaining6 (fun C₆ remaining7 => ?_)
  refine Exists.elim remaining7 (fun C_sec data => ?_)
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
  intro P μ₀ plus hG hν Ω hΩ Ω₀ x F f E₀ hE hsmall hx hf hmass hself hweighted
  have both :=
    bounds.2.2.2 (Knot := Knot) (disk := disk) (ν := ν) (omega := omega)
      S hG hν Ω hΩ x F f E₀ hE hsmall hx hf hmass hself hweighted
  intro I₀ charts χ T ctr valid ord ell base I inside domain chart above

  refine Exists.elim both (fun R hR => ?_)
  refine Exists.elim hR (fun sgn₀ hsgn => ?_)
  refine Exists.elim hsgn (fun g hg => ?_)
  refine Exists.elim hg (fun A hA => ?_)
  refine Exists.elim hA (fun D₀ region => ?_)
  let U := fun i : I => Metric.ball (ctr i.val) (R i)
  have rows := region.1
  have allCharts := region.2.2.1
  refine ⟨R, sgn₀, g, A, D₀, rows, region.2.1, allCharts, ?_⟩
  intro ε hε O
  have hrequest (i : I) : IsOpen (O i) ∧ ctr i.val ∈ O i ∧ 0 < ε :=
    ⟨Metric.isOpen_ball, Metric.mem_ball_self (half_pos (rows i).2.2.1), hε⟩
  have hinside (i : I) : ∀ z ∈ O i ∩ U i, ∀ q, above i z q → q ∈ Ω₀ := by
    intro z hz
    exact (allCharts i).2.2 z hz.2
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let embed : I → ULift.{u} I := fun i => ⟨i⟩
  have gauges :=
    hθ.2.2 (I := ULift.{u} I) S x F hG
      (fun j => chart j.down) (fun j => R j.down) (fun j => sgn₀ j.down)
      (fun j => g j.down) (fun j => A j.down) (fun j => D₀ j.down)
      m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
      (fun j => ord j.down.val) (fun j => ell j.down.val)
      hν data.1 hx (fun j => (rows j.down).1) (fun j => (rows j.down).2.2.2.2.2.2)
      Ω₀ (fun j => O j.down) (fun _ => ε)
      (fun j => hrequest j.down) (fun j => hinside j.down) hself
  refine Exists.elim gauges (fun L hL => ?_)
  refine Exists.elim hL (fun t ht => ?_)
  refine Exists.elim ht (fun α hα => ?_)
  refine Exists.elim hα (fun ρ hρ => ?_)
  refine Exists.elim hρ (fun vs hvs => ?_)
  refine Exists.elim hvs (fun Us hUs => ?_)
  refine Exists.elim hUs (fun as_ has_ => ?_)
  refine Exists.elim has_ (fun r hr => ?_)
  refine Exists.elim hr (fun d result => ?_)
  have selected (i : I) := result.1 (embed i)
  have metric (i : I) := result.2.1 (embed i)
  have coordinates (i : I) :=
    inverse_coordinates (L (embed i)) (t (embed i)) (α (embed i)) (ctr i.val)
      (selected i).2.1 (selected i).2.2.2.1
  have images (i : I) :=
    region.2.2.2 i (α (embed i)) (selected i).2.2.2.2.2.1
  refine ⟨L ∘ embed, t ∘ embed, α ∘ embed, ρ ∘ embed, vs ∘ embed, Us ∘ embed,
    as_ ∘ embed, r ∘ embed, d ∘ embed, ?_, ?_, ?_, ?_, selected, metric, ?_⟩
  · exact fun i => (coordinates i).1
  · exact fun i => (images i).2.1
  · exact fun i => ⟨(metric i).2.1, (metric i).2.2.1⟩
  · exact fun i => ⟨(coordinates i).2, (images i).1, (images i).2.2⟩
  · intro D hD s hs
    let liftD : ↥D → ↥(embed '' D) := fun i => ⟨embed i.val, i.val, i.property, rfl⟩
    refine Exists.elim (result.2.2 (embed '' D) (hD.image embed) s hs) (fun σ hσ => ?_)
    refine Exists.elim hσ (fun W hW => ?_)
    refine Exists.elim hW (fun w hw => ?_)
    have reps := hw.2.2
    have estimates := reps.2.2
    exact ⟨σ, W ∘ liftD, w ∘ liftD, hw.1, hw.2.1,
      fun i => reps.1 (liftD i), fun i => reps.2.1 (liftD i),
      fun i => estimates.1 (liftD i), fun i => estimates.2.1 (liftD i),
      fun i => estimates.2.2 (liftD i)⟩

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugesOverTheOpenRegionRealizeAllOrdersOnEverySubsequentCountableFamily

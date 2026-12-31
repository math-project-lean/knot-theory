import KnotHolonomy.ProofExecution20261113.OriginalOneSignedRadiusServesEveryUniformLimitOfTheChosenPhysicalGauge
import KnotHolonomy.ProofExecution20261113.OriginalChosenPhysicalWindowsAdmitOneFurtherLimitOnEveryCountableSubcover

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
open OriginalOneSignedRadiusServesEveryUniformLimitOfTheChosenPhysicalGauge
open OriginalChosenPhysicalWindowsAdmitOneFurtherLimitOnEveryCountableSubcover

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedPhysicalGaugesGiveAllStrongOrdersOnEveryLaterCountableSubcover

universe u

-- A physical core used for the cover must land on the quarter ball,
-- not merely on the larger compact domain of the representatives.
set_option maxHeartbeats 1200000 in
private theorem quarter_ball_physical_core
    (c : E4) (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4)
    (O U : Set E4) (ρ r : ℝ)
    (hformula : ∀ x, α x = L (L.symm c + t • x))
    (hO : α '' ClosedBall ⊆ O)
    (hU : α '' ClosedBall ⊆ U)
    (hρ : 0 < ρ)
    (hr : 0 < r) (hsmall : r < 1 / 8) :
    ∃ d : ℝ, 0 < d ∧ d < ρ ∧
      Metric.closedBall c d ⊆ α '' Metric.ball 0 (r / 4) ∧
      α '' Metric.closedBall 0 (r / 4) ⊆ O ∩ U ∧
      Metric.closedBall (0 : E4) (r / 4) ⊆ Metric.ball 0 (1 / 8 : ℝ) := by
  have hcenter : α 0 = c := by
    rw [hformula, smul_zero, add_zero, L.apply_symm_apply]
  have hquarter : 0 < r / 4 := by linarith
  have hquarter' : r / 4 < 1 / 8 := by linarith
  have hsub : Metric.closedBall (0 : E4) (r / 4) ⊆ Metric.ball 0 (1 / 8 : ℝ) :=
    Metric.closedBall_subset_ball hquarter'
  have hclosed : Metric.closedBall (0 : E4) (r / 4) ⊆ ClosedBall :=
    hsub.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num : (1 / 8 : ℝ) ≤ 1)))
  have hmem : c ∈ α '' Metric.ball 0 (r / 4) :=
    ⟨0, Metric.mem_ball_self hquarter, hcenter⟩
  have hopen : IsOpen (α '' Metric.ball 0 (r / 4)) :=
    α.isOpenMap _ Metric.isOpen_ball
  obtain ⟨d, hd, hcore⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hopen.mem_nhds hmem)
  refine ⟨min d (ρ / 2), lt_min hd (half_pos hρ),
    (min_le_right _ _).trans_lt (half_lt_self hρ),
    (Metric.closedBall_subset_closedBall (min_le_left d (ρ / 2))).trans hcore,
    ?_, hsub⟩
  intro z hz
  have hz' : z ∈ α '' ClosedBall := Set.image_mono hclosed hz
  exact ⟨hO hz', hU hz'⟩

-- The full input only needs to locate points shared by the requested
-- open set and the original physical ball. Both inclusions are supplied
-- by the single normalized gauge chosen before any subcover is specified.
set_option maxHeartbeats 800000 in
private theorem above_the_chosen_ball
    {P : Type} (above : E4 → P → Prop) (Ω₀ : Set P)
    (O U : Set E4) (α : E4 ≃ₜ E4)
    (hO : α '' ClosedBall ⊆ O)
    (hU : α '' ClosedBall ⊆ U)
    (hinside : ∀ z ∈ O ∩ U, ∀ q, above z q → q ∈ Ω₀) :
    ∀ z ∈ Ball, ∀ q, above (α z) q → q ∈ Ω₀ := by
  intro z hz q hq
  have hz' : α z ∈ α '' ClosedBall :=
    ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  exact hinside (α z) ⟨hO hz', hU hz'⟩ q hq

-- Choose all gauge fields, the common signed tolerance, the radii
-- and the physical cores before passing to any countable subfamily.
set_option maxHeartbeats 21000000 in
theorem fixed_physical_gauges_give_all_strong_orders_on_every_later_countable_subcover :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V), ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ {I : Type u} {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (chart : I → ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (rad σ₀ : I → ℝ) (g : I → MetricField) (A : I → ℕ → Fin 4 → Model 4 → V)
    (D₀ : I → ℕ → Fin 4 → Fin 4 → Model 4 → V)
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ)
    (ord ell : I → ℕ),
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
    let ctr := fun i : I => Sum.elim
      (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a) a)
      (fun s => (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) (chart i)
    let above := fun (i : I) (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) (chart i)
    let K := fun i => Metric.closedBall (ctr i) (rad i)
    let U := fun i => Metric.ball (ctr i) (rad i)
    0 < ν →
    actualTraceGraph X tr →
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    (∀ i, SameFullPhysicalInput S x F hG (chart i) (rad i) (σ₀ i) (g i) (A i) (D₀ i)) →
    (∀ i, SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
      (ord i) (ell i) (σ₀ i) (ctr i) (K i) (U i) (g i) (A i) (D₀ i)) →
    ∀ (Ω₀ : Set (ASDGeometry.Complement G)) (O : I → Set E4) (ε : I → ℝ),
    (∀ i, IsOpen (O i) ∧ ctr i ∈ O i ∧ 0 < ε i) →
    (∀ i, ∀ z ∈ O i ∩ U i, ∀ q, above i z q → q ∈ Ω₀) →
    (∀ n, ∀ᵐ q ∂S.measure, q ∈ Ω₀ →
      readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q = 0) →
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
      (∀ i, SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
        (ord i) (ell i) (σ₀ i) (ctr i) (K i) (U i) (g i) (A i) (D₀ i)
        (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i) ∧
        0 < t i ∧ t i < ε i ∧ (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ O i ∧ α i '' ClosedBall ⊆ U i ∧
        0 < ρ i ∧ Metric.closedBall (ctr i) (ρ i) ⊆ α i '' Metric.ball 0 (1 / 8 : ℝ) ∧
        (∀ k z, α i (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α i z - ctr i)) ∧
        ∀ n, weakMatrixSecond (vs i n) ∧ Measurable (Us i n) ∧
          ((fun z => (vs i n).1 z) =ᵐ[μ] fun z => (Us i n z : Matrix2)) ∧
          (∀ k : ℤ, (fun z => Us i n (integerDeck (ord i) k z)) =ᵐ[μ]
            fun z => integerLift (ord i) (ell i) k * Us i n z * (integerLift (ord i) (ell i) k)⁻¹) ∧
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
        Metric.closedBall (ctr i) (d i) ⊆ α i '' Metric.ball 0 (r i / 4) ∧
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
    (one_signed_radius_serves_every_uniform_limit_of_the_chosen_physical_gauge.{u} b)
    (fun θ hsigned => ?_)
  refine ⟨θ, hsigned.1, hsigned.2.1, ?_⟩
  intro I Knot disk ν omega S x F hG chart rad σ₀ g A D₀ _ _ m basisColor X tr
    δ C₀ E₁ Q C₃ C₆ C_sec ord ell G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr above K U hν htr hF hfull hwindows Ω₀ O ε hrequest hinside hzero
  refine Exists.elim
    (the_same_normalized_gauges_and_actual_fields_admit_one_subsequence_on_any_later_countable_subcover.{u}
      (I := I) m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr K U g A D₀
      hwindows O ε hrequest)
    (fun L hL => ?_)
  refine Exists.elim hL (fun t ht => ?_)
  refine Exists.elim ht (fun α hα => ?_)
  refine Exists.elim hα (fun ρ hρ => ?_)
  refine Exists.elim hρ (fun vs hvs => ?_)
  refine Exists.elim hvs (fun Us hUs => ?_)
  refine Exists.elim hUs (fun as_ family => ?_)
  have selected := family.1
  have hΩ (i : I) : ∀ z ∈ Ball, ∀ q, above i (α i z) q → q ∈ Ω₀ := by
    have images := (selected i).2.2.2.2
    exact above_the_chosen_ball (above i) Ω₀ (O i) (U i) (α i)
      images.1 images.2.1 (hinside i)
  have radii (i : I) :=
    hsigned.2.2 S x F hG (chart i) (rad i) (σ₀ i) (g i) (A i) (D₀ i)
      m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec (ord i) (ell i)
      (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i)
      hν htr hF (hfull i) (selected i).1 Ω₀ (hΩ i) hzero
  let r : I → ℝ := fun i => Classical.choose (radii i)
  have fixed (i : I) := Classical.choose_spec (radii i)
  have cores (i : I) :=
    quarter_ball_physical_core (ctr i) (L i) (t i) (α i) (O i) (U i) (ρ i) (r i)
      (selected i).2.2.2.1 (selected i).2.2.2.2.1 (selected i).2.2.2.2.2.1
      (selected i).2.2.2.2.2.2.1 (fixed i).1 (fixed i).2.1
  let d : I → ℝ := fun i => Classical.choose (cores i)
  refine ⟨L, t, α, ρ, vs, Us, as_, r, d, selected, ?_, ?_⟩
  · intro i
    have localData := fixed i
    have metric := localData.2.2.2.2
    exact ⟨hΩ i, localData.1, localData.2.1, localData.2.2.1, localData.2.2.2.1,
      metric.1, metric.2.1, Classical.choose_spec (cores i)⟩
  · intro D hD s hs
    refine Exists.elim (family.2 D hD s hs) (fun σ hσ => ?_)
    refine Exists.elim hσ (fun W hW => ?_)
    refine Exists.elim hW (fun w hw => ?_)
    have reps := hw.2.1
    have limits := hw.2.2.1
    have restrictions := hw.2.2.2
    refine ⟨σ, W, w, hw.1, hs.comp hw.1, reps, limits, restrictions.1,
      restrictions.2, ?_⟩
    intro i
    have metric := (fixed i.val).2.2.2.2
    have universal := metric.2.2.2
    exact universal (s ∘ σ) (W i) (w i) (reps i) (limits i)

private theorem checkedExpected :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V), ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ {I : Type u} {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (chart : I → ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (rad σ₀ : I → ℝ) (g : I → MetricField) (A : I → ℕ → Fin 4 → Model 4 → V)
    (D₀ : I → ℕ → Fin 4 → Fin 4 → Model 4 → V)
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ)
    (ord ell : I → ℕ),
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
    let ctr := fun i : I => Sum.elim
      (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a) a)
      (fun s => (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) (chart i)
    let above := fun (i : I) (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) (chart i)
    let K := fun i => Metric.closedBall (ctr i) (rad i)
    let U := fun i => Metric.ball (ctr i) (rad i)
    0 < ν →
    actualTraceGraph X tr →
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    (∀ i, SameFullPhysicalInput S x F hG (chart i) (rad i) (σ₀ i) (g i) (A i) (D₀ i)) →
    (∀ i, SameArbitrarilySmallPhysicalWindows m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
      (ord i) (ell i) (σ₀ i) (ctr i) (K i) (U i) (g i) (A i) (D₀ i)) →
    ∀ (Ω₀ : Set (ASDGeometry.Complement G)) (O : I → Set E4) (ε : I → ℝ),
    (∀ i, IsOpen (O i) ∧ ctr i ∈ O i ∧ 0 < ε i) →
    (∀ i, ∀ z ∈ O i ∩ U i, ∀ q, above i z q → q ∈ Ω₀) →
    (∀ n, ∀ᵐ q ∂S.measure, q ∈ Ω₀ →
      readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q = 0) →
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
      (∀ i, SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
        (ord i) (ell i) (σ₀ i) (ctr i) (K i) (U i) (g i) (A i) (D₀ i)
        (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i) ∧
        0 < t i ∧ t i < ε i ∧ (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ O i ∧ α i '' ClosedBall ⊆ U i ∧
        0 < ρ i ∧ Metric.closedBall (ctr i) (ρ i) ⊆ α i '' Metric.ball 0 (1 / 8 : ℝ) ∧
        (∀ k z, α i (integerDeck (ord i) k z) = ctr i + integerDeck (ord i) k (α i z - ctr i)) ∧
        ∀ n, weakMatrixSecond (vs i n) ∧ Measurable (Us i n) ∧
          ((fun z => (vs i n).1 z) =ᵐ[μ] fun z => (Us i n z : Matrix2)) ∧
          (∀ k : ℤ, (fun z => Us i n (integerDeck (ord i) k z)) =ᵐ[μ]
            fun z => integerLift (ord i) (ell i) k * Us i n z * (integerLift (ord i) (ell i) k)⁻¹) ∧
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
        Metric.closedBall (ctr i) (d i) ⊆ α i '' Metric.ball 0 (r i / 4) ∧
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
                  ∀ n, ‖v (τ n) l‖ ≤ B := fixed_physical_gauges_give_all_strong_orders_on_every_later_countable_subcover.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFixedPhysicalGaugesGiveAllStrongOrdersOnEveryLaterCountableSubcover

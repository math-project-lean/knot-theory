import KnotHolonomy.ProofExecution20261113.OriginalVanishingPhysicalSelfDualReadsSupplyZeroSignedForcingJets
import KnotHolonomy.ProofExecution20261113.OriginalOneSelectedCoulombSubsequenceGainsEveryStrongOrderWithZeroProjection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSubsequenceHasAllSignedStrongOrdersOnOneQuarterBall

universe u

-- Encode only words up to the requested order.  There are no estimates
-- required on the unused values of Slots outside that finite set.
set_option maxHeartbeats 900000 in
private theorem one_bound_on_all_short_words
    (k : ℕ) (f : List (Fin 4) → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin 4), l.length ≤ k → f l ≤ B := by
  let I := Σ j : Fin (k+1), Fin j.val → Fin 4
  let b (x : I) := |f (List.ofFn x.2)|
  have hb (x : I) : 0 ≤ b x := abs_nonneg _
  refine ⟨∑ x : I, b x, Finset.sum_nonneg (fun x _ => hb x), ?_⟩
  intro l hl
  let x : I := ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, l.get⟩
  have hx : b x = |f l| := by simp [b, x]
  calc
    f l ≤ |f l| := le_abs_self _
    _ = b x := hx.symm
    _ ≤ ∑ y : I, b y :=
      Finset.single_le_sum (f := b) (fun y _ => hb y) (Finset.mem_univ x)

set_option maxHeartbeats 900000 in
private theorem uniform_l2_control_of_convergent_words
    (D : Set E4) (k : ℕ) (v : ℕ → Slots D) (q : Slots D)
    (hlim : ∀ l : List (Fin 4), l.length ≤ k →
      Tendsto (fun n => v n l) atTop (𝓝 (q l))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin 4), l.length ≤ k →
      ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B := by
  have hpoint : ∀ l : List (Fin 4), ∃ b : ℝ, l.length ≤ k →
      ‖q l‖ ≤ b ∧ ∀ n, ‖v n l‖ ≤ b := by
    intro l
    by_cases hl : l.length ≤ k
    · obtain ⟨R, hR⟩ := (hlim l hl).norm.bddAbove_range
      refine ⟨max ‖q l‖ R, fun _ => ⟨le_max_left _ _, ?_⟩⟩
      intro n
      have hn : ‖v n l‖ ≤ R := hR ⟨n, rfl⟩
      exact hn.trans (le_max_right _ _)
    · exact ⟨0, fun h => (hl h).elim⟩
  choose b hb using hpoint
  obtain ⟨B, hB, hbound⟩ := one_bound_on_all_short_words k b
  refine ⟨B, hB, ?_⟩
  intro l hl
  have hbl := hbound l hl
  exact ⟨(hb l hl).1.trans hbl, fun n => ((hb l hl).2 n).trans hbl⟩

-- Use only compactness and the normalized inverse Gram estimate from
-- the selected chart. The tolerance here is chosen by the signed gain.
-- No assertion about a positive projected pair enters the conclusion.
set_option maxHeartbeats 1800000 in
private theorem select_for_the_signed_threshold
    (b : OrthonormalBasis (Fin 3) ℝ V) :
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    actualTraceGraph X tr →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    ∀ θ' : ℝ, 0 < θ' →
    let K₀ := Metric.closedBall (0 : E4) (1/8 : ℝ)
    ∀ T : Prop,
    (∀ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)) (r : ℝ),
      StrictMono s →
      (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
        W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) →
      (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) →
      0 < r → r < 1 / 8 →
      Metric.closedBall (0 : E4) r ⊆ Ball →
      Metric.closedBall (0 : E4) r ⊆
        {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
      ContDiffOn ℝ ∞ h (Metric.ball 0 r) →
      (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ') →
      T) → T := by
  intro _ _ m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ P h htr hselected θ' hθ' K₀ T hfinish
  refine Exists.elim
    (one_selected_coulomb_subsequence_gains_every_strong_order_with_zero_projection b)
    (fun _ hchoice => ?_)
  refine Exists.elim
    (hchoice.2.2 m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
      L t α ρ vs Us as_ htr hselected θ' hθ') (fun s seqData => ?_)
  refine Exists.elim seqData (fun W reps => ?_)
  refine Exists.elim reps (fun w limitData => ?_)
  refine Exists.elim limitData (fun r hdata => ?_)
  have radii := hdata.2.2.2
  have hmetric := radii.2.2.2.2
  exact hfinish s W w r hdata.1 hdata.2.1 hdata.2.2.1
    radii.1 radii.2.1 radii.2.2.1 radii.2.2.2.1 hmetric.1 hmetric.2.1

-- Fix both balls before choosing a word order. We keep a common outer
-- margin for the tests and the same compact representatives at all orders.
set_option maxHeartbeats 900000 in
private theorem fixed_inner_radii
    (r : ℝ) (hr : 0 < r)
    (hball : Metric.closedBall (0 : E4) r ⊆ Ball) :
    Metric.ball (0 : E4) (r / 2) ⊆ Ball ∧
    0 < r / 2 ∧ Metric.closedBall (0 : E4) (r / 2) ⊆ Metric.ball 0 r ∧
    0 < r / 4 ∧ r / 4 < r / 2 := by
  have hinside : Metric.closedBall (0 : E4) (r / 2) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  have hO : Metric.ball (0 : E4) (r / 2) ⊆ Ball :=
    Metric.ball_subset_closedBall.trans
      (hinside.trans (Metric.ball_subset_closedBall.trans hball))
  have hquarter : 0 < r / 4 := by linarith
  have hgap : r / 4 < r / 2 := by linarith
  exact ⟨hO, half_pos hr, hinside, hquarter, hgap⟩

-- The gain already supplies convergence of every short word.  Add its
-- common norm bound without opening any of the physical chart data.
set_option maxHeartbeats 1500000 in
private theorem add_uniform_bound_on_the_quarter_ball
    (r : ℝ) (s : ℕ → ℕ) (enc : (Fin 4 → V) → C)
    (a : ℕ → E4 → C) (da : ℕ → Fin 4 → E4 → C) :
    let K₀ := Metric.closedBall (0 : E4) (1/8 : ℝ)
    ∀ (w : Fin 4 → (↥K₀ →ᵇ V)) (k : ℕ),
    let D := Metric.ball (0 : E4) (r / 4)
    let muD := (volume : Measure E4).restrict D
    (∃ (v : ℕ → Slots D) (q : Slots D),
      (∀ n, OrderedWeakJets D (k+1) (v n) ∧
        ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
      OrderedWeakJets D (k+1) q ∧
      (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
      ∀ l : List (Fin 4), l.length ≤ k+1 →
        CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) →
    ∃ (v : ℕ → Slots D) (q : Slots D),
      (∀ n, OrderedWeakJets D (k+1) (v n) ∧
        ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
      OrderedWeakJets D (k+1) q ∧
      (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
      (∀ l : List (Fin 4), l.length ≤ k+1 →
        CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin 4), l.length ≤ k+1 →
        ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B := by
  intro K₀ w k D muD hgain
  refine Exists.elim hgain (fun v hv => ?_)
  refine Exists.elim hv (fun q hq => ?_)
  have hlim : ∀ l : List (Fin 4), l.length ≤ k+1 →
      Tendsto (fun n => v n l) atTop (𝓝 (q l)) :=
    fun l hl => (hq.2.2.2 l hl).2
  exact ⟨v, q, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2,
    uniform_l2_control_of_convergent_words D (k+1) v q hlim⟩

-- The physical vanishing hypothesis concerns the original full read.
-- In particular, the choice of s and r makes no use of the sign of L.
set_option maxHeartbeats 9000000 in
theorem one_physical_subsequence_has_all_signed_strong_orders_on_one_quarter_ball :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V), ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (rad σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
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
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (S4StereographicMetric.basis j)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    0 < ν →
    actualTraceGraph X tr →
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameFullPhysicalInput S x F hG i rad σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr rad) (Metric.ball ctr rad) g A D L t α ρ vs Us as_ →
    ∀ Ω : Set (ASDGeometry.Complement G),
    (∀ z ∈ Ball, ∀ q, above (α z) q → q ∈ Ω) →
    (∀ n, ∀ᵐ q ∂S.measure, q ∈ Ω →
      readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q = 0) →
    let K₀ := Metric.closedBall (0 : E4) (1/8 : ℝ)
    ∃ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)) (r : ℝ),
      StrictMono s ∧
      (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
        W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) ∧
      (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) ∧
      0 < r ∧ r < 1 / 8 ∧
      Metric.closedBall (0 : E4) r ⊆ Ball ∧
      Metric.closedBall (0 : E4) r ⊆
        {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) ∧
      ∀ k : ℕ,
      let D := Metric.ball (0 : E4) (r / 4)
      let muD := (volume : Measure E4).restrict D
      ∃ (v : ℕ → Slots D) (q : Slots D),
        (∀ n, OrderedWeakJets D (k+1) (v n) ∧
          ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
          (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
        OrderedWeakJets D (k+1) q ∧
        (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
        (∀ l : List (Fin 4), l.length ≤ k+1 →
          CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin 4), l.length ≤ k+1 →
          ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B := by
  intro b
  refine Exists.elim
    (the_same_selected_connection_gains_one_strong_order_from_the_true_self_dual_curvatures_in_either_orientation.{u} b)
    (fun θ hsigned => ?_)
  refine ⟨θ, hsigned.1, hsigned.2.1, ?_⟩
  intro Knot disk ν omega S x F hG i rad σ₀ g A D₀ _ _ m basisColor X tr
    δ C₀ E₁ Q C₃ C₆ C_sec ord ell L t α ρ vs Us as_ G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J V
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr above P h enc a da
    hν htr hF hfull hselected Ω hΩ hzero K₀
  refine select_for_the_signed_threshold b m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
    ord ell σ₀ ctr (Metric.closedBall ctr rad) (Metric.ball ctr rad) g A D₀
    L t α ρ vs Us as_ htr hselected θ hsigned.1 _ ?_
  intro s W w r hs hW hw
    hr hr₈ hball hbox hsmooth hinv
  refine ⟨s, W, w, r, hs, hW, hw,
    hr, hr₈, hball, hbox, hsmooth, hinv, ?_⟩

  -- Take the forcing on the half ball once for this entire subsequence.
  -- Only the truncation order below changes with k.
  let O := Metric.ball (0 : E4) (r / 2)
  have hinner := fixed_inner_radii r hr hball
  have hO : O ⊆ Ball := hinner.1
  have hhalf : 0 < r / 2 := hinner.2.1
  have hinside : Metric.closedBall (0 : E4) (r / 2) ⊆ Metric.ball 0 r :=
    hinner.2.2.1
  have hquarter : 0 < r / 4 := hinner.2.2.2.1
  have hgap : r / 4 < r / 2 := hinner.2.2.2.2
  have hforcing :=
    vanishing_physical_self_dual_reads_supply_zero_signed_forcing_jets.{u}
      b S x F hG i rad σ₀ g A D₀ m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
      L t α ρ vs Us as_ hν hfull hselected Ω hΩ hzero O hO s
  intro k
  refine add_uniform_bound_on_the_quarter_ball r s enc a da w k ?_
  exact hsigned.2.2
    S x F hG i rad σ₀ g A D₀ m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
    L t α ρ vs Us as_ htr hF hfull hselected
    r hr hr₈ hball hbox hsmooth hinv s W w hW hw
    0 (r / 2) hhalf hinside k (fun _ _ => 0)
    (hforcing k).1 (hforcing k).2 (r / 4) hquarter hgap

private theorem checkedExpected :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V), ∃ θ : ℝ, 0 < θ ∧ θ < 1/16 ∧
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (rad σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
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
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a j => (L (S4StereographicMetric.basis j)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    0 < ν →
    actualTraceGraph X tr →
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameFullPhysicalInput S x F hG i rad σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr rad) (Metric.ball ctr rad) g A D L t α ρ vs Us as_ →
    ∀ Ω : Set (ASDGeometry.Complement G),
    (∀ z ∈ Ball, ∀ q, above (α z) q → q ∈ Ω) →
    (∀ n, ∀ᵐ q ∂S.measure, q ∈ Ω →
      readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q = 0) →
    let K₀ := Metric.closedBall (0 : E4) (1/8 : ℝ)
    ∃ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)) (r : ℝ),
      StrictMono s ∧
      (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
        W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) ∧
      (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) ∧
      0 < r ∧ r < 1 / 8 ∧
      Metric.closedBall (0 : E4) r ⊆ Ball ∧
      Metric.closedBall (0 : E4) r ⊆
        {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) ∧
      ∀ k : ℕ,
      let D := Metric.ball (0 : E4) (r / 4)
      let muD := (volume : Measure E4).restrict D
      ∃ (v : ℕ → Slots D) (q : Slots D),
        (∀ n, OrderedWeakJets D (k+1) (v n) ∧
          ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
          (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
        OrderedWeakJets D (k+1) q ∧
        (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
        (∀ l : List (Fin 4), l.length ≤ k+1 →
          CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l))) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ l : List (Fin 4), l.length ≤ k+1 →
          ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B := one_physical_subsequence_has_all_signed_strong_orders_on_one_quarter_ball.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSubsequenceHasAllSignedStrongOrdersOnOneQuarterBall

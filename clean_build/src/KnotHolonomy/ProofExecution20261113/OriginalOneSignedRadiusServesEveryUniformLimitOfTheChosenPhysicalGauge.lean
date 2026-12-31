import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSubsequenceHasAllSignedStrongOrdersOnOneQuarterBall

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
open OriginalOnePhysicalSubsequenceHasAllSignedStrongOrdersOnOneQuarterBall

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSignedRadiusServesEveryUniformLimitOfTheChosenPhysicalGauge

universe u

open private select_for_the_signed_threshold fixed_inner_radii
  add_uniform_bound_on_the_quarter_ball from
  KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalSubsequenceHasAllSignedStrongOrdersOnOneQuarterBall

-- The two existence theorems do not identify their threshold witnesses.
-- Keep the original radius whenever its estimate suffices. Otherwise
-- intersect with the closed ball for the threshold of the signed gain.
set_option maxHeartbeats 1700000 in
private theorem adapt_the_outer_radius
    (h : MetricField) (R θ₀ θ : ℝ)
    (hR : 0 < R) (hR₈ : R < 1 / 8)
    (hball : Metric.closedBall (0 : E4) R ⊆ Ball)
    (hbox : Metric.closedBall (0 : E4) R ⊆
      {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi})
    (hsmooth : ContDiffOn ℝ ∞ h (Metric.ball 0 R))
    (hinv : ∀ z ∈ Metric.closedBall (0 : E4) R, (h z).PosDef ∧
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ₀)
    (fallback : θ < θ₀ → ∃ R' : ℝ, 0 < R' ∧
      ∀ z ∈ Metric.closedBall (0 : E4) R', (h z).PosDef ∧
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 8 ∧
      Metric.closedBall (0 : E4) r ⊆ Ball ∧
      Metric.closedBall (0 : E4) r ⊆
        {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) := by
  rcases le_or_gt θ₀ θ with hle | hlt
  · refine ⟨R, hR, hR₈, hball, hbox, hsmooth, ?_⟩
    intro z hz
    have hz' := hinv z hz
    exact ⟨hz'.1, fun j k => (hz'.2 j k).trans hle⟩
  · obtain ⟨R', hR', hinv'⟩ := fallback hlt
    have hleft : min R R' ≤ R := min_le_left _ _
    have hright : min R R' ≤ R' := min_le_right _ _
    have hsub : Metric.closedBall (0 : E4) (min R R') ⊆ Metric.closedBall 0 R :=
      Metric.closedBall_subset_closedBall hleft
    refine ⟨min R R', lt_min hR hR', hleft.trans_lt hR₈,
      hsub.trans hball, hsub.trans hbox,
      hsmooth.mono (Metric.ball_subset_ball hleft), ?_⟩
    intro z hz
    exact hinv' z (Metric.closedBall_subset_closedBall hright hz)

-- Pass the very same slots and limit to every further subsequence.
-- In particular neither the norm bound nor the weak derivative witnesses
-- have to be selected a second time.
set_option maxHeartbeats 2200000 in
private theorem retain_the_same_slots_on_refinements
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
      ∃ B : ℝ, 0 ≤ B ∧
        (∀ l : List (Fin 4), l.length ≤ k+1 → ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B) ∧
        ∀ τ : ℕ → ℕ, StrictMono τ →
          (∀ n, OrderedWeakJets D (k+1) (v (τ n)) ∧
            ((fun z => v (τ n) [] z) =ᵐ[muD] a (s (τ n))) ∧
            (∀ j, (fun z => v (τ n) [j] z) =ᵐ[muD] da (s (τ n)) j)) ∧
          ∀ l : List (Fin 4), l.length ≤ k+1 →
            CauchySeq (fun n => v (τ n) l) ∧
            Tendsto (fun n => v (τ n) l) atTop (𝓝 (q l)) ∧
            ∀ n, ‖v (τ n) l‖ ≤ B := by
  intro K₀ w k D muD hgain
  refine Exists.elim
    (add_uniform_bound_on_the_quarter_ball r s enc a da w k hgain)
    (fun v hv => ?_)
  refine Exists.elim hv (fun q hq => ?_)
  refine Exists.elim hq.2.2.2.2 (fun B hb => ?_)
  refine ⟨v, q, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, B, hb.1, hb.2, ?_⟩
  intro τ hτ
  refine ⟨fun n => hq.1 (τ n), ?_⟩
  intro l hl
  have hlim : Tendsto (fun n => v (τ n) l) atTop (𝓝 (q l)) :=
    (hq.2.2.2.1 l hl).2.comp hτ.tendsto_atTop
  exact ⟨hlim.cauchySeq, hlim, fun n => (hb.2 l hl).2 (τ n)⟩

-- The first selection supplies a nonempty class of uniform representatives.
-- The universal clause below also applies to those selected jointly across
-- a countable collection of charts, with no relation to the first indices.
set_option maxHeartbeats 13000000 in
theorem one_signed_radius_serves_every_uniform_limit_of_the_chosen_physical_gauge :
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
    ∃ r : ℝ,
      0 < r ∧ r < 1 / 8 ∧
      Metric.closedBall (0 : E4) r ⊆ Ball ∧
      Metric.closedBall (0 : E4) r ⊆
        {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) ∧
      (∃ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
        StrictMono s ∧
        (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
          W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) ∧
        ∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) ∧
      ∀ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
      (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
        W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) →
      (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) →
      (∀ τ : ℕ → ℕ, StrictMono τ →
        (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
          W (τ n) i ⟨z,hz⟩ = (as_ (s (τ n)) i).val.1 z) ∧
        ∀ i, Tendsto (fun n => W (τ n) i) atTop (𝓝 (w i))) ∧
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
        ∃ B : ℝ, 0 ≤ B ∧
          (∀ l : List (Fin 4), l.length ≤ k+1 → ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B) ∧
          ∀ τ : ℕ → ℕ, StrictMono τ →
            (∀ n, OrderedWeakJets D (k+1) (v (τ n)) ∧
              ((fun z => v (τ n) [] z) =ᵐ[muD] a (s (τ n))) ∧
              (∀ j, (fun z => v (τ n) [j] z) =ᵐ[muD] da (s (τ n)) j)) ∧
            ∀ l : List (Fin 4), l.length ≤ k+1 →
              CauchySeq (fun n => v (τ n) l) ∧
              Tendsto (fun n => v (τ n) l) atTop (𝓝 (q l)) ∧
              ∀ n, ‖v (τ n) l‖ ≤ B := by
  intro b
  refine Exists.elim
    (the_same_selected_connection_gains_one_strong_order_from_the_true_self_dual_curvatures_in_either_orientation.{u} b)
    (fun θ hsigned => ?_)
  refine ⟨θ, hsigned.1, hsigned.2.1, ?_⟩
  intro Knot disk ν omega S x F hG i rad σ₀ g A D₀ _ _ m basisColor X tr
    δ C₀ E₁ Q C₃ C₆ C_sec ord ell L t α ρ vs Us as_ G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr above P h enc a da
    hν htr hF hfull hselected Ω hΩ hzero K₀

  refine Exists.elim
    (one_physical_subsequence_has_all_signed_strong_orders_on_one_quarter_ball.{u} b)
    (fun θ₀ hfirst => ?_)
  refine Exists.elim
    (hfirst.2.2 S x F hG i rad σ₀ g A D₀ m basisColor X tr
      δ C₀ E₁ Q C₃ C₆ C_sec ord ell L t α ρ vs Us as_
      hν htr hF hfull hselected Ω hΩ hzero)
    (fun s₀ hs₀ => ?_)
  refine Exists.elim hs₀ (fun W₀ hW₀ => ?_)
  refine Exists.elim hW₀ (fun w₀ hw₀ => ?_)
  refine Exists.elim hw₀ (fun R first => ?_)
  have radius := first.2.2.2
  have metric := radius.2.2.2.2
  have fallback : θ < θ₀ → ∃ R' : ℝ, 0 < R' ∧
      ∀ z ∈ Metric.closedBall (0 : E4) R', (h z).PosDef ∧
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ := by
    intro _hlt
    refine select_for_the_signed_threshold b m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec
      ord ell σ₀ ctr (Metric.closedBall ctr rad) (Metric.ball ctr rad) g A D₀
      L t α ρ vs Us as_ htr hselected θ hsigned.1 _ ?_
    intro _s _W _w R' _hs _hW _hw hR' _hsmall _hball _hbox _hsmooth hinv
    exact ⟨R', hR', hinv⟩
  obtain ⟨r, hr, hr₈, hball, hbox, hsmooth, hinv⟩ :=
    adapt_the_outer_radius h R θ₀ θ radius.1 radius.2.1 radius.2.2.1
      radius.2.2.2.1 metric.1 metric.2.1 fallback
  refine ⟨r, hr, hr₈, hball, hbox, hsmooth, hinv,
    ⟨s₀, W₀, w₀, first.1, first.2.1, first.2.2.1⟩, ?_⟩
  intro s W w hW hw
  refine ⟨?_, ?_⟩
  · intro τ hτ
    exact ⟨fun n => hW (τ n), fun j => (hw j).comp hτ.tendsto_atTop⟩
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
  refine retain_the_same_slots_on_refinements r s enc a da w k ?_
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
    ∃ r : ℝ,
      0 < r ∧ r < 1 / 8 ∧
      Metric.closedBall (0 : E4) r ⊆ Ball ∧
      Metric.closedBall (0 : E4) r ⊆
        {z : E4 | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.closedBall (0 : E4) r, (h z).PosDef ∧
        ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) ∧
      (∃ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
        StrictMono s ∧
        (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
          W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) ∧
        ∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) ∧
      ∀ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
      (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
        W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) →
      (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) →
      (∀ τ : ℕ → ℕ, StrictMono τ →
        (∀ n i, ∀ᵐ z ∂(volume : Measure E4).restrict K₀, ∀ hz : z ∈ K₀,
          W (τ n) i ⟨z,hz⟩ = (as_ (s (τ n)) i).val.1 z) ∧
        ∀ i, Tendsto (fun n => W (τ n) i) atTop (𝓝 (w i))) ∧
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
        ∃ B : ℝ, 0 ≤ B ∧
          (∀ l : List (Fin 4), l.length ≤ k+1 → ‖q l‖ ≤ B ∧ ∀ n, ‖v n l‖ ≤ B) ∧
          ∀ τ : ℕ → ℕ, StrictMono τ →
            (∀ n, OrderedWeakJets D (k+1) (v (τ n)) ∧
              ((fun z => v (τ n) [] z) =ᵐ[muD] a (s (τ n))) ∧
              (∀ j, (fun z => v (τ n) [j] z) =ᵐ[muD] da (s (τ n)) j)) ∧
            ∀ l : List (Fin 4), l.length ≤ k+1 →
              CauchySeq (fun n => v (τ n) l) ∧
              Tendsto (fun n => v (τ n) l) atTop (𝓝 (q l)) ∧
              ∀ n, ‖v (τ n) l‖ ≤ B := one_signed_radius_serves_every_uniform_limit_of_the_chosen_physical_gauge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSignedRadiusServesEveryUniformLimitOfTheChosenPhysicalGauge

import KnotHolonomy.ProofExecution20261113.OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombGaugesGiveBothSignedSystemsFromTheirSameFullCurvature
import KnotHolonomy.ProofExecution20261113.OriginalStrongInteriorOrdersForTheActualSemilinearSignedColorSystemOnOneSequence
import KnotHolonomy.ProofExecution20261113.OriginalStrongProjectedInputsOnTheChosenSmallCoreGiveTheSameStrongCoulombFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSmallCoulombCoreHasAllStrongOrdersSuppliedByItsLiteralProjectedWords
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
open OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall OriginalChosenCoulombGaugesGiveBothSignedSystemsFromTheirSameFullCurvature OriginalStrongInteriorOrdersForTheActualSemilinearSignedColorSystemOnOneSequence OriginalStrongProjectedInputsOnTheChosenSmallCoreGiveTheSameStrongCoulombFirstJets OriginalTheActualSmallCoulombCoreHasAllStrongOrdersSuppliedByItsLiteralProjectedWords
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead)
open scoped BoundedContinuousFunction
open private continuous_color_encoding bounded_zeroth_jets from
  KnotHolonomy.ProofExecution20261113.OriginalStrongProjectedInputsOnTheChosenSmallCoreGiveTheSameStrongCoulombFirstJets
open private closed_ordered_test_identities strong_zeroth_slot_reads_the_compact_limit from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualSmallCoulombCoreHasAllStrongOrdersSuppliedByItsLiteralProjectedWords
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 235000000
set_option maxRecDepth 66000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheStrongSignedInteriorGainReadsTheActualSelfDualCurvatureOfTheChosenPhysicalSequence

universe u

-- The output of the geometric comparison is a six-component equality
-- before rescaling. The same gauge and the same dilation act on both sides.
set_option maxHeartbeats 1500000 in
private theorem encoded_rescaled_rows
    (enc : (Fin 4 → V) → C) (t : ℝ) (u : SU2) (Y Z : PairValues)
    (h : ∀ p, Y p = Z p) :
    enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd u (t ^ 2 • Y p)) i) =
    enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd u (t ^ 2 • Z p)) i) := by
  have he : Y = Z := funext h
  cases he
  rfl

-- Compare on the original measure first. Restriction keeps the same sign
-- for every index and does not require representatives of the two-forms
-- to agree at exceptional points.
set_option maxHeartbeats 1500000 in
private theorem signed_forcing_on_window
    (O : Set (Model 4)) (hO : O ⊆ Ball)
    (h : MetricField) (ε t : ℝ) (enc : (Fin 4 → V) → C)
    (Us : ℕ → (Model 4) → SU2) (H Z : ℕ → (Model 4) → PairValues)
    (hrow : ∀ n, ∀ᵐ z ∂μ, ∀ p : Fin 6,
      ε • positiveProjectedPair (h z) (H n z) p + ((1 - ε) / 2) • H n z p =
        Z n z p) :
    let Y := fun n z p =>
      ε • positiveProjectedPair (h z) (H n z) p + ((1 - ε) / 2) • H n z p
    let rhs := fun (U : ℕ → (Model 4) → PairValues) n z =>
      enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
        forcingRead (fun p => actualAd (Us n z) (t ^ 2 • U n z p)) i)
    ∀ n, rhs Y n =ᵐ[(volume : Measure (Model 4)).restrict O] rhs Z n := by
  intro Y rhs n
  have he : rhs Y n =ᵐ[μ] rhs Z n := by
    filter_upwards [hrow n] with z hz
    exact encoded_rescaled_rows enc t (Us n z) (Y n z) (Z n z) hz
  exact ae_restrict_of_ae_restrict_of_subset hO he

-- At order zero only, replace the signed right-hand side by the L²
-- representative of the physical forcing. Keep the principal symbol and
-- both lower order coefficients from this particular signed system.
set_option maxHeartbeats 1500000 in
private theorem signed_representative_equation
    (O : Set (Model 4)) (h : MetricField) (ε : ℝ) (u : ℕ → Slots O)
    (Y R : ℕ → (Model 4) → C) (p : ℕ → Slots O)
    (B : (Model 4) → C →L[ℝ] C) (T : (Model 4) → C →L[ℝ] C →L[ℝ] C)
    (hYR : ∀ n, Y n =ᵐ[(volume : Measure (Model 4)).restrict O] R n)
    (hp : ∀ n, (fun z => p n [] z) =ᵐ[(volume : Measure (Model 4)).restrict O] R n)
    (hsys : ∀ n, (fun z => ∑ j : Fin 4, signedPrincipal (h z) ε j (u n [j] z))
      =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun z => Y n z + B z (u n [] z) + T z (u n [] z) (u n [] z)) :
    ∀ n, (fun z => ∑ j : Fin 4, signedPrincipal (h z) ε j (u n [j] z))
      =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun z => p n [] z + B z (u n [] z) + T z (u n [] z) (u n [] z) := by
  intro n
  have hrep := (hYR n).trans (hp n).symm
  refine (hsys n).trans ?_
  filter_upwards [hrep] with z hz
  exact congrArg (fun y : C => y + B z (u n [] z) + T z (u n [] z) (u n [] z)) hz

set_option maxHeartbeats 5000000 in
theorem the_same_selected_connection_gains_one_strong_order_from_the_true_self_dual_curvatures_in_either_orientation :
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
    let h := fun z => Pᵀ * (g (α z) * P)
    let FL := fun (Y : ASDClosedGraph.TwoForm E) z (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • read Y z a b
    let ξ := fun n z p =>
      t ^ 2 • nativePairRead (FL (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) (α z)) p
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd (Us n z) (ξ n z p)) i)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    actualTraceGraph X tr →
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameFullPhysicalInput S x F hG i rad σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr rad) (Metric.ball ctr rad) g A D L t α ρ vs Us as_ →
    ∀ (r : ℝ), 0 < r → r < 1 / 8 →
    Metric.closedBall (0 : (Model 4)) r ⊆ Ball →
    Metric.closedBall (0 : (Model 4)) r ⊆ {z : (Model 4) | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ContDiffOn ℝ ∞ h (Metric.ball 0 r) →
    (∀ z ∈ Metric.closedBall (0 : (Model 4)) r, (h z).PosDef ∧
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ) →
    let K₀ := Metric.closedBall (0 : (Model 4)) (1/8 : ℝ)
    ∀ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (w : Fin 4 → (↥K₀ →ᵇ V)),
    (∀ n i, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K₀, ∀ hz : z ∈ K₀,
      W n i ⟨z,hz⟩ = (as_ (s n) i).val.1 z) →
    (∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) →
    ∀ (y : (Model 4)) (r₁ : ℝ), 0 < r₁ → Metric.closedBall y r₁ ⊆ Metric.ball 0 r →
    let O := Metric.ball y r₁
    let muO := (volume : Measure (Model 4)).restrict O
    ∀ (k : ℕ) (p : ℕ → Slots O),
      (∀ n, OrderedWeakJets O k (p n) ∧ ((fun z => p n [] z) =ᵐ[muO] R (s n))) →
      (∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => p n l)) →
    ∀ r₂ : ℝ, 0 < r₂ → r₂ < r₁ →
    let D := Metric.ball y r₂
    let muD := (volume : Measure (Model 4)).restrict D
    ∃ (v : ℕ → Slots D) (q : Slots D),
      (∀ n, OrderedWeakJets D (k+1) (v n) ∧
        ((fun z => v n [] z) =ᵐ[muD] a (s n)) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j)) ∧
      OrderedWeakJets D (k+1) q ∧
      (∀ᵐ z ∂muD, ∀ hz : z ∈ K₀, q [] z = enc (fun i => w i ⟨z,hz⟩)) ∧
      ∀ l : List (Fin 4), l.length ≤ k+1 →
        CauchySeq (fun n => v n l) ∧ Tendsto (fun n => v n l) atTop (𝓝 (q l)) := by
  intro b
  obtain ⟨θ, hθ, hsmall, hgain⟩ :=
    bounded_pointwise_color_convergence_and_the_actual_projected_orders_force_one_more_strong_interior_order
  refine ⟨θ, hθ, hsmall, ?_⟩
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
  intro ctr dom read P h FL ξ enc R a da htr hF hfull hselected

  -- The orientation is attached to the actual chart and affine map.
  -- Make the choice on the full sequence, before taking s or shrinking O.
  obtain ⟨ε, hε, hproject⟩ :=
    one_fixed_sign_on_the_selected_ball_identifies_all_actual_signed_rows_with_the_self_dual_field
      S x F hG i rad σ₀ g A D₀ m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
      L t α ρ vs Us as_ hF hfull hselected
  let VA := fun (n : ℕ) (z : (Model 4)) (j : Fin 4) => ∑ a : Fin 4, P a j • A n a (α z)
  let VJ := fun (n : ℕ) (z : (Model 4)) (j l : Fin 4) =>
    ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • D₀ n a b (α z)
  let H : ℕ → Model 4 → PairValues := fun n z => nativePairRead (curvatureRow (VA n z) (VJ n z))
  let Z : ℕ → Model 4 → PairValues := fun n z =>
    nativePairRead (FL (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) (α z))
  have hrow : ∀ n, ∀ᵐ z ∂μ, ∀ p : Fin 6,
      ε • positiveProjectedPair (h z) (H n z) p + ((1 - ε) / 2) • H n z p =
        Z n z p := by
    intro n
    exact (hproject n).mono fun _ hz => hz.2.2
  let Y : ℕ → Model 4 → PairValues := fun n z p =>
    ε • positiveProjectedPair (h z) (H n z) p + ((1 - ε) / 2) • H n z p
  let signedR : ℕ → Model 4 → C := fun n z => enc (fun j => (if j = 0 then (-1 : ℝ) else 1) •
    forcingRead (fun p => actualAd (Us n z) (t ^ 2 • Y n z p)) j)
  obtain ⟨B, T, hB, hT, hfamily⟩ :=
    the_same_chosen_physical_gauges_solve_each_signed_system_with_the_corresponding_rescaled_curvature
      m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr rad) (Metric.ball ctr rad) g A D₀
      L t α ρ vs Us as_ b ε htr hselected

  intro r _hr hr₈ hball hbox hsmooth hinv K₀ s W w hW hw
    y r₁ hr₁ hinside O muO k p hp hcauchy r₂ hr₂ hlt D muD

  -- The inverse-metric hypothesis is on the closed core. Restrict it to
  -- the open one, and keep the closure of O inside the smooth region.
  let core := Metric.ball (0 : (Model 4)) r
  have hcore : IsOpen core := Metric.isOpen_ball
  have hclosed : core ⊆ Metric.closedBall (0 : (Model 4)) r :=
    Metric.ball_subset_closedBall
  have hperiod : core ⊆ {z : (Model 4) | ∀ j : Fin 4, z.ofLp j ∈ Ioo (-Real.pi) Real.pi} :=
    hclosed.trans hbox
  have hgram : ∀ z ∈ core, (h z).PosDef ∧
      ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h z)⁻¹ j k| ≤ θ := by
    intro z hz
    exact hinv z (hclosed hz)
  have hcoreBall : core ⊆ Ball := hclosed.trans hball
  have hunit : Metric.closedBall y r₁ ⊆ Metric.ball (0 : (Model 4)) 1 :=
    hinside.trans hcoreBall
  have hOcore : O ⊆ core := Metric.ball_subset_closedBall.trans hinside
  have hOBall : O ⊆ Ball := hOcore.trans hcoreBall
  have hDO : D ⊆ O := Metric.ball_subset_ball hlt.le
  have hOK : O ⊆ K₀ := by
    have hsmallCore : Metric.closedBall (0 : (Model 4)) r ⊆ K₀ :=
      Metric.closedBall_subset_closedBall hr₈.le
    exact hOcore.trans (hclosed.trans hsmallCore)
  have hDK : D ⊆ K₀ := hDO.trans hOK

  have hBc : ContDiffOn ℝ ∞ B core := hB.mono hcoreBall
  have hTc : ContDiffOn ℝ ∞ T core := hT.mono hcoreBall
  obtain ⟨jets, hjets⟩ := hfamily O hOBall
  let u : ℕ → Slots O := fun n => jets (s n)
  have hu : ∀ n, OrderedWeakJets O 1 (u n) := fun n => (hjets (s n)).1
  have hzero : ∀ n, (fun z => u n [] z) =ᵐ[muO] a (s n) :=
    fun n => (hjets (s n)).2.1
  have hone : ∀ n j, (fun z => u n [j] z) =ᵐ[muO] da (s n) j :=
    fun n => (hjets (s n)).2.2.1
  have hsys : ∀ n,
      (fun z => ∑ j : Fin 4, signedPrincipal (h z) ε j (u n [j] z)) =ᵐ[muO]
        fun z => signedR (s n) z + B z (u n [] z) + T z (u n [] z) (u n [] z) :=
    fun n => (hjets (s n)).2.2.2
  have hforcing : ∀ n, signedR n =ᵐ[muO] R n :=
    signed_forcing_on_window O hOBall h ε t enc Us H Z hrow
  have heq := signed_representative_equation O h ε u
    (fun n => signedR (s n)) (fun n => R (s n)) p B T
    (fun n => hforcing (s n)) (fun n => (hp n).2) hsys

  -- The compact representatives supply precisely the zeroth read used in
  -- the quadratic term, with no replacement of the gauge or its projection.
  have hK : IsCompact K₀ := isCompact_closedBall _ _
  have henc : Continuous enc := continuous_color_encoding b
  let fields := fun (n : ℕ) (z : (Model 4)) (i : Fin 4) => (as_ (s n) i).val.1 z
  have hbounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂muO,
      (∀ n, ‖u n [] z‖ ≤ M) ∧ CauchySeq (fun n => u n [] z) :=
    bounded_zeroth_jets K₀ O hK hOK W w hw enc henc fields u hW hzero

  -- Apply the gain once, before choosing any word or test function.
  have hpjets : ∀ n, OrderedWeakJets O k (p n) := fun n => (hp n).1
  obtain ⟨v, hv, hread, q, hlimit⟩ :=
    hgain core h ε hcore hperiod hε hsmooth hgram
      y r₁ hr₁ hinside hunit k u p B T hBc hTc hu hpjets heq
      hbounded hcauchy r₂ hr₂ hlt

  -- The original first derivatives are preserved by restriction, even
  -- at k = 0. No extraction is needed to identify these reads.
  have hvzero : ∀ n, (fun z => v n [] z) =ᵐ[muD] a (s n) := by
    intro n
    refine (hread n [] (by decide)).trans ?_
    exact ae_restrict_of_ae_restrict_of_subset hDO (hzero n)
  have hvone : ∀ n j, (fun z => v n [j] z) =ᵐ[muD] da (s n) j := by
    intro n j
    refine (hread n [j] (by simp)).trans ?_
    exact ae_restrict_of_ae_restrict_of_subset hDO (hone n j)
  have hq : OrderedWeakJets D (k+1) q :=
    closed_ordered_test_identities D k v q hv (fun l hl => (hlimit l hl).2)
  have hlimzero : Tendsto (fun n => v n []) atTop (𝓝 (q [])) :=
    (hlimit [] (Nat.zero_le _)).2
  refine ⟨v, q, ?_, hq, ?_, hlimit⟩
  · intro n
    exact ⟨hv n, hvzero n, hvone n⟩
  · exact strong_zeroth_slot_reads_the_compact_limit K₀ D hDK W w hw
      enc henc fields v q hW hvzero hlimzero

end KnotHolonomy.ProofExecution20261113.OriginalTheStrongSignedInteriorGainReadsTheActualSelfDualCurvatureOfTheChosenPhysicalSequence

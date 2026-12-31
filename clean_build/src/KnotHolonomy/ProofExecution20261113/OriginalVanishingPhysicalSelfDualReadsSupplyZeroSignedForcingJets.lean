import KnotHolonomy.ProofExecution20261113.OriginalTheStrongSignedInteriorGainReadsTheActualSelfDualCurvatureOfTheChosenPhysicalSequence
import KnotHolonomy.ProofExecution20261113.OriginalSelectedPhysicalWindowsTransferFullMeasureTestsAndEveryTrueTwoFormBound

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
open OriginalSelectedPhysicalWindowsTransferFullMeasureTestsAndEveryTrueTwoFormBound

namespace KnotHolonomy.ProofExecution20261113.OriginalVanishingPhysicalSelfDualReadsSupplyZeroSignedForcingJets

universe u

-- Keep the dilation on the entries throughout.  The six pair reads
-- simply select entries of this very matrix, so no division is needed.
set_option maxHeartbeats 900000 in
private theorem scaled_pairs_vanish
    (t M : ℝ) (B : Fin 4 → Fin 4 → V)
    (h : ∀ j l, ‖t ^ 2 • B j l‖ ≤ M * (0 : ℝ)) :
    ∀ p, t ^ 2 • nativePairRead B p = 0 := by
  intro p
  have hb := h (ASDGeometry.pairFirst p) (ASDGeometry.pairSecond p)
  rw [mul_zero] at hb
  exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))

-- Use a separate test for each form.  The exceptional set can depend
-- on the form, while the point furnished by the test controls all entries.
set_option maxHeartbeats 900000 in
private theorem vanishing_from_full_measure_tests
    {Q : Type*} [MeasurableSpace Q] {Y : Type*}
    (measure : Measure Q) (readFull : Y → Q → ActualReadVector)
    (FL : Y → E4 → Fin 4 → Fin 4 → V) (forms : ℕ → Y)
    (t : ℝ) (α : E4 ≃ₜ E4) (dom window : Set E4)
    (above : E4 → Q → Prop) (Ω : Set Q)
    (hΩ : ∀ z ∈ Ball, ∀ q, above (α z) q → q ∈ Ω)
    (hzero : ∀ n, ∀ᵐ q ∂measure, q ∈ Ω → readFull (forms n) q = 0)
    (htests : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Q → Prop, (∀ᵐ q ∂measure, p q) →
      ∀ᵐ z ∂μ, α z ∈ dom ∧ α z ∈ window ∧
        ∃ q : Q, above (α z) q ∧ p q ∧
          ∀ (Y₀ : Y) (j l : Fin 4),
            ‖t ^ 2 • FL Y₀ (α z) j l‖ ≤ M * ‖readFull Y₀ q‖) :
    ∀ n, ∀ᵐ z ∂μ, ∀ p, t ^ 2 • nativePairRead (FL (forms n) (α z)) p = 0 := by
  obtain ⟨M, _, htransfer⟩ := htests
  intro n
  have hmem : ∀ᵐ z ∂μ, z ∈ Ball := ae_restrict_mem measurableSet_ball
  have htest := htransfer
    (fun q => q ∈ Ω → readFull (forms n) q = 0) (hzero n)
  filter_upwards [hmem, htest] with z hz hztest
  refine Exists.elim hztest.2.2 (fun q hq => ?_)
  have hzq := hq.2.1 (hΩ z hz q hq.1)
  apply scaled_pairs_vanish t M (FL (forms n) (α z))
  intro j l
  have hb := hq.2.2 (forms n) j l
  rw [hzq, norm_zero] at hb
  exact hb

set_option maxHeartbeats 900000 in
private theorem signed_projection_vanishes
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (u : SU2) (f : PairValues) (hf : ∀ p, f p = 0) :
    (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
      colorRead b p.1 ((if p.2 = 0 then (-1 : ℝ) else 1) •
        forcingRead (fun j => actualAd u (f j)) p.2)) : C) = 0 := by
  have had (j : Fin 6) : actualAd u (f j) = 0 := by
    rw [hf j, map_zero]
  have hread (i : Fin 4) :
      forcingRead (fun j => actualAd u (f j)) i = 0 := by
    cases i using Fin.cases
    · rfl
    · simp only [forcingRead, Fin.cases_succ, had, smul_zero]
  have heq : (fun p : Fin 3 × Fin 4 =>
      colorRead b p.1 ((if p.2 = 0 then (-1 : ℝ) else 1) •
        forcingRead (fun j => actualAd u (f j)) p.2)) = 0 := by
    funext p
    simp only [hread, smul_zero, map_zero, Pi.zero_apply]
  exact congrArg (fun g : Fin 3 × Fin 4 → ℝ => (WithLp.toLp 2 g : C)) heq

-- The zero L² representative need only vanish almost everywhere.  This
-- integral identity works for both the test and its directional derivative.
set_option maxHeartbeats 900000 in
private theorem zero_pairing
    (μ : Measure E4) (v : E4 → C) :
    (∫ x, inner ℝ ((0 : Lp C 2 μ) x) (v x) ∂μ) = 0 := by
  calc
    _ = ∫ _ : E4, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero C 2 μ] with x hx
      change (0 : Lp C 2 μ) x = 0 at hx
      rw [hx, inner_zero_left]
    _ = 0 := by simp

set_option maxHeartbeats 900000 in
private theorem zero_ordered_family
    (O : Set E4) (k : ℕ) :
    OrderedWeakJets O k (fun _ => 0 : Slots O) := by
  intro l i _hl v _hv _hc _ht
  let μ := (volume : Measure E4).restrict O
  let dv := fun x => fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  change (∫ x, inner ℝ ((0 : Lp C 2 μ) x) (v x) ∂μ) =
    -(∫ x, inner ℝ ((0 : Lp C 2 μ) x) (dv x) ∂μ)
  rw [zero_pairing μ v, zero_pairing μ dv, neg_zero]

-- Restrict only the original null set.  The same slots work in every
-- order and in particular for the empty word and every one-letter word.
set_option maxHeartbeats 900000 in
private theorem zero_projected_slots
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (core O : Set E4) (hO : O ⊆ core)
    (U : ℕ → E4 → SU2) (f : ℕ → E4 → PairValues)
    (s : ℕ → ℕ)
    (hf : ∀ n, ∀ᵐ z ∂(volume : Measure E4).restrict core,
      ∀ j, f (s n) z j = 0) :
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd (U n z) (f n z p)) i)
    let μ := (volume : Measure E4).restrict O
    let p : ℕ → Slots O := fun _ _ => 0
    ∀ k : ℕ,
      (∀ n, OrderedWeakJets O k (p n) ∧
        ((fun z => p n [] z) =ᵐ[μ] R (s n))) ∧
      ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => p n l) := by
  intro enc R μ p
  have hrep (n : ℕ) : (fun z => p n [] z) =ᵐ[μ] R (s n) := by
    have hrestricted : ∀ᵐ z ∂μ, ∀ j, f (s n) z j = 0 :=
      ae_restrict_of_ae_restrict_of_subset hO (hf n)
    filter_upwards [hrestricted, Lp.coeFn_zero C 2 μ] with z hz hz₀
    have hv : R (s n) z = 0 :=
      signed_projection_vanishes b (U (s n) z) (f (s n) z) hz
    exact (show p n [] z = 0 from hz₀).trans hv.symm
  intro k
  refine ⟨fun n => ⟨zero_ordered_family O k, hrep n⟩, ?_⟩
  intro l _hl
  have hconst : Tendsto (fun n => p n l) atTop (𝓝 (0 : Lp C 2 μ)) :=
    tendsto_const_nhds
  exact hconst.cauchySeq


-- All orders use exactly the same zero slots on every smaller domain.
-- The representative is the signed forcing of the actual self-dual form.
set_option maxHeartbeats 5000000 in
theorem vanishing_physical_self_dual_reads_supply_zero_signed_forcing_jets :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V),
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
    let FL := fun (Y : ASDClosedGraph.TwoForm E) z (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • read Y z a b
    let ξ := fun n z p =>
      t ^ 2 • nativePairRead (FL (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) (α z)) p
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd (Us n z) (ξ n z p)) i)
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    0 < ν →
    SameFullPhysicalInput S x F hG i rad σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr rad) (Metric.ball ctr rad) g A D L t α ρ vs Us as_ →
    ∀ Ω : Set (ASDGeometry.Complement G),
    (∀ z ∈ Ball, ∀ q, above (α z) q → q ∈ Ω) →
    (∀ n, ∀ᵐ q ∂S.measure, q ∈ Ω →
      readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q = 0) →
    ∀ O : Set E4, O ⊆ Ball → ∀ s : ℕ → ℕ,
    let muO := (volume : Measure E4).restrict O
    let p : ℕ → Slots O := fun _ _ => 0
    ∀ k : ℕ,
      (∀ n, OrderedWeakJets O k (p n) ∧ ((fun z => p n [] z) =ᵐ[muO] R (s n))) ∧
      ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => p n l) := by
  intro b Knot disk ν omega S x F hG i rad σ₀ g A D₀ _ _ m basisColor X tr
    δ C₀ E₁ Q C₃ C₆ C_sec ord ell L t α ρ vs Us as_ G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J V
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr dom read P FL ξ enc R above hν hfull hselected Ω hΩ hzero O hO s
  have hphysical : ∀ n, ∀ᵐ z ∂μ, ∀ p, ξ n z p = 0 :=
    vanishing_from_full_measure_tests S.measure (readOriginalFullCurvature S) FL
      (fun n => ASDClosedGraph.selfDualPart E S.metricData.metric (F n))
      t α dom (Metric.ball ctr rad) above Ω hΩ hzero
      (one_uniform_constant_controls_all_rescaled_components_over_the_original_physical_full_measure_set
        S x F hG i rad σ₀ g A D₀ m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
        L t α ρ vs Us as_ hν hfull hselected)
  exact zero_projected_slots b Ball O hO Us ξ s (fun n => hphysical (s n))

private theorem checkedExpected :
  ∀ (b : OrthonormalBasis (Fin 3) ℝ V),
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
    let FL := fun (Y : ASDClosedGraph.TwoForm E) z (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • read Y z a b
    let ξ := fun n z p =>
      t ^ 2 • nativePairRead (FL (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) (α z)) p
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd (Us n z) (ξ n z p)) i)
    let above := fun (z : Model 4) (q : ASDGeometry.Complement G) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a).symm z = q)
        (fun s => ∃ hz : z ∈ atCover S s,
          ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ = q) i
    0 < ν →
    SameFullPhysicalInput S x F hG i rad σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr rad) (Metric.ball ctr rad) g A D L t α ρ vs Us as_ →
    ∀ Ω : Set (ASDGeometry.Complement G),
    (∀ z ∈ Ball, ∀ q, above (α z) q → q ∈ Ω) →
    (∀ n, ∀ᵐ q ∂S.measure, q ∈ Ω →
      readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q = 0) →
    ∀ O : Set E4, O ⊆ Ball → ∀ s : ℕ → ℕ,
    let muO := (volume : Measure E4).restrict O
    let p : ℕ → Slots O := fun _ _ => 0
    ∀ k : ℕ,
      (∀ n, OrderedWeakJets O k (p n) ∧ ((fun z => p n [] z) =ᵐ[muO] R (s n))) ∧
      ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => p n l) := vanishing_physical_self_dual_reads_supply_zero_signed_forcing_jets.{u}

end KnotHolonomy.ProofExecution20261113.OriginalVanishingPhysicalSelfDualReadsSupplyZeroSignedForcingJets

import KnotHolonomy.ProofExecution20261113.OriginalSixteenGaugedPhysicalEntriesGiveTheActualRescaledForcingAndItsInteriorDerivative
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall
import KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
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
open OriginalSixteenGaugedPhysicalEntriesGiveTheActualRescaledForcingAndItsInteriorDerivative
open OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
open OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall
open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
set_option maxHeartbeats 327000000
set_option maxRecDepth 99000
set_option synthInstance.maxHeartbeats 2190000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedRightHandSideReadsOneTrueOrientationOfTheActualSelfDualFieldInEveryChosenPhysicalChart

universe u

private theorem rescale_on_the_restricted_window
    (Ω : Set E4) (hΩ : Ω ⊆ Ball)
    (t : ℝ) (U : E4 → SU2) (Z W : E4 → PairValues)
    (h : ∀ᵐ z ∂μ, ∀ r : Fin 6, Z z r = W z r) :
    (fun z r => actualAd (U z) (t ^ 2 • Z z r)) =ᵐ[(volume : Measure E4).restrict Ω]
      (fun z r => actualAd (U z) (t ^ 2 • W z r)) := by
  have hlocal : ∀ᵐ z ∂(volume : Measure E4).restrict Ω, ∀ r : Fin 6, Z z r = W z r :=
    ae_restrict_of_ae_restrict_of_subset hΩ h
  apply hlocal.mono
  intro z hz
  funext r
  exact congrArg (fun v : V => actualAd (U z) (t ^ 2 • v)) (hz r)

private theorem transfer_signed_reading
    (Ω : Set E4) (enc : (Fin 4 → V) → C) (Z W : E4 → PairValues)
    (h : Z =ᵐ[(volume : Measure E4).restrict Ω] W) :
    (fun z => enc (fun j => (if j = 0 then (-1 : ℝ) else 1) • forcingRead (Z z) j))
      =ᵐ[(volume : Measure E4).restrict Ω]
    (fun z => enc (fun j => (if j = 0 then (-1 : ℝ) else 1) • forcingRead (W z) j)) := by
  let read := fun u : PairValues =>
    enc (fun j => (if j = 0 then (-1 : ℝ) else 1) • forcingRead u j)
  exact h.mono fun _ hz => congrArg read hz

theorem one_true_sign_transports_all_gauged_self_dual_entry_estimates_to_the_same_chosen_weak_equation :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    (i : ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (R σ₀ : ℝ) (g : MetricField) (A : ℕ → Fin 4 → Model 4 → V)
    (D : ℕ → Fin 4 → Fin 4 → Model 4 → V)
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (b : OrthonormalBasis (Fin 3) ℝ V)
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
    let VA := fun n (z : Model 4) (j : Fin 4) => ∑ a : Fin 4, P a j • A n a (α z)
    let VJ := fun n (z : Model 4) (j l : Fin 4) =>
      ∑ a : Fin 4, ∑ b : Fin 4, (P a j * P b l) • D n a b (α z)
    let H := fun n z => nativePairRead (curvatureRow (VA n z) (VJ n z))
    let Y := fun n z => read (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) (α z)
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameFullPhysicalInput S x F hG i R σ₀ g A D →
    SameSelectedPhysicalGauge 3 b X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr R) (Metric.ball ctr R) g A D L t α ρ vs Us as_ →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    (∀ _n : ℕ, ∀ᵐ z ∂μ, α z ∈ dom ∧ α z ∈ Metric.ball ctr R) ∧
    let ξ := fun n z r => t ^ 2 •
      (ε • positiveProjectedPair (h z) (H n z) r + ((1 - ε) / 2) • H n z r)
    let enc := fun W : Fin 4 → V => (WithLp.toLp 2
      (fun j : Fin 3 × Fin 4 => colorRead b j.1 (W j.2)) : C)
    let rhs := fun n z => enc (fun j => (if j = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun r => actualAd (Us n z) (ξ n z r)) j)
    ∀ (s : ℕ → ℕ) (Ω : Set E4), Ω ⊆ Ball →
    ∀ (p : ℝ) (nextStep : Prop),
    (∀ a d, (∃ f : ℕ → E4 → V, (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] (fun z => actualAd (Us (s n) z) (Y (s n) z a d))) ∧
      SameInteriorHolderBounds Ω p f ∧
      (nextStep → (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (f n) x) ∧
        SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (f n))))) →
    (∃ f : ℕ → E4 → C, (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] rhs (s n)) ∧
      SameInteriorHolderBounds Ω p f ∧
      (nextStep → (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (f n) x) ∧
        SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (f n)))) := by
  intro Knot disk ν omega S x F hG i R σ₀ g A D _ _ b X tr
    δ C₀ E₁ Q C₃ C₆ C_sec ord ell L t α ρ vs Us as_ G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ctr dom read P h VA VJ H Y hF hfull hselected

  obtain ⟨ε, hε, hproject⟩ :=
    one_fixed_sign_on_the_selected_ball_identifies_all_actual_signed_rows_with_the_self_dual_field
      S x F hG i R σ₀ g A D 3 b X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell
      L t α ρ vs Us as_ hF hfull hselected
  refine ⟨ε, hε, ?_, ?_⟩
  · intro n
    filter_upwards [hproject n] with z hz
    exact ⟨hz.1, hz.2.1⟩

  let FL := fun n z (j l : Fin 4) =>
    ∑ a : Fin 4, ∑ d : Fin 4, (P a j * P d l) • Y n z a d
  let Z := fun n z => nativePairRead (FL n z)
  let W := fun n z (r : Fin 6) =>
    ε • positiveProjectedPair (h z) (H n z) r + ((1 - ε) / 2) • H n z r
  have hpairs : ∀ n, ∀ᵐ z ∂μ, ∀ r : Fin 6, Z n z r = W n z r := by
    intro n
    filter_upwards [hproject n] with z hz
    intro r
    exact (hz.2.2 r).symm

  intro ξ enc rhs s Ω hΩ p nextStep hentries
  obtain ⟨f, hf, hbound, hderiv⟩ :=
    the_exact_physical_projection_preserves_the_interior_holder_bounds_on_the_gauged_entries_and_their_derivatives
      Ω p nextStep b P t (fun n => Us (s n)) (fun n => Y (s n)) hentries
  refine ⟨f, ?_, hbound, hderiv⟩
  intro n
  have hscaled := rescale_on_the_restricted_window Ω hΩ t (Us (s n)) (Z (s n)) (W (s n))
    (hpairs (s n))
  exact (hf n).trans (transfer_signed_reading Ω enc _ _ hscaled)

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedRightHandSideReadsOneTrueOrientationOfTheActualSelfDualFieldInEveryChosenPhysicalChart

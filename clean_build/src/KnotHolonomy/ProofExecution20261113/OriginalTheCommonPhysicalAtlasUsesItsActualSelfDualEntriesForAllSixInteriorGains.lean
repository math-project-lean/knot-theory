import KnotHolonomy.ProofExecution20261113.OriginalOneThresholdForBothTruePhysicalOrientationsGivesTheTwoLocalDerivativeGainsOnTheChosenGauge
import KnotHolonomy.ProofExecution20261113.OriginalTheSignedRightHandSideReadsOneTrueOrientationOfTheActualSelfDualFieldInEveryChosenPhysicalChart
import KnotHolonomy.ProofExecution20261113.OriginalTheSameSelectedPhysicalAtlasBootstrapsBothActualDerivativesTogetherAtTheThreeInteriorExponents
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
open OriginalOneThresholdForBothTruePhysicalOrientationsGivesTheTwoLocalDerivativeGainsOnTheChosenGauge
open OriginalTheSignedRightHandSideReadsOneTrueOrientationOfTheActualSelfDualFieldInEveryChosenPhysicalChart
open private value_stages derivative_stages from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameSelectedPhysicalAtlasBootstrapsBothActualDerivativesTogetherAtTheThreeInteriorExponents
open scoped BoundedContinuousFunction
set_option maxHeartbeats 428000000
set_option maxRecDepth 121000
set_option synthInstance.maxHeartbeats 2950000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCommonPhysicalAtlasUsesItsActualSelfDualEntriesForAllSixInteriorGains

universe u

private theorem inside_unit_ball
    (Ω : Set E4)
    (hΩ : Ω ⊆ Metric.ball (0 : E4) (1/8)) :
    Ω ⊆ Ball := by
  intro x hx
  have hdist : dist x (0 : E4) < 1/8 := Metric.mem_ball.mp (hΩ hx)
  exact Metric.mem_ball.mpr (hdist.trans (by norm_num : (1 : ℝ)/8 < 1))

/-- At the value stages we only need a representative on this window.
The orientation, subsequence and right hand side are fixed externally. -/
private theorem value_source
    (Ω : Set E4) (p : ℝ) (R : ℕ → E4 → C) (s : ℕ → ℕ)
    (transport :
      ∃ f : ℕ → E4 → C,
        (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] R (s n)) ∧
        SameInteriorHolderBounds Ω p f ∧
        (False → (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (f n) x) ∧
          SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (f n)))) :
    ∃ f : ℕ → E4 → C,
      (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] R (s n)) ∧
      SameInteriorHolderBounds Ω p f := by
  obtain ⟨f, matchesR, bound, _⟩ := transport
  exact ⟨f, matchesR, bound⟩

/-- At the derivative stages keep the same witness for the a.e. identity,
the value bound, pointwise differentiability and the derivative bound. -/
private theorem derivative_source
    (Ω : Set E4) (p : ℝ) (R : ℕ → E4 → C) (s : ℕ → ℕ)
    (transport :
      ∃ f : ℕ → E4 → C,
        (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] R (s n)) ∧
        SameInteriorHolderBounds Ω p f ∧
        (True → (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (f n) x) ∧
          SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (f n)))) :
    ∃ f : ℕ → E4 → C,
      (∀ n, f n =ᵐ[(volume : Measure E4).restrict Ω] R (s n)) ∧
      SameInteriorHolderBounds Ω p f ∧
      (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (f n) x) ∧
      SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (f n)) := by
  obtain ⟨f, matchesR, bound, nextStep⟩ := transport
  exact ⟨f, matchesR, bound, nextStep True.intro⟩

theorem one_threshold_before_the_actual_charts_transfers_six_gains_from_the_sixteen_self_dual_entries_in_the_same_gauges :
  ∃ θ : ℝ, 0 < θ ∧
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm S.bundle) (hG : S.GeometryConditions)
    [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))] {I : Type u}
    (ι : I → ASDGeometry.Complement S.completion ⊕ Completion.Surface disk)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E₁ Q C₃ C₆ C_sec : ℝ)
    (ord ell : I → ℕ) (rad sgn₀ : I → ℝ) (g : I → MetricField)
    (A : I → ℕ → Fin 4 → E4 → V) (D : I → ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : I → E4 ≃L[ℝ] E4) (t : I → ℝ) (α : I → E4 ≃ₜ E4) (ρ : I → ℝ)
    (vs : I → ℕ → GaugeSecondJet) (Us : I → ℕ → E4 → SU2) (as_ : I → ℕ → Fin 4 → X)
    (b : OrthonormalBasis (Fin 3) ℝ V),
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
    let ctr := fun i => Sum.elim (fun a : ASDGeometry.Complement G => (extChartAt (𝓡 4) a) a)
      (fun s => (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) (ι i)
    let raw := fun i (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : ASDGeometry.Complement G =>
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          T.continuousLinearMapAt ℝ (χ.symm z) (Y (χ.symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) (ι i)
    let Y := fun i n z => raw i (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) (α i z)
    let P : I → Matrix (Fin 4) (Fin 4) ℝ := fun i => (fun a j => (L i (S4StereographicMetric.basis j)).ofLp a : Matrix (Fin 4) (Fin 4) ℝ)
    let h := fun i z => (P i)ᵀ * (g i (α i z) * P i)
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let a := fun i n z => enc (fun j => (as_ i n j).val.1 z)
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    (∀ i, SameFullPhysicalInput S x F hG (ι i) (rad i) (sgn₀ i) (g i) (A i) (D i)) →
    0 ≤ δ → 0 ≤ E₁ → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ C_sec →
    actualTraceGraph X tr →
    (∀ i, SameSelectedPhysicalGauge 3 b X tr δ C₀ E₁ Q C₃ C₆ C_sec
      (ord i) (ell i) (sgn₀ i) (ctr i) (Metric.closedBall (ctr i) (rad i))
      (Metric.ball (ctr i) (rad i)) (g i) (A i) (D i)
      (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i)) →
    let B := Metric.closedBall (0 : E4) (1/8)
    let B₀ := Metric.ball (0 : E4) (1/8)
    ∀ (s : ℕ → ℕ) (W : I → ℕ → Fin 4 → (↥B →ᵇ V)) (Z : I → Fin 4 → (↥B →ᵇ V)),
    (∀ i n j, ∀ᵐ x ∂(volume : Measure E4).restrict B,
      ∀ hx : x ∈ B, W i n j ⟨x,hx⟩ = (as_ i (s n) j).val.1 x) →
    (∀ i j, Tendsto (fun n => W i n j) atTop (𝓝 (Z i j))) →
    (∀ i, ∃ D : ℝ, 0 ≤ D ∧
      (∀ n j (x y : ↥B), ‖W i n j x‖ ≤ D ∧
        ‖W i n j x - W i n j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
      ∀ j (x y : ↥B), ‖Z i j x‖ ≤ D ∧
        ‖Z i j x - Z i j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) →
    ∃ (read : I → (Fin 4 → V) ≃L[ℝ] C) (w : I → ℕ → E4 → C) (z : I → E4 → C),
      (∀ i F, read i F = enc F) ∧
      (∀ i n (x : ↥B), w i n x.val = enc (fun j => W i n j x)) ∧
      (∀ i (x : ↥B), z i x.val = enc (fun j => Z i j x)) ∧
      (∀ i n, w i n =ᵐ[(volume : Measure E4).restrict B] a i (s n)) ∧
      ∀ Ω : I → Set E4,
        (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ B₀ ∧ ContDiffOn ℝ ∞ (h i) (Ω i) ∧
          (∀ x ∈ Ω i, (h i x).PosDef) ∧
          (∀ x ∈ Ω i, ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h i x)⁻¹ j k| ≤ θ)) →
        let Dw := fun i n => fderiv ℝ (w i n)
        let Dz := fun i => fderiv ℝ (z i)
        let stage := fun p : ℝ => p = 1/4 ∨ p = 7/12 ∨ p = 11/12
        let H := fun p => ∀ i, SameInteriorHolderLimit (Ω i) p (w i) (z i)
        let J₁ := fun p => ∀ i, SameInteriorHolderLimit (Ω i) p (Dw i) (Dz i)
        let first := ∀ i, (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (w i n) x) ∧
          ∀ x ∈ Ω i, DifferentiableAt ℝ (z i) x
        let entries := fun (p : ℝ) (nextStep : Prop) =>
          ∀ i k l, ∃ f : ℕ → E4 → V,
            (∀ n, f n =ᵐ[(volume : Measure E4).restrict (Ω i)]
              fun z => actualAd (Us i (s n) z) (Y i (s n) z k l)) ∧
            SameInteriorHolderBounds (Ω i) p f ∧
            (nextStep → (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (f n) x) ∧
              SameInteriorHolderBounds (Ω i) p (fun n => fderiv ℝ (f n)))
        H (1/4) ∧
        ((∀ p, stage p → H p → entries p False) →
          (∀ p, stage p → H p) ∧ first ∧ J₁ (1/4) ∧
          ((∀ p, stage p → H p → first → J₁ p → entries p True) →
            (∀ p, stage p → J₁ p) ∧
            ∀ i, (∀ n, ∀ x ∈ Ω i, DifferentiableAt ℝ (Dw i n) x) ∧
              (∀ x ∈ Ω i, DifferentiableAt ℝ (Dz i) x) ∧
              SameInteriorHolderLimit (Ω i) (1/4)
                (fun n => fderiv ℝ (Dw i n)) (fderiv ℝ (Dz i)))) := by
  obtain ⟨θ, hθ, selected⟩ :=
    one_threshold_before_either_sign_and_every_chart_supplies_both_improvements_with_the_actual_signed_forcing
  refine ⟨θ, hθ, ?_⟩
  intro Knot disk ν omega S x F hG _ _ I ι X tr δ C₀ E₁ Q C₃ C₆ C_sec
    ord ell rad sgn₀ g A D L t α ρ vs Us as_ b
    G E J V ctr raw Y P h enc a
    hF hfull hδ hE hQ hC₃ hC₆ hsec htr hselected

  -- Choose the orientation before any subsequence or extensions.
  have orientations (i : I) :=
    one_true_sign_transports_all_gauged_self_dual_entry_estimates_to_the_same_chosen_weak_equation
      S x F hG (ι i) (rad i) (sgn₀ i) (g i) (A i) (D i)
      b X tr δ C₀ E₁ Q C₃ C₆ C_sec (ord i) (ell i)
      (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i)
      hF (hfull i) (hselected i)
  choose ε signs using orientations

  -- Both gains use this same chartwise curvature and signed projection.
  let VA := fun i n (z : E4) (j : Fin 4) =>
    ∑ k : Fin 4, P i k j • A i n k (α i z)
  let VJ := fun i n (z : E4) (j l : Fin 4) =>
    ∑ k : Fin 4, ∑ m : Fin 4, (P i k j * P i m l) • D i n k m (α i z)
  let pairs := fun i n z => nativePairRead (curvatureRow (VA i n z) (VJ i n z))
  let ξ := fun i n z r => t i ^ 2 •
    (ε i • positiveProjectedPair (h i z) (pairs i n z) r +
      ((1 - ε i) / 2) • pairs i n z r)
  let signedR := fun i n z => enc (fun j => (if j = 0 then (-1 : ℝ) else 1) •
    forcingRead (fun r => actualAd (Us i n z) (ξ i n z r)) j)

  intro B B₀ s W Z hagree hconv hbound
  have family (i : I) :=
    selected (ε i) (signs i).1 X tr δ C₀ E₁ Q C₃ C₆ C_sec
      (ord i) (ell i) (sgn₀ i) (ctr i)
      (Metric.closedBall (ctr i) (rad i)) (Metric.ball (ctr i) (rad i))
      (g i) (A i) (D i) (L i) (t i) (α i) (ρ i) (vs i) (Us i) (as_ i) b
      hδ hE hQ hC₃ hC₆ hsec htr (hselected i)
      s (W i) (Z i) (hagree i) (hconv i) (hbound i)
  choose read w z data using family
  refine ⟨read, w, z, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (data i).1
  · intro i
    exact (data i).2.1
  · intro i
    exact (data i).2.2.1
  · intro i
    exact (data i).2.2.2.1
  intro Ω hΩ Dw Dz stage H J₁ first entries
  have window (i : I) :=
    (data i).2.2.2.2 (Ω i) (hΩ i).1 (hΩ i).2.1
  have initial : H (1/4) := by
    intro i
    exact (window i).1 (1/4) (by norm_num) (by norm_num)
  refine ⟨initial, ?_⟩
  have improve (i : I) :=
    (window i).2 (hΩ i).2.2.1 (hΩ i).2.2.2.1 (hΩ i).2.2.2.2
  have transport (i : I) :=
    (signs i).2.2 s (Ω i) (inside_unit_ball (Ω i) (hΩ i).2.1)

  intro supplyValues
  have valuesAndFirst := value_stages Ω w z signedR s initial
    (by
      intro p hp hw i
      exact value_source (Ω i) p (signedR i) s
        (transport i p False (supplyValues p hp hw i)))
    (by
      intro i source hsource p hp hle hw hboundS
      exact (improve i source hsource p hp hle hw hboundS).1)
  obtain ⟨allValues, hfirst, firstLimit⟩ := valuesAndFirst
  refine ⟨allValues, hfirst, firstLimit, ?_⟩
  intro supplyDerivatives
  refine derivative_stages Ω w z signedR s allValues hfirst firstLimit ?_ ?_
  · intro p hp hw hdiff hdw i
    exact derivative_source (Ω i) p (signedR i) s
      (transport i p True (supplyDerivatives p hp hw hdiff hdw i))
  · intro i source hsource p hp hle hw hboundS hdiffS hDw hDS
    exact (improve i source hsource p hp hle hw hboundS).2 (hfirst i) hdiffS hDw hDS

end KnotHolonomy.ProofExecution20261113.OriginalTheCommonPhysicalAtlasUsesItsActualSelfDualEntriesForAllSixInteriorGains

import KnotHolonomy.ProofExecution20261113.OriginalConvergentAlignedSelfDualRowsGiveStrongZerothForcingInTheActualCoulombGauge
import KnotHolonomy.ProofExecution20261113.OriginalTheStrongSignedInteriorGainReadsTheActualSelfDualCurvatureOfTheChosenPhysicalSequence
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoordinatesRecoverTheActualSelfDualRowsOnThePrescribedCoulombBall
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombGaugesGiveBothSignedSystemsFromTheirSameFullCurvature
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
open OriginalTheStrongSignedInteriorGainReadsTheActualSelfDualCurvatureOfTheChosenPhysicalSequence OriginalConvergentAlignedSelfDualRowsGiveStrongZerothForcingInTheActualCoulombGauge
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
  (same_signed_principal_is_smooth_for_the_actual_smooth_metric)
open private signed_forcing_on_window from
  KnotHolonomy.ProofExecution20261113.OriginalTheStrongSignedInteriorGainReadsTheActualSelfDualCurvatureOfTheChosenPhysicalSequence
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 199000000
set_option maxRecDepth 65000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalAlignedSelfDualCoordinatesSupplyTheTrueZerothForcingOnEverySmallPhysicalBall

universe u

-- Evaluate the actual coefficient on an L² representative. The evaluation
-- map is continuous on the entire product, while the coefficient only
-- needs continuity on the open set supporting the restricted measure.
set_option maxHeartbeats 1500000 in
private theorem measurable_linear_slot
    (O : Set (Model 4)) (ho : IsOpen O)
    (A : (Model 4) → C →L[ℝ] C) (hA : ContinuousOn A O)
    (u : Lp C 2 ((volume : Measure (Model 4)).restrict O)) :
    AEStronglyMeasurable (fun z => A z (u z))
      ((volume : Measure (Model 4)).restrict O) := by
  let muO := (volume : Measure (Model 4)).restrict O
  have hcoef : AEStronglyMeasurable A muO :=
    hA.aestronglyMeasurable ho.measurableSet
  have hslot : AEStronglyMeasurable (fun z => u z) muO :=
    Lp.aestronglyMeasurable u
  have heval : Continuous (fun p : (C →L[ℝ] C) × C => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact heval.comp_aestronglyMeasurable (hcoef.prodMk hslot)

set_option maxHeartbeats 1500000 in
private theorem measurable_diagonal_slot
    (O : Set (Model 4)) (ho : IsOpen O)
    (T : (Model 4) → C →L[ℝ] C →L[ℝ] C) (hT : ContinuousOn T O)
    (u : Lp C 2 ((volume : Measure (Model 4)).restrict O)) :
    AEStronglyMeasurable (fun z => T z (u z) (u z))
      ((volume : Measure (Model 4)).restrict O) := by
  let muO := (volume : Measure (Model 4)).restrict O
  have hcoef : AEStronglyMeasurable T muO :=
    hT.aestronglyMeasurable ho.measurableSet
  have hslot : AEStronglyMeasurable (fun z => u z) muO :=
    Lp.aestronglyMeasurable u
  have heval₁ : Continuous (fun p : (C →L[ℝ] C →L[ℝ] C) × C => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have heval₂ : Continuous (fun p : (C →L[ℝ] C) × C => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hpartial : AEStronglyMeasurable (fun z => T z (u z)) muO :=
    heval₁.comp_aestronglyMeasurable (hcoef.prodMk hslot)
  exact heval₂.comp_aestronglyMeasurable (hpartial.prodMk hslot)

-- Positivity and smoothness are available on O. The principal coefficients
-- need no extension across the boundary of this window.
set_option maxHeartbeats 1500000 in
private theorem measurable_signed_principal_sum
    (O : Set (Model 4)) (ho : IsOpen O)
    (h : MetricField) (ε : ℝ)
    (hs : ContDiffOn ℝ ∞ h O) (hp : ∀ z ∈ O, (h z).PosDef)
    (u : Slots O) :
    AEStronglyMeasurable
      (fun z => ∑ j : Fin 4, signedPrincipal (h z) ε j (u [j] z))
      ((volume : Measure (Model 4)).restrict O) := by
  have hcoeff (j : Fin 4) :
      ContinuousOn (fun z => signedPrincipal (h z) ε j) O :=
    (same_signed_principal_is_smooth_for_the_actual_smooth_metric
      O h ε hs hp j).continuousOn
  refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  exact measurable_linear_slot O ho (fun z => signedPrincipal (h z) ε j)
    (hcoeff j) (u [j])

-- Solve the signed equation for its forcing with the very same L²
-- representatives on both sides. The field on the right of hread is the
-- physical input, which has no independent measurability assumption.
set_option maxHeartbeats 1500000 in
private theorem measurable_actual_forcing_from_signed_equation
    (O : Set (Model 4)) (ho : IsOpen O)
    (h : MetricField) (ε : ℝ)
    (hs : ContDiffOn ℝ ∞ h O) (hp : ∀ z ∈ O, (h z).PosDef)
    (B : (Model 4) → C →L[ℝ] C) (T : (Model 4) → C →L[ℝ] C →L[ℝ] C)
    (hB : ContinuousOn B O) (hT : ContinuousOn T O)
    (u : Slots O) (Y R : (Model 4) → C)
    (hread : Y =ᵐ[(volume : Measure (Model 4)).restrict O] R)
    (hsys : (fun z => ∑ j : Fin 4, signedPrincipal (h z) ε j (u [j] z))
      =ᵐ[(volume : Measure (Model 4)).restrict O]
       fun z => Y z + B z (u [] z) + T z (u [] z) (u [] z)) :
    AEStronglyMeasurable R ((volume : Measure (Model 4)).restrict O) := by
  let muO := (volume : Measure (Model 4)).restrict O
  let principal := fun z => ∑ j : Fin 4, signedPrincipal (h z) ε j (u [j] z)
  let linear := fun z => B z (u [] z)
  let quadratic := fun z => T z (u [] z) (u [] z)
  have hmain : AEStronglyMeasurable principal muO :=
    measurable_signed_principal_sum O ho h ε hs hp u
  have hlin : AEStronglyMeasurable linear muO :=
    measurable_linear_slot O ho B hB (u [])
  have hquad : AEStronglyMeasurable quadratic muO :=
    measurable_diagonal_slot O ho T hT (u [])
  have heq : (fun z => principal z - quadratic z - linear z) =ᵐ[muO] R := by
    filter_upwards [hsys, hread] with z hz hR
    change principal z = Y z + linear z + quadratic z at hz
    rw [hz, add_sub_cancel_right, add_sub_cancel_right]
    exact hR
  exact ((hmain.sub hquad).sub hlin).congr heq

set_option maxHeartbeats 6000000 in
theorem the_selected_physical_system_recovers_measurability_and_strong_zeroth_forcing_from_its_aligned_six_rows :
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
    actualTraceGraph X tr →
    (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
    SameFullPhysicalInput S x F hG i rad σ₀ g A D →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E₁ Q C₃ C₆ C_sec ord ell σ₀ ctr
      (Metric.closedBall ctr rad) (Metric.ball ctr rad) g A D L t α ρ vs Us as_ →
    ∀ (O : Set (Model 4)), IsOpen O → IsCompact (closure O) → O ⊆ Ball →
    ContDiffOn ℝ ∞ h O → (∀ z ∈ O, (h z).PosDef) →
    let muO := (volume : Measure (Model 4)).restrict O
    ∀ (s : ℕ → ℕ) (H Q₀ : ℕ → Model 4 → Matrix2),
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂muO, ∀ n (p : Fin 6), ‖ξ (s n) z p‖ ≤ M) →
    (∀ᵐ z ∂muO,
      (∀ n, H n z * Q₀ n z = (Us (s n) z : Matrix2)) ∧
      CauchySeq (fun n => H n z) ∧
      ∀ p : Fin 6, CauchySeq (fun n => Q₀ n z * matrixRead (ξ (s n) z p) * star (Q₀ n z))) →
    ∃ p : ℕ → Slots O,
      (∀ n, OrderedWeakJets O 0 (p n) ∧ ((fun z => p n [] z) =ᵐ[muO] R (s n))) ∧
      ∀ l : List (Fin 4), l.length ≤ 0 → CauchySeq (fun n => p n l) := by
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
  intro ctr read P h FL ξ enc R htr hF hfull hselected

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

  intro O ho hc hOBall hs hp muO s H₀ Q₀ hbound halign
  have hBc : ContinuousOn B O := (hB.mono hOBall).continuousOn
  have hTc : ContinuousOn T O := (hT.mono hOBall).continuousOn
  obtain ⟨jets, hjets⟩ := hfamily O hOBall
  have hsys : ∀ n,
      (fun z => ∑ j : Fin 4, signedPrincipal (h z) ε j (jets n [j] z)) =ᵐ[muO]
        fun z => signedR n z + B z (jets n [] z) +
          T z (jets n [] z) (jets n [] z) :=
    fun n => (hjets n).2.2.2
  have hforcing : ∀ n, signedR n =ᵐ[muO] R n :=
    signed_forcing_on_window O hOBall h ε t enc Us H Z hrow
  have hmeas : ∀ n, AEStronglyMeasurable (R n) muO := by
    intro n
    exact measurable_actual_forcing_from_signed_equation
      O ho h ε hs hp B T hBc hTc (jets n) (signedR n) (R n)
      (hforcing n) (hsys n)

  -- Restrict the recovered measurable reads to the supplied sequence.
  -- The same indices also select both physical factors in the alignment.
  exact the_bounded_physical_six_rows_with_cauchy_aligned_matrices_supply_the_original_strong_forcing_slots
    O b (fun n => Us (s n)) (fun n => ξ (s n)) H₀ Q₀
    ho hc (fun n => hmeas (s n)) hbound halign

end KnotHolonomy.ProofExecution20261113.OriginalAlignedSelfDualCoordinatesSupplyTheTrueZerothForcingOnEverySmallPhysicalBall

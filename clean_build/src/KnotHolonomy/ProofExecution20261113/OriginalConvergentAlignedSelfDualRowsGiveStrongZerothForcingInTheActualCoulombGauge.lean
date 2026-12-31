import KnotHolonomy.ProofExecution20261113.OriginalAlmostEverywhereBoundedColorLimitsGiveStrongConvergenceOfTheQuadraticSignedForcing
import KnotHolonomy.ProofExecution20261113.OriginalStrongProjectedInputsOnTheChosenSmallCoreGiveTheSameStrongCoulombFirstJets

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
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalNormalizedPhysicalGaugesFitEveryPrescribedOpenNeighborhood
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 1200000
set_option maxHeartbeats 30000000

open OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
set_option maxHeartbeats 164000000
set_option maxRecDepth 52000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalGaugedTraceFamiliesSolveOneSignedSystemWithTheirActualProjectedInputs
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (forcingRead)
open scoped BoundedContinuousFunction
set_option maxHeartbeats 209000000
set_option maxRecDepth 70000
open OriginalEachChosenCoulombSequenceSolvesTheSignedSystemOnItsActualAffineMetric OriginalBoundedSignedColorFieldsWithStrongProjectedForcingGainTheSameFirstInteriorDerivatives
set_option maxHeartbeats 234000000

open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)
open private continuous_color_encoding from
  KnotHolonomy.ProofExecution20261113.OriginalStrongProjectedInputsOnTheChosenSmallCoreGiveTheSameStrongCoulombFirstJets
open private lift_cauchy_color_reads from
  KnotHolonomy.ProofExecution20261113.OriginalAlmostEverywhereBoundedColorLimitsGiveStrongConvergenceOfTheQuadraticSignedForcing
set_option maxHeartbeats 108000000
set_option maxRecDepth 42000

namespace KnotHolonomy.ProofExecution20261113.OriginalConvergentAlignedSelfDualRowsGiveStrongZerothForcingInTheActualCoulombGauge

-- Work at one point. Only the product is known to be in SU2. In particular
-- the right-hand adjoint has to be expanded in reverse order, without ever
-- taking an inverse of either factor.
private theorem adjoint_matrix_in_the_aligned_frame
    (U : SU2) (A : V) (h q : Matrix2)
    (heq : h * q = (U : Matrix2)) :
    matrixRead (actualAd U A) =
      h * (q * matrixRead A * star q) * star h := by
  have hread :
      matrixRead (actualAd U A) =
        (U : Matrix2) * matrixRead A * (↑(U⁻¹ : SU2) : Matrix2) :=
    the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2 U A
  have hinv : (↑(U⁻¹ : SU2) : Matrix2) = star (U : Matrix2) := rfl
  calc
    matrixRead (actualAd U A) =
        (U : Matrix2) * matrixRead A * star (U : Matrix2) := by
          rw [hread, hinv]
    _ = (h * q) * matrixRead A * star (h * q) := by rw [heq]
    _ = h * (q * matrixRead A * star q) * star h := by
          rw [star_mul]
          simp only [mul_assoc]

-- The inverse projection is used on the converging matrix sequence itself.
-- The identity on the fiber is needed only at finite n, so no hypothesis
-- about the image of the limiting matrix is required.
private theorem recover_convergent_adjoint_row
    (U : ℕ → SU2) (A : ℕ → V)
    (H Q : ℕ → Matrix2)
    (heq : ∀ n, H n * Q n = (U n : Matrix2))
    (hH : CauchySeq H)
    (hA : CauchySeq (fun n => Q n * matrixRead (A n) * star (Q n))) :
    ∃ v : V, Tendsto (fun n => actualAd (U n) (A n)) atTop (𝓝 v) := by
  let T : ℕ → Matrix2 := fun n => Q n * matrixRead (A n) * star (Q n)
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hH
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete
    (show CauchySeq T from hA)
  have hstar : Tendsto (fun n => star (H n)) atTop (𝓝 (star h)) :=
    hh.star
  have hprod :
      Tendsto (fun n => H n * T n * star (H n))
        atTop (𝓝 (h * t * star h)) :=
    (hh.mul ht).mul hstar
  let Y : ℕ → V := fun n => actualAd (U n) (A n)
  have hmatrix :
      (fun n => matrixRead (Y n)) = fun n => H n * T n * star (H n) := by
    funext n
    exact adjoint_matrix_in_the_aligned_frame (U n) (A n) (H n) (Q n) (heq n)
  have hy : Tendsto (fun n => matrixRead (Y n)) atTop (𝓝 (h * t * star h)) := by
    rw [hmatrix]
    exact hprod
  obtain ⟨read, project, hread, _, hid, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hrecover (y : V) : project (matrixRead y) = y := by
    rw [← hread y]
    change (project.comp read) y = y
    rw [hid]
    rfl
  have hproj :
      Tendsto (fun n => project (matrixRead (Y n))) atTop
        (𝓝 (project (h * t * star h))) :=
    (project.continuous.tendsto _).comp hy
  refine ⟨project (h * t * star h), ?_⟩
  change Tendsto Y atTop _
  simpa only [hrecover] using hproj

-- All six coordinates use the same H and Q. Their uniform norm bound comes
-- directly from the isometry on V, independently of the size of H and Q.
private theorem six_adjoint_rows_in_the_same_ball
    (U : ℕ → SU2) (A : ℕ → PairValues)
    (H Q : ℕ → Matrix2)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ n (p : Fin 6), ‖A n p‖ ≤ M)
    (heq : ∀ n, H n * Q n = (U n : Matrix2))
    (hH : CauchySeq H)
    (hA : ∀ p : Fin 6,
      CauchySeq (fun n => Q n * matrixRead (A n p) * star (Q n))) :
    let Y : ℕ → PairValues := fun n p => actualAd (U n) (A n p)
    (∀ n, Y n ∈ Metric.closedBall (0 : PairValues) M) ∧
    ∃ y : PairValues, Tendsto Y atTop (𝓝 y) := by
  intro Y
  have hbound (n : ℕ) (p : Fin 6) : ‖Y n p‖ ≤ M := by
    change ‖actualAd (U n) (A n p)‖ ≤ M
    rw [(actualAd (U n)).norm_map]
    exact hb n p
  have hball (n : ℕ) : Y n ∈ Metric.closedBall (0 : PairValues) M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hM).mpr (hbound n)
  have hcoord (p : Fin 6) :
      ∃ v : V, Tendsto (fun n => Y n p) atTop (𝓝 v) :=
    recover_convergent_adjoint_row U (fun n => A n p) H Q heq hH (hA p)
  choose y hy using hcoord
  have hlim : Tendsto Y atTop (𝓝 y) := tendsto_pi_nhds.mpr hy
  exact ⟨hball, y, hlim⟩

-- Keep the scalar equation at index zero and the three doubled self-dual
-- reads at the successor indices. The sign acts before the color encoding.
private theorem continuous_signed_forcing_read
    (b : OrthonormalBasis (Fin 3) ℝ V) :
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    Continuous (fun A : PairValues => enc (fun i =>
      (if i = 0 then (-1 : ℝ) else 1) • forcingRead A i)) := by
  intro enc
  have hforcing (i : Fin 4) :
      Continuous (fun A : PairValues => forcingRead A i) := by
    refine Fin.cases ?_ (fun r => ?_) i
    · simpa only [forcingRead, Fin.cases_zero] using
        (continuous_const : Continuous (fun _ : PairValues => (0 : V)))
    · let p := OriginalCoulombGaugeHasItsActualFourCoordinateRows.firstPairs r
      have heval : Continuous (fun A : PairValues => A p) :=
        _root_.continuous_apply p
      have hdouble : Continuous (fun A : PairValues => (2 : ℝ) • A p) :=
        (continuous_const : Continuous (fun _ : PairValues => (2 : ℝ))).smul heval
      simpa only [forcingRead, Fin.cases_succ, p] using hdouble
  let signed : PairValues → Fin 4 → V := fun A i =>
    (if i = 0 then (-1 : ℝ) else 1) • forcingRead A i
  have hsigned : Continuous signed := by
    apply continuous_pi
    intro i
    have hs : Continuous (fun _ : PairValues =>
        if i = 0 then (-1 : ℝ) else 1) := continuous_const
    exact hs.smul (hforcing i)
  have henc : Continuous enc := continuous_color_encoding b
  exact henc.comp hsigned

-- A single compact set controls all pointwise sequences, including those
-- with different limiting six-tuples. No measurable choice of limits enters
-- the argument, since the measurable functions are the prescribed reads.
private theorem bounded_color_reads_of_the_aligned_rows
    (ν : Measure E4) (U : ℕ → E4 → SU2)
    (A : ℕ → E4 → PairValues) (H Q : ℕ → E4 → Matrix2)
    (f : PairValues → C) (hf : Continuous f)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ᵐ z ∂ν, ∀ n (p : Fin 6), ‖A n z p‖ ≤ M)
    (halign : ∀ᵐ z ∂ν,
      (∀ n, H n z * Q n z = (U n z : Matrix2)) ∧
      CauchySeq (fun n => H n z) ∧
      ∀ p : Fin 6,
        CauchySeq (fun n => Q n z * matrixRead (A n z p) * star (Q n z))) :
    let r := fun n z => f (fun p => actualAd (U n z) (A n z p))
    ∃ B : ℝ, ∀ᵐ z ∂ν,
      (∀ n, ‖r n z‖ ≤ B) ∧ CauchySeq (fun n => r n z) := by
  intro r
  let K := Metric.closedBall (0 : PairValues) M
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨B, ?_⟩
  filter_upwards [hb, halign] with z hz ha
  let Y : ℕ → PairValues := fun n p => actualAd (U n z) (A n z p)
  have hpoint :
      (∀ n, Y n ∈ K) ∧ ∃ y : PairValues, Tendsto Y atTop (𝓝 y) :=
    six_adjoint_rows_in_the_same_ball
      (fun n => U n z) (fun n => A n z)
      (fun n => H n z) (fun n => Q n z)
      M hM hz ha.1 ha.2.1 ha.2.2
  obtain ⟨hmem, y, hy⟩ := hpoint
  have hread : Tendsto (fun n => r n z) atTop (𝓝 (f y)) :=
    (hf.tendsto y).comp hy
  exact ⟨fun n => hB (Y n) (hmem n), hread.cauchySeq⟩

theorem the_bounded_physical_six_rows_with_cauchy_aligned_matrices_supply_the_original_strong_forcing_slots :
  ∀ (O : Set E4) (b : OrthonormalBasis (Fin 3) ℝ V) (Us : ℕ → E4 → SU2)
    (ξ : ℕ → E4 → PairValues) (H Q : ℕ → E4 → Matrix2),
    let muO := (volume : Measure E4).restrict O
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd (Us n z) (ξ n z p)) i)
    IsOpen O → IsCompact (closure O) →
    (∀ n, AEStronglyMeasurable (R n) muO) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂muO, ∀ n (p : Fin 6), ‖ξ n z p‖ ≤ M) →
    (∀ᵐ z ∂muO,
      (∀ n, H n z * Q n z = (Us n z : Matrix2)) ∧
      CauchySeq (fun n => H n z) ∧
      ∀ p : Fin 6, CauchySeq (fun n => Q n z * matrixRead (ξ n z p) * star (Q n z))) →
    ∃ (p : ℕ → Slots O),
      (∀ n, OrderedWeakJets O 0 (p n) ∧ ((fun z => p n [] z) =ᵐ[muO] R n)) ∧
      ∀ l : List (Fin 4), l.length ≤ 0 → CauchySeq (fun n => p n l) := by
  intro O b Us ξ H Q muO enc R _ho hc hmeas hbound halign
  obtain ⟨M, hM, hb⟩ := hbound
  let f : PairValues → C := fun A => enc (fun i =>
    (if i = 0 then (-1 : ℝ) else 1) • forcingRead A i)
  have hf : Continuous f := continuous_signed_forcing_read b
  have hcontrol : ∃ B : ℝ, ∀ᵐ z ∂muO,
      (∀ n, ‖R n z‖ ≤ B) ∧ CauchySeq (fun n => R n z) :=
    bounded_color_reads_of_the_aligned_rows
      muO Us ξ H Q f hf M hM hb halign
  obtain ⟨B, hB⟩ := hcontrol
  have hfinite : (volume : Measure E4) O < ⊤ :=
    (measure_mono (subset_closure : O ⊆ closure O)).trans_lt hc.measure_lt_top
  letI : IsFiniteMeasure muO := isFiniteMeasure_restrict.mpr hfinite.ne
  obtain ⟨q, hq, hrep⟩ :=
    lift_cauchy_color_reads (μ := muO) R hmeas B hB

  -- At order zero the weak test equation would require a negative length.
  -- Set all unused slots to zero and preserve the chosen L² class at [].
  let p : ℕ → Slots O := fun n l =>
    match l with
    | [] => q n
    | _ :: _ => 0
  have hempty (n : ℕ) : p n [] = q n := rfl
  have hweak (n : ℕ) : OrderedWeakJets O 0 (p n) := by
    intro word i hlt
    exact False.elim (Nat.not_lt_zero _ hlt)
  have hsame (n : ℕ) : (fun z => p n [] z) =ᵐ[muO] R n := by
    rw [hempty]
    exact hrep n
  refine ⟨p, fun n => ⟨hweak n, hsame n⟩, ?_⟩
  intro l hl
  cases l with
  | nil => exact hq
  | cons i l => exact False.elim (Nat.not_succ_le_zero _ hl)

end KnotHolonomy.ProofExecution20261113.OriginalConvergentAlignedSelfDualRowsGiveStrongZerothForcingInTheActualCoulombGauge

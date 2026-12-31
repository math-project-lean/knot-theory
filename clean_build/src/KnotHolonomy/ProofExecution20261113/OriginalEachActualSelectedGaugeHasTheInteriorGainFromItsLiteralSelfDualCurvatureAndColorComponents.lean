import KnotHolonomy.ProofExecution20261113.OriginalOneSelectedGaugeAndItsExactPhysicalProjectionSupplyAllScalarSystemsInTheActualAffineCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
import KnotHolonomy.ProofExecution20261113.OriginalTheActualClosedBallColorReadingsGiveTheSameInteriorHolderLimitsOnAllPhysicalSubwindows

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
open OriginalTheSameActualPhysicalGaugesProduceUniformScalarWeakSixthPowerSystemsForTheirRepresentatives
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (signedRaw)
set_option maxHeartbeats 245000000
open OriginalOneSelectedGaugeAndItsExactPhysicalProjectionSupplyAllScalarSystemsInTheActualAffineCoordinates
open OriginalInteriorConvergenceForTheTwoActualFrechetDerivativesOfTheSignedVectorEquation
open OriginalTheActualClosedBallColorReadingsGiveTheSameInteriorHolderLimitsOnAllPhysicalSubwindows
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (derivativeColor)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
set_option maxHeartbeats 314000000
set_option maxRecDepth 87000
set_option synthInstance.maxHeartbeats 2200000

namespace KnotHolonomy.ProofExecution20261113.OriginalEachActualSelectedGaugeHasTheInteriorGainFromItsLiteralSelfDualCurvatureAndColorComponents

/-- Read the same closed-ball functions in the literal coordinates used
in the equation. No change to the continuous representatives is needed. -/
private theorem exact_readings_on_closed_ball
    (B : Set E4)
    (read : (Fin 4 → V) ≃L[ℝ] C)
    (enc : (Fin 4 → V) → C)
    (hread : ∀ F, read F = enc F)
    (W : ℕ → Fin 4 → (↥B →ᵇ V))
    (Z : Fin 4 → (↥B →ᵇ V))
    (u : ℕ → Fin 4 → E4 → V)
    (w : ℕ → E4 → C) (z : E4 → C)
    (hW : ∀ n (x : ↥B), w n x.val = read (fun j => W n j x))
    (hZ : ∀ x : ↥B, z x.val = read (fun j => Z j x))
    (hu : ∀ n, w n =ᵐ[(volume : Measure E4).restrict B]
      fun x => read (fun j => u n j x)) :
    (∀ n (x : ↥B), w n x.val = enc (fun j => W n j x)) ∧
    (∀ x : ↥B, z x.val = enc (fun j => Z j x)) ∧
    (∀ n, w n =ᵐ[(volume : Measure E4).restrict B]
      fun x => enc (fun j => u n j x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x
    exact (hW n x).trans (hread (fun j => W n j x))
  · intro x
    exact (hZ x).trans (hread (fun j => Z j x))
  · intro n
    filter_upwards [hu n] with x hx
    exact hx.trans (hread (fun j => u n j x))

/-- On each compact subset keep both uniform convergence and the common
eventual bound, including the endpoint exponent. -/
private theorem initial_limits_on_subwindows
    (U : Set E4) (w : ℕ → E4 → C) (z : E4 → C)
    (hcompact : ∀ K : Set E4, IsCompact K → K ⊆ U →
      TendstoUniformlyOn w z atTop K ∧
      ∀ p : ℝ, 0 < p → p ≤ 1/3 →
      let good := fun (L : ℝ) (f : E4 → C) =>
        (∀ x ∈ K, ‖f x‖ ≤ L) ∧
        ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ L * dist x y ^ p
      ∀ᶠ L : ℝ in atTop, (∀ n, good L (w n)) ∧ good L z)
    (Ω : Set E4) (hΩ : Ω ⊆ U) :
    ∀ p : ℝ, 0 < p → p ≤ 1/3 → SameInteriorHolderLimit Ω p w z := by
  intro p hp hp₃ K hK hsub
  have hKU : K ⊆ U := hsub.trans hΩ
  obtain ⟨hconv, hbound⟩ := hcompact K hK hKU
  exact ⟨hconv, hbound p hp hp₃⟩

/-- The two equalities start on different sets. They are used on the
same test domain, where the selected gauge supplies the scalar system. -/
private theorem restrict_both_representatives
    (Ω O : Set E4)
    (hΩ : Ω ⊆ Metric.ball (0 : E4) (1/8))
    (hO : O ⊆ Ω)
    (a R : ℕ → E4 → C) (s : ℕ → ℕ)
    (w S : ℕ → E4 → C)
    (hw : ∀ n, w n =ᵐ[(volume : Measure E4).restrict
      (Metric.closedBall (0 : E4) (1/8))] a (s n))
    (hS : ∀ n, S n =ᵐ[(volume : Measure E4).restrict Ω] R (s n)) :
    O ⊆ innerBall ∧
    ∀ n, (w n =ᵐ[(volume : Measure E4).restrict O] a (s n)) ∧
      (S n =ᵐ[(volume : Measure E4).restrict O] R (s n)) := by
  have hsmall : O ⊆ Metric.ball (0 : E4) (1/8) := hO.trans hΩ
  have hclosed : O ⊆ Metric.closedBall (0 : E4) (1/8) :=
    hsmall.trans Metric.ball_subset_closedBall
  have hinner : O ⊆ innerBall :=
    hsmall.trans (Metric.ball_subset_ball (by norm_num))
  refine ⟨hinner, ?_⟩
  intro n
  exact ⟨ae_restrict_of_ae_restrict_of_subset hclosed (hw n),
    ae_restrict_of_ae_restrict_of_subset hO (hS n)⟩

/-- The coefficient functions are the single pair chosen before passing
to the subsequence. Their domains also contain all smaller test sets. -/
private theorem smooth_coefficients_on_subwindow
    (Ω : Set E4) (hΩ : Ω ⊆ Metric.ball (0 : E4) (1/8))
    (B : E4 → C →L[ℝ] C)
    (T : E4 → C →L[ℝ] C →L[ℝ] C)
    (hB : ContDiffOn ℝ ∞ B Ball)
    (hT : ContDiffOn ℝ ∞ T Ball) :
    ContDiffOn ℝ ∞ B Ω ∧ ContDiffOn ℝ ∞ T Ω := by
  have hsub : Ω ⊆ Ball :=
    hΩ.trans (Metric.ball_subset_ball (by norm_num))
  exact ⟨hB.mono hsub, hT.mono hsub⟩

/-- Reindex the weak system before applying interior regularity. The
sixth-power constant works for all open tests and all selected indices.
Only the redundant size bound for the undifferentiated row is dropped. -/
private theorem same_scalar_jets_on_all_tests
    (h : MetricField)
    (B : E4 → C →L[ℝ] C)
    (T : E4 → C →L[ℝ] C →L[ℝ] C)
    (a R : ℕ → E4 → C)
    (jets : ℕ → Fin 3 → Fin 4 → Fin 4 → E4 → ℝ)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (rows : ∀ O : Set E4, IsOpen O → O ⊆ innerBall →
      let m := (volume : Measure E4).restrict O
      ∀ (i₀ : ℕ) (v F : E4 → C),
        v =ᵐ[m] a i₀ → F =ᵐ[m] R i₀ →
        let H := fun x => F x + B x (v x) + T x (v x) (v x)
        ∀ c : Fin 3,
          let y := fun (i : Fin 4) (x : E4) => (v x).ofLp (c,i)
          let D := jets i₀ c
          (∀ i, MemLp (y i) 6 m ∧ (eLpNorm (y i) 6 m).toReal ≤ Λ) ∧
          (∀ j i, MemLp (D j i) 6 m ∧ (eLpNorm (D j i) 6 m).toReal ≤ Λ ∧
            lebesgueWeakJet O (y i) (D j i) j) ∧
          (∀ᵐ x ∂m, ∀ k : Fin 4,
            (∑ j, ∑ i, signedRaw (h x) 1 k j i * D j i x) = (H x).ofLp (c,k)))
    (s : ℕ → ℕ)
    (Ω : Set E4) (hΩ : Ω ⊆ Metric.ball (0 : E4) (1/8))
    (w S : ℕ → E4 → C)
    (hw : ∀ n, w n =ᵐ[(volume : Measure E4).restrict
      (Metric.closedBall (0 : E4) (1/8))] a (s n))
    (hS : ∀ n, S n =ᵐ[(volume : Measure E4).restrict Ω] R (s n)) :
    let J := fun n => jets (s n)
    let y := fun (v : E4 → C) (t : Fin 3 × Fin 4) (x : E4) => (v x).ofLp t
    let H := fun (n : ℕ) (x : E4) => S n x + B x (w n x) + T x (w n x) (w n x)
    ∃ L : ℝ, 0 < L ∧ ∀ O : Set E4, IsOpen O → O ⊆ Ω →
      let m := (volume : Measure E4).restrict O
      ∀ n c, (∀ i, MemLp (y (w n) (c,i)) 6 m) ∧
        (∀ j i, MemLp (J n c j i) 6 m ∧ (eLpNorm (J n c j i) 6 m).toReal ≤ L ∧
          lebesgueWeakJet O (y (w n) (c,i)) (J n c j i) j) ∧
        (∀ᵐ x ∂m, ∀ k, (∑ j, ∑ i, signedRaw (h x) 1 k j i * J n c j i x) =
          y (H n) (c,k) x) := by
  intro J y H
  refine ⟨Λ, hΛ, ?_⟩
  intro O hO hsub m n c
  obtain ⟨hinner, hagree⟩ :=
    restrict_both_representatives Ω O hΩ hsub a R s w S hw hS
  obtain ⟨hwO, hSO⟩ := hagree n
  obtain ⟨hvalue, hderivative, hequation⟩ :=
    rows O hO hinner (s n) (w n) (S n) hwO hSO c
  exact ⟨fun i => (hvalue i).1, hderivative, hequation⟩


theorem one_threshold_serves_all_selected_gauges_and_all_refinements_with_the_actual_projected_forcing :
  ∃ θ : ℝ, 0 < θ ∧
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (δ C₀ E Q C₃ C₆ C_sec : ℝ)
    (ν ell : ℕ) (sgn₀ : ℝ) (c : E4) (K U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (ρ : ℝ)
    (vs : ℕ → GaugeSecondJet) (Us : ℕ → E4 → SU2) (as_ : ℕ → Fin 4 → X)
    (b : OrthonormalBasis (Fin 3) ℝ V),
    let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
    let h := fun z => Pᵀ * (g (α z) * P)
    let VA := fun n (z : E4) (i : Fin 4) => ∑ k : Fin 4, P k i • A n k (α z)
    let VJ := fun n (z : E4) (i j : Fin 4) =>
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)
    let ξ := fun n z p => t ^ 2 • positiveProjectedPair (h z)
      (nativePairRead (curvatureRow (VA n z) (VJ n z))) p
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let R := fun n z => enc (fun i => (if i = 0 then (-1 : ℝ) else 1) •
      forcingRead (fun p => actualAd (Us n z) (ξ n z p)) i)
    let a := fun n z => enc (fun i => (as_ n i).val.1 z)
    0 ≤ δ → 0 ≤ E → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ C_sec →
    actualTraceGraph X tr →
    SameSelectedPhysicalGauge 3 b X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    let B := Metric.closedBall (0 : E4) (1/8)
    let B₀ := Metric.ball (0 : E4) (1/8)
    ∀ (s : ℕ → ℕ) (W : ℕ → Fin 4 → (↥B →ᵇ V)) (Z : Fin 4 → (↥B →ᵇ V)),
    (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict B,
      ∀ hx : x ∈ B, W n j ⟨x,hx⟩ = (as_ (s n) j).val.1 x) →
    (∀ j, Tendsto (fun n => W n j) atTop (𝓝 (Z j))) →
    (∃ D : ℝ, 0 ≤ D ∧
      (∀ n j (x y : ↥B), ‖W n j x‖ ≤ D ∧
        ‖W n j x - W n j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) ∧
      ∀ j (x y : ↥B), ‖Z j x‖ ≤ D ∧
        ‖Z j x - Z j y‖ ≤ D * dist x y ^ (1 / 3 : ℝ)) →
    ∃ (read : (Fin 4 → V) ≃L[ℝ] C) (w : ℕ → E4 → C) (z : E4 → C),
      (∀ F, read F = enc F) ∧
      (∀ n (x : ↥B), w n x.val = enc (fun j => W n j x)) ∧
      (∀ x : ↥B, z x.val = enc (fun j => Z j x)) ∧
      (∀ n, w n =ᵐ[(volume : Measure E4).restrict B] a (s n)) ∧
      ∀ Ω : Set E4, IsOpen Ω → Ω ⊆ B₀ →
        (∀ p : ℝ, 0 < p → p ≤ 1/3 → SameInteriorHolderLimit Ω p w z) ∧
        (ContDiffOn ℝ ∞ h Ω → (∀ x ∈ Ω, (h x).PosDef) →
          (∀ x ∈ Ω, ∀ j k : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) j k - (h x)⁻¹ j k| ≤ θ) →
          ∀ S : ℕ → E4 → C, (∀ n, S n =ᵐ[(volume : Measure E4).restrict Ω] R (s n)) →
          ∀ p : ℝ, 0 < p → p ≤ 1 →
          SameInteriorHolderLimit Ω p w z → SameInteriorHolderBounds Ω p S →
          let D := fun n => fderiv ℝ (w n)
          let R := fderiv ℝ z
          let diff := fun u : E4 → C => ∀ x ∈ Ω, DifferentiableAt ℝ u x
          let first := (∀ n, diff (w n)) ∧ diff z
          ((p + 1/3 < 1 → SameInteriorHolderLimit Ω (p + 1/3) w z) ∧
            (1 < p + 1/3 → first ∧ SameInteriorHolderLimit Ω (p + 1/3 - 1) D R)) ∧
          (first → (∀ n, diff (S n)) → SameInteriorHolderLimit Ω p D R →
            SameInteriorHolderBounds Ω p (fun n => fderiv ℝ (S n)) →
            (p + 1/3 < 1 → SameInteriorHolderLimit Ω (p + 1/3) D R) ∧
            (1 < p + 1/3 →
              (∀ n, ∀ x ∈ Ω, DifferentiableAt ℝ (D n) x) ∧
              (∀ x ∈ Ω, DifferentiableAt ℝ R x) ∧
              SameInteriorHolderLimit Ω (p + 1/3 - 1)
                (fun n => fderiv ℝ (D n)) (fderiv ℝ R)))) := by
  -- The choice of threshold precedes the metric, gauge and subsequence.
  obtain ⟨θ, hθ, improve⟩ :=
    one_inverse_metric_threshold_improves_both_derivatives_of_the_actual_fields_on_every_compact_interior_set
  refine ⟨θ, hθ, ?_⟩
  intro _ _ X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ b P h VA VJ ξ enc R a
    hδ hE hQ hC₃ hC₆ hsec htr hselected

  -- Fix both coefficients and the common weak estimate for the whole
  -- family, with the projected right-hand side determined by this gauge.
  obtain ⟨Blin, T, hBlin, hT, Λ, hΛ, rows⟩ :=
    the_actual_chosen_color_gauge_furnishes_the_same_sixth_power_weak_equation_in_every_open_affine_window
      X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
      L t α ρ vs Us as_ b hδ hE hQ hC₃ hC₆ hsec htr hselected
  intro B B₀ s W Z hagree hconv hbound

  -- Use the supplied closed-ball representatives on the given sequence.
  -- Their continuous extensions are fixed before Ω or S is introduced.
  let u : ℕ → Fin 4 → E4 → V := fun n j => (as_ (s n) j).val.1
  obtain ⟨read, hread, extend⟩ :=
    the_actual_twelve_coordinate_map_and_the_same_continuous_representatives_supply_every_lower_interior_exponent b
  obtain ⟨w, z, hW, hZ, hu, hcompact⟩ :=
    extend W Z u hagree hconv hbound
  obtain ⟨hwW, hzZ, hw⟩ :=
    exact_readings_on_closed_ball B read enc hread W Z u w z hW hZ hu
  have hwsel : ∀ n, w n =ᵐ[(volume : Measure E4).restrict B] a (s n) := hw
  refine ⟨read, w, z, hread, hwW, hzZ, hwsel, ?_⟩
  intro Ω hopen hsub
  refine ⟨initial_limits_on_subwindows B₀ w z hcompact Ω hsub, ?_⟩

  -- The assumption on the metric and the forcing is needed only here.
  intro hh hpos hinv S hS
  obtain ⟨hBΩ, hTΩ⟩ :=
    smooth_coefficients_on_subwindow Ω hsub Blin T hBlin hT
  let jets : ℕ → Fin 3 → Fin 4 → Fin 4 → E4 → ℝ :=
    fun n => derivativeColor b (as_ n)
  have hweak := same_scalar_jets_on_all_tests h Blin T a R jets Λ hΛ rows
    s Ω hsub w S hwsel hS
  exact improve Ω hopen h hh hpos hinv Blin T hBΩ hTΩ
    w z S (fun n => derivativeColor b (as_ (s n))) hweak

end KnotHolonomy.ProofExecution20261113.OriginalEachActualSelectedGaugeHasTheInteriorGainFromItsLiteralSelfDualCurvatureAndColorComponents

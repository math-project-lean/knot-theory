import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualPhysicalGaugesProduceUniformScalarWeakSixthPowerSystemsForTheirRepresentatives
import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalEachChosenCoulombSequenceSolvesTheSignedSystemOnItsActualAffineMetric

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSelectedGaugeAndItsExactPhysicalProjectionSupplyAllScalarSystemsInTheActualAffineCoordinates

open private chart_reads projected_chart_reads projected_physical_rows from
  KnotHolonomy.ProofExecution20261113.OriginalEachChosenCoulombSequenceSolvesTheSignedSystemOnItsActualAffineMetric

private theorem affine_metric_on_closed_ball
    (h g' g₀ : MetricField) (ψ : E4 → E4)
    (hread : ∀ z, h z = g₀ (ψ z))
    (hext : ∀ z ∈ ClosedBall, g' z = g₀ (ψ z)) :
    ∀ z ∈ ClosedBall, h z = g' z := by
  intro z hz
  exact (hread z).trans (hext z hz).symm

private theorem affine_metric_on_window
    (h g' : MetricField)
    (heq : ∀ z ∈ ClosedBall, h z = g' z)
    (O : Set E4) (hsub : O ⊆ innerBall) :
    h =ᵐ[(volume : Measure E4).restrict O] g' := by
  have hOB : O ⊆ Ball := hsub.trans (Metric.ball_subset_ball (by norm_num))
  have hball : ∀ᵐ z ∂(volume : Measure E4).restrict O, z ∈ Ball :=
    ae_restrict_of_ae_restrict_of_subset hOB
      (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  filter_upwards [hball] with z hz
  exact heq z (Metric.ball_subset_closedBall hz)

/-- The extension intervenes only in the scalar principal coefficient.
All derivatives and the full right-hand side are left unchanged. -/
private theorem transport_scalar_rows
    (h g' : MetricField) (O : Set E4)
    (hlocal : h =ᵐ[(volume : Measure E4).restrict O] g')
    (D : Fin 4 → Fin 4 → E4 → ℝ) (H : E4 → C) (r : Fin 3)
    (hrows : ∀ᵐ x ∂(volume : Measure E4).restrict O, ∀ k : Fin 4,
      (∑ j, ∑ i, signedRaw (g' x) 1 k j i * D j i x) = (H x).ofLp (r,k)) :
    ∀ᵐ x ∂(volume : Measure E4).restrict O, ∀ k : Fin 4,
      (∑ j, ∑ i, signedRaw (h x) 1 k j i * D j i x) = (H x).ofLp (r,k) := by
  filter_upwards [hlocal, hrows] with x hx hrow
  intro k
  rw [hx]
  exact hrow k

theorem the_actual_chosen_color_gauge_furnishes_the_same_sixth_power_weak_equation_in_every_open_affine_window :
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
    ∃ (B : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ B Ball ∧ ContDiffOn ℝ ∞ T Ball ∧
      ∃ Λ : ℝ, 0 < Λ ∧
      ∀ (O : Set E4), IsOpen O → O ⊆ innerBall →
      let muO := (volume : Measure E4).restrict O
      ∀ (n : ℕ) (w : E4 → C) (S : E4 → C),
        w =ᵐ[muO] a n → S =ᵐ[muO] R n →
        let H := fun x => S x + B x (w x) + T x (w x) (w x)
        ∀ c₁ : Fin 3,
          let y := fun (i : Fin 4) (x : E4) => (w x).ofLp (c₁,i)
          let D := derivativeColor b (as_ n) c₁
          (∀ i, MemLp (y i) 6 muO ∧ (eLpNorm (y i) 6 muO).toReal ≤ Λ) ∧
          (∀ j i, MemLp (D j i) 6 muO ∧ (eLpNorm (D j i) 6 muO).toReal ≤ Λ ∧
            lebesgueWeakJet O (y i) (D j i) j) ∧
          (∀ᵐ x ∂muO, ∀ k : Fin 4,
            (∑ j, ∑ i, signedRaw (h x) 1 k j i * D j i x) = (H x).ofLp (c₁,k)) := by
  intro _ _ X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ b P h VA VJ ξ enc R a
    hδ hE hQ hC₃ hC₆ hsec htr hselected

  -- Retain the original witnesses in their dependency order. Neither the
  -- chart nor the gauge is chosen again when extracting the metric rows.
  unfold SameSelectedPhysicalGauge at hselected
  have bounds := hselected.2.2.2.2.2.2.2.2.2
  refine Exists.elim bounds (fun M estimate => ?_)
  have densities := estimate.2.2
  refine Exists.elim densities (fun e energy => ?_)
  let ψ := fun z : E4 => L.symm c + t • z
  have hα : ⇑α = fun z => L (ψ z) := energy.2.1
  have hchart : ∀ z : E4, α z = L (ψ z) := fun z => congrFun hα z
  have stage := energy.2.2.2.2.2.2.2
  have geometry := stage.2.2.2.2
  refine Exists.elim geometry (fun g' restG => ?_)
  refine Exists.elim restG (fun G restD => ?_)
  refine Exists.elim restD (fun d restN => ?_)
  refine Exists.elim restN (fun N localData => ?_)
  have hsmooth : ∀ i j, ContDiff ℝ ∞ (fun z => g' z i j) := localData.1
  have hagree := localData.2.1
  have hpos : ∀ z ∈ ClosedBall, (g' z).PosDef := by
    intro z hz
    exact (hagree z hz).1
  have hmetric : physicalCoefficientRows g' d G N := localData.2.2.1

  -- Identify the normalized metric and the native jet before applying
  -- the curvature and the projection. This comparison holds everywhere.
  let g₀ := fun y : E4 => Pᵀ * (g (L y) * P)
  let A₀ := fun (n : ℕ) (i : Fin 4) (y : E4) =>
    ∑ k : Fin 4, P k i • A n k (L y)
  let J₀ := fun (n : ℕ) (i j : Fin 4) (y : E4) =>
    ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (L y)
  let F₀ := fun n y =>
    curvatureRow (fun i => A₀ n i y) (fun i j => J₀ n i j y)
  let ξ₀ := fun n y => positiveProjectedPair (g₀ y) (nativePairRead (F₀ n y))
  let ξsel : ℕ → E4 → PairValues := fun n z p => t ^ 2 • ξ₀ n (ψ z) p
  have reads := chart_reads L α ψ P g A J hchart
  have hg : ∀ z, h z = g₀ (ψ z) := reads.1
  have hA : ∀ n z, VA n z = fun i => A₀ n i (ψ z) := reads.2.1
  have hJ : ∀ n z, VJ n z = fun i j => J₀ n i j (ψ z) := reads.2.2
  have hξ : ∀ n z p, ξ n z p = ξsel n z p :=
    projected_chart_reads t ψ h g₀ VA VJ A₀ J₀ hg hA hJ

  -- Only on the closed ball do we identify the smooth metric extension
  -- with the pullback. Keep g' in the divergence equation and in the rows.
  have heq : ∀ z ∈ ClosedBall, h z = g' z :=
    affine_metric_on_closed_ball h g' g₀ ψ hg (fun z hz => (hagree z hz).2.1)
  have families := localData.2.2.2.2.2
  refine Exists.elim families (fun Axs restF => ?_)
  refine Exists.elim restF (fun Fs restFour => ?_)
  refine Exists.elim restFour (fun as₄ rowsAndTransfer => ?_)
  have rows := rowsAndTransfer.1
  let F : ℕ → Fin 4 → Fin 4 → E4 → V := fun n i j z => Fs n i j z
  let u := fun (n : ℕ) (i : Fin 4) => (as_ n i).val
  let val := fun n (z : E4) i => (u n i).1 z

  -- Take the L⁴ representative, divergence and adjoint curvature from one
  -- row. The projected input is supplied on the weighted measure itself.
  have hfam : ∀ n,
      (∀ i, (fun z : E4 => as₄ n i z) =ᵐ[μ] fun z => (u n i).1 z) ∧
      metricDelta d G (u n) =ᵐ[μ] (0 : E4 → V) ∧
      (∀ᵐ z ∂μ, ∀ i j,
        curvatureRow (val n z) (fun k l => (u n l).2 k z) i j =
          actualAd (Us n z) (F n i j z)) ∧
      (∀ᵐ z ∂physicalVolume Ball d, ∀ p,
        positiveProjectedPair (g' z) (nativePairRead (fun i j => F n i j z)) p =
          ξ n z p) := by
    intro n
    have row := rows n
    have gauge := row.2.2.2.2
    have boundary := gauge.2.2.2.2.2
    have hdelta := boundary.2.1
    have hfour := boundary.2.2.1
    have curvature := boundary.2.2.2.2.2
    have hadjoint := curvature.1
    have hproj := curvature.2.2.1
    exact ⟨hfour, hdelta, hadjoint,
      projected_physical_rows g' d (F n) (ξ n) (ξsel n) (t ^ 2 * M) (hξ n) hproj⟩

  -- Both size estimates are projections of those very same selected rows.
  have hM : 0 ≤ M := estimate.1
  have hbound : ∀ n, ‖as₄ n‖ ≤ δ := by
    intro n
    have gauge := (rows n).2.2.2.2
    have boundary := gauge.2.2.2.2.2
    have hstrict : ‖as₄ n‖ < δ := boundary.2.2.2.1
    exact hstrict.le
  have hphys : ∀ n,
      SamePhysicalLocalW16 b (as_ n) (as₄ n) d E 8 Q C₃ C₆ C_sec M := by
    intro n
    have gauge := (rows n).2.2.2.2
    have boundary := gauge.2.2.2.2.2
    have curvature := boundary.2.2.2.2.2
    exact curvature.2.2.2.2

  -- Choose one budget before choosing a window or either representative.
  obtain ⟨B, T, hB, hT, Λ, hΛ, hsystem⟩ :=
    the_same_physical_trace_family_gives_the_ordered_scalar_weak_equations_with_one_uniform_sixth_power_bound
      b X tr as_ as₄ g' G d N ξ Us F htr hsmooth hpos hmetric hfam
      E Q C₃ C₆ C_sec δ M hE hQ hC₃ hC₆ hsec hδ hM hbound hphys
  refine ⟨B, T, hB, hT, Λ, hΛ, ?_⟩
  intro O hO hsub muO n w S hw hS H c₁ y D
  have hlocal : h =ᵐ[muO] g' := affine_metric_on_window h g' heq O hsub
  obtain ⟨hvalue, hweak, hrows⟩ := hsystem O hO hsub n w S hw hS c₁
  exact ⟨hvalue, hweak, transport_scalar_rows h g' O hlocal D H c₁ hrows⟩

end KnotHolonomy.ProofExecution20261113.OriginalOneSelectedGaugeAndItsExactPhysicalProjectionSupplyAllScalarSystemsInTheActualAffineCoordinates

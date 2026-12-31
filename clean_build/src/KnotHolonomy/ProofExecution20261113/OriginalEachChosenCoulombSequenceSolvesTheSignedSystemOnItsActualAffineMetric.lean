import KnotHolonomy.ProofExecution20261113.OriginalChosenCoulombWindowRetainsItsActualGaugeAndOuterDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalGaugedTraceFamiliesSolveOneSignedSystemWithTheirActualProjectedInputs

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEachChosenCoulombSequenceSolvesTheSignedSystemOnItsActualAffineMetric

-- All three pullbacks are read at the same point. In particular the first
-- index of J is still the derivative index after the change of coordinates.
private theorem chart_reads
    (L : E4 ≃L[ℝ] E4) (α : E4 ≃ₜ E4) (ψ : E4 → E4)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (hα : ∀ z, α z = L (ψ z)) :
    let h := fun z => Pᵀ * (g (α z) * P)
    let g₀ := fun x => Pᵀ * (g (L x) * P)
    let VA := fun n (z : E4) (i : Fin 4) => ∑ k : Fin 4, P k i • A n k (α z)
    let VJ := fun n (z : E4) (i j : Fin 4) =>
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)
    let A₀ := fun n (i : Fin 4) x => ∑ k : Fin 4, P k i • A n k (L x)
    let J₀ := fun n (i j : Fin 4) x =>
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (L x)
    (∀ z, h z = g₀ (ψ z)) ∧
    (∀ n z, VA n z = fun i => A₀ n i (ψ z)) ∧
    (∀ n z, VJ n z = fun i j => J₀ n i j (ψ z)) := by
  intro h g₀ VA VJ A₀ J₀
  refine ⟨?_, ?_, ?_⟩
  · intro z
    change Pᵀ * (g (α z) * P) = Pᵀ * (g (L (ψ z)) * P)
    rw [hα z]
  · intro n z
    funext i
    change (∑ k : Fin 4, P k i • A n k (α z)) =
      ∑ k : Fin 4, P k i • A n k (L (ψ z))
    rw [hα z]
  · intro n z
    funext i j
    change (∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (α z)) =
      ∑ k : Fin 4, ∑ l : Fin 4, (P k i * P l j) • J n k l (L (ψ z))
    rw [hα z]

-- The t² factor acts on the already projected pair. The selected curvature
-- representative will enter separately through the physical-volume identity.
private theorem projected_chart_reads
    (t : ℝ) (ψ : E4 → E4) (h g₀ : MetricField)
    (VA : ℕ → E4 → Fin 4 → V) (VJ : ℕ → E4 → Fin 4 → Fin 4 → V)
    (A₀ : ℕ → Fin 4 → E4 → V) (J₀ : ℕ → Fin 4 → Fin 4 → E4 → V)
    (hg : ∀ z, h z = g₀ (ψ z))
    (hA : ∀ n z, VA n z = fun i => A₀ n i (ψ z))
    (hJ : ∀ n z, VJ n z = fun i j => J₀ n i j (ψ z)) :
    let F₀ := fun n x => curvatureRow (fun i => A₀ n i x) (fun i j => J₀ n i j x)
    let ξ₀ := fun n x => positiveProjectedPair (g₀ x) (nativePairRead (F₀ n x))
    ∀ n z p, t ^ 2 • positiveProjectedPair (h z)
      (nativePairRead (curvatureRow (VA n z) (VJ n z))) p =
        t ^ 2 • ξ₀ n (ψ z) p := by
  intro F₀ ξ₀ n z p
  have hF : curvatureRow (VA n z) (VJ n z) = F₀ n (ψ z) := by
    rw [hA n z, hJ n z]
  rw [hg z, hF]

private theorem projected_physical_rows
    (g' : MetricField) (d : E4 → ℝ)
    (F : Fin 4 → Fin 4 → E4 → V)
    (ξ ξsel : E4 → PairValues) (bound : ℝ)
    (hξ : ∀ z p, ξ z p = ξsel z p)
    (hsel : ∀ᵐ z ∂physicalVolume Ball d, ∀ p,
      ‖ξsel z p‖ ≤ bound ∧
        positiveProjectedPair (g' z) (nativePairRead (fun i j => F i j z)) p = ξsel z p) :
    ∀ᵐ z ∂physicalVolume Ball d, ∀ p,
      positiveProjectedPair (g' z) (nativePairRead (fun i j => F i j z)) p = ξ z p := by
  filter_upwards [hsel] with z hz
  intro p
  exact (hz p).2.trans (hξ z p).symm

-- No measurability of O is needed to restrict membership in the open ball.
private theorem principal_on_subwindow
    (h g' : MetricField)
    (heq : ∀ z ∈ ClosedBall, h z = g' z)
    (O : Set E4) (hO : O ⊆ Ball) (v : Slots O) :
    let muO := (volume : Measure E4).restrict O
    (fun z => ∑ j : Fin 4, signedPrincipal (h z) 1 j (v [j] z)) =ᵐ[muO]
      fun z => ∑ j : Fin 4, signedPrincipal (g' z) 1 j (v [j] z) := by
  intro muO
  have hball : ∀ᵐ z ∂muO, z ∈ Ball :=
    ae_restrict_of_ae_restrict_of_subset hO (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  filter_upwards [hball] with z hz
  have hz' : z ∈ ClosedBall := Metric.ball_subset_closedBall hz
  change (∑ j : Fin 4, signedPrincipal (h z) 1 j (v [j] z)) =
    ∑ j : Fin 4, signedPrincipal (g' z) 1 j (v [j] z)
  rw [heq z hz']

theorem the_chosen_original_gauges_solve_the_signed_system_with_their_exact_rescaled_projection_and_weak_derivatives :
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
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
    let da := fun n j z => enc (fun i => (as_ n i).val.2 j z)
    actualTraceGraph X tr →
    SameSelectedPhysicalGauge m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J L t α ρ vs Us as_ →
    ∃ (B : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ B Ball ∧ ContDiffOn ℝ ∞ T Ball ∧
      ∀ O : Set E4, O ⊆ Ball →
      let muO := (volume : Measure E4).restrict O
      ∃ v : ℕ → Slots O, ∀ n, OrderedWeakJets O 1 (v n) ∧
        ((fun z => v n [] z) =ᵐ[muO] a n) ∧
        (∀ j, (fun z => v n [j] z) =ᵐ[muO] da n j) ∧
        ((fun z => ∑ j : Fin 4, signedPrincipal (h z) 1 j (v n [j] z)) =ᵐ[muO]
          fun z => R n z + B z (v n [] z) + T z (v n [] z) (v n [] z)) := by
  intro _ _ m basisColor X tr δ C₀ E Q C₃ C₆ C_sec ν ell sgn₀ c K U g A J
    L t α ρ vs Us as_ b P h VA VJ ξ enc R a da htr hselected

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
  have heq : ∀ z ∈ ClosedBall, h z = g' z := by
    intro z hz
    have hext : g' z = g₀ (ψ z) := (hagree z hz).2.1
    exact (hg z).trans hext.symm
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

  -- The family theorem chooses B and T once, before O and n. The input
  -- passed to the adjoint is already ξ, so only the principal side changes.
  obtain ⟨B, T, hB, hT, hsystem⟩ :=
    the_same_trace_family_has_one_ordered_signed_system_with_fixed_linear_and_quadratic_corrections
      b X tr as_ as₄ g' G d N ξ Us F htr hsmooth hpos hmetric hfam
  refine ⟨B, T, hB, hT, ?_⟩
  intro O hO muO
  obtain ⟨v, hv⟩ := hsystem O hO
  refine ⟨v, ?_⟩
  intro n
  have hn := hv n
  have hjet : OrderedWeakJets O 1 (v n) := hn.1
  have hzero : (fun z => v n [] z) =ᵐ[muO] a n := hn.2.1
  have hone : ∀ j, (fun z => v n [j] z) =ᵐ[muO] da n j := hn.2.2.1
  have hsource :
      (fun z => ∑ j : Fin 4, signedPrincipal (g' z) 1 j (v n [j] z)) =ᵐ[muO]
        fun z => R n z + B z (v n [] z) + T z (v n [] z) (v n [] z) :=
    hn.2.2.2
  have hprincipal := principal_on_subwindow h g' heq O hO (v n)
  exact ⟨hjet, hzero, hone, hprincipal.trans hsource⟩

end KnotHolonomy.ProofExecution20261113.OriginalEachChosenCoulombSequenceSolvesTheSignedSystemOnItsActualAffineMetric

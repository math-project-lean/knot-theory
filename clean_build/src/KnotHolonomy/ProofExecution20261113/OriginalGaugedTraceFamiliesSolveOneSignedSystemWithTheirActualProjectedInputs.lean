import KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombCorrectionIsTheSameSmoothLinearAndBilinearFieldOnTheTwelveColors
import KnotHolonomy.ProofExecution20261113.OriginalTheActualCoulombGraphSolvesTheSignedInteriorEquationWithItsOrderedColorJet

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace metricDelta FieldJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd bracket curvatureRow)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume lebesgueWeakJet coordinateDerivative)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C pair3 signedPrincipal same_signed_principal_has_its_literal_trace_and_self_dual_rows)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (Slots)
set_option maxHeartbeats 94000000
set_option maxRecDepth 33000
set_option synthInstance.maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 116000000
set_option maxHeartbeats 154000000
set_option maxRecDepth 52000
open OriginalSignedCoulombCorrectionIsTheSameSmoothLinearAndBilinearFieldOnTheTwelveColors OriginalTheActualCoulombGraphSolvesTheSignedInteriorEquationWithItsOrderedColorJet
set_option maxHeartbeats 192000000

namespace KnotHolonomy.ProofExecution20261113.OriginalGaugedTraceFamiliesSolveOneSignedSystemWithTheirActualProjectedInputs

theorem the_same_trace_family_has_one_ordered_signed_system_with_fixed_linear_and_quadratic_corrections :
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
    (g G : MetricField) (ρ : E4 → ℝ) (N : Sphere → Fin 4 → ℝ)
    (ξ : ℕ → E4 → PairValues) (U : ℕ → E4 → SU2) (F : ℕ → Fin 4 → Fin 4 → E4 → V),
    let u : ℕ → FieldJet 2 := fun n i => (a n i).val
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let ext := fun R : PairValues => enc (fun a =>
      (if a = 0 then (-1 : ℝ) else 1) • forcingRead R a)
    let val := fun n x i => (u n i).1 x
    let adj := fun n x p => actualAd (U n x) (ξ n x p)
    actualTraceGraph X tr →
    (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) →
    (∀ x ∈ ClosedBall, (g x).PosDef) →
    physicalCoefficientRows g ρ G N →
    (∀ n,
       (∀ i, (fun x : E4 => a₄ n i x) =ᵐ[μ] fun x => (a n i).val.1 x) ∧
       metricDelta ρ G (u n) =ᵐ[μ] (0 : E4 → V) ∧
       (∀ᵐ x ∂μ, ∀ i j, curvatureRow (val n x) (fun k l => (u n l).2 k x) i j =
          actualAd (U n x) (F n i j x)) ∧
       (∀ᵐ x ∂physicalVolume Ball ρ, ∀ p,
          positiveProjectedPair (g x) (nativePairRead (fun i j => F n i j x)) p = ξ n x p)) →
    ∃ (A : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ A Ball ∧ ContDiffOn ℝ ∞ T Ball ∧
      ∀ O : Set E4, O ⊆ Ball →
      let muO := (volume : Measure E4).restrict O
      ∃ J : ℕ → Slots O, ∀ n, OrderedWeakJets O 1 (J n) ∧
        ((fun x => J n [] x) =ᵐ[muO] fun x => enc (val n x)) ∧
        (∀ j, (fun x => J n [j] x) =ᵐ[muO] fun x => enc (fun i => (u n i).2 j x)) ∧
        ((fun x => ∑ j : Fin 4, signedPrincipal (g x) 1 j (J n [j] x)) =ᵐ[muO]
          fun x => ext (adj n x) + A x (J n [] x) + T x (J n [] x) (J n [] x)) := by
  intro _ _ b X tr a a₄ g G ρ N ξ U F u enc ext val adj htr hg hp hmetric hfam
  -- Select the operators before restricting and before choosing any jet.
  obtain ⟨A, T, hA, hT, hsplit⟩ :=
    the_actual_signed_forcing_splits_as_the_projected_row_plus_smooth_linear_and_quadratic_terms
      b g G ρ N hg hp hmetric
  refine ⟨A, T, hA, hT, ?_⟩
  intro O hO muO
  -- O need not be measurable. Membership in the ambient open ball suffices.
  have hball : ∀ᵐ x ∂muO, x ∈ Ball :=
    ae_restrict_of_ae_restrict_of_subset hO (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  have supply := fun n : ℕ =>
    the_actual_trace_graph_and_gauged_curvature_solve_the_signed_twelve_component_equation_on_each_subwindow
      b X tr (a n) (a₄ n) g G ρ N (ξ n) (U n) (F n)
      htr (hfam n).1 hmetric (hfam n).2.1 (hfam n).2.2.1 (hfam n).2.2.2 O hO
  let J : ℕ → Slots O := fun n => Classical.choose (supply n)
  refine ⟨J, ?_⟩
  intro n
  have hn := Classical.choose_spec (supply n)
  refine ⟨hn.1, hn.2.1, hn.2.2.1, ?_⟩
  have hzero : (fun x => J n [] x) =ᵐ[muO] fun x => enc (val n x) := hn.2.1
  -- Keep the original first slots and change the right side only.
  refine hn.2.2.2.trans ?_
  filter_upwards [hball, hzero] with x hx hread
  change J n [] x = enc (val n x) at hread
  change _ = ext (adj n x) + A x (J n [] x) + T x (J n [] x) (J n [] x)
  rw [hread]
  exact hsplit x hx (val n x) (adj n x)

end KnotHolonomy.ProofExecution20261113.OriginalGaugedTraceFamiliesSolveOneSignedSystemWithTheirActualProjectedInputs

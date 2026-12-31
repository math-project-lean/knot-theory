import KnotHolonomy.ProofExecution20261113.OriginalGaugedTraceFamiliesSolveOneSignedSystemWithTheirActualProjectedInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16
import KnotHolonomy.ProofExecution20261113.OriginalGoodBallHolderGivesItsActualStrongCurvature
import KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets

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
open OriginalGaugedTraceFamiliesSolveOneSignedSystemWithTheirActualProjectedInputs
open OriginalGoodBallCoulombHasItsSameHolderFields
open OriginalGoodBallHolderGivesItsActualStrongCurvature (the_actual_uniform_physical_w16_gives_the_same_holder_input)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (signedRaw)
set_option maxHeartbeats 192000000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameActualPhysicalGaugesProduceUniformScalarWeakSixthPowerSystemsForTheirRepresentatives

open private signedPrincipal_row from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open private euclidean_sum_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

/-- Restrict first, then change representatives. Finiteness for the real
norm comparison comes from the original graph on the larger domain. -/
private theorem restrict_sixth_bound
    {O : Set E4} (hsub : O ⊆ innerBall)
    {f y : E4 → ℝ} {L : ℝ}
    (hf : MemLp f 6 ((volume : Measure E4).restrict innerBall))
    (hb : (eLpNorm f 6 ((volume : Measure E4).restrict innerBall)).toReal ≤ L)
    (hy : y =ᵐ[(volume : Measure E4).restrict O] f) :
    MemLp y 6 ((volume : Measure E4).restrict O) ∧
    (eLpNorm y 6 ((volume : Measure E4).restrict O)).toReal ≤ L := by
  have hm : (volume : Measure E4).restrict O ≤ volume.restrict innerBall :=
    Measure.restrict_mono_set volume hsub
  have hlocal := hf.mono_measure hm
  refine ⟨MemLp.ae_eq hy.symm hlocal, ?_⟩
  rw [eLpNorm_congr_ae hy]
  exact (ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f hm)).trans hb

/-- A test supported in O is already a whole-space test for the old row.
Only the integral against the differentiated test needs a new integrand. -/
private theorem restrict_whole_row
    {O : Set E4} (hO : IsOpen O) (hsub : O ⊆ innerBall)
    {u y D : E4 → ℝ} {j : Fin 4}
    (hrow : WholeWeakRow innerBall j u D)
    (hy : y =ᵐ[(volume : Measure E4).restrict O] u) :
    lebesgueWeakJet O y D j := by
  have hsmall : WholeWeakRow O j u D := by
    intro φ hφ hc hs
    exact hrow φ hφ hc (hs.trans hsub)
  have hlocal : lebesgueWeakJet O u D j :=
    (the_actual_local_tests_are_the_same_whole_supported_tests O hO j u D).mpr hsmall
  intro φ hφ hc hs
  obtain ⟨hleft, hright, hidentity⟩ := hlocal φ hφ hc hs
  have hmul :
      (fun x => u x * coordinateDerivative φ j x)
        =ᵐ[(volume : Measure E4).restrict O]
      (fun x => y x * coordinateDerivative φ j x) :=
    hy.symm.mul Filter.EventuallyEq.rfl
  refine ⟨hleft, hright.congr hmul, ?_⟩
  exact hidentity.trans (congrArg Neg.neg (integral_congr_ae hmul))

/-- Work with the same graph witness for all value and derivative slots.
The field slot is indexed by i and differentiation is in direction j. -/
private theorem graph_on_open_window
    {O : Set E4} (hO : IsOpen O) (hsub : O ⊆ innerBall)
    (u y : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ)
    (v : _root_.KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeSuppliesItsActualLocalW16.Graph6) (hv : SameGraph6 v u J)
    (L : ℝ)
    (hu : ∀ i, (eLpNorm (u i) 6 ((volume : Measure E4).restrict innerBall)).toReal ≤ L)
    (hJ : ∀ j i, (eLpNorm (J j i) 6 ((volume : Measure E4).restrict innerBall)).toReal ≤ L)
    (hy : ∀ i, y i =ᵐ[(volume : Measure E4).restrict O] u i) :
    let ν := (volume : Measure E4).restrict O
    (∀ i, MemLp (y i) 6 ν ∧ (eLpNorm (y i) 6 ν).toReal ≤ L) ∧
    (∀ j i, MemLp (J j i) 6 ν ∧ (eLpNorm (J j i) 6 ν).toReal ≤ L ∧
      lebesgueWeakJet O (y i) (J j i) j) := by
  have rows := the_same_actual_graph_six_keeps_its_local_ordered_rows v u J hv
  constructor
  · intro i
    have hfield := (rows i 0).1
    exact restrict_sixth_bound hsub hfield (hu i) (hy i)
  · intro j i
    obtain ⟨_, hderiv, hweak⟩ := rows i j
    have hrefl : J j i =ᵐ[(volume : Measure E4).restrict O] J j i :=
      Filter.EventuallyEq.rfl
    obtain ⟨hmem, hbound⟩ := restrict_sixth_bound hsub hderiv (hJ j i) hrefl
    exact ⟨hmem, hbound, restrict_whole_row hO hsub hweak (hy i)⟩

/-- Projection of the vector equation at a single point keeps the original
row number k, including the trace row, and the order of the two sums. -/
private theorem read_signed_equation
    (g : MetricField) (x : E4) (z : Fin 4 → C) (rhs : C)
    (c : Fin 3) (D : Fin 4 → Fin 4 → ℝ)
    (hz : ∀ j i, (z j).ofLp (c,i) = D j i)
    (heq : (∑ j, signedPrincipal (g x) 1 j (z j)) = rhs) :
    ∀ k : Fin 4,
      (∑ j, ∑ i, signedRaw (g x) 1 k j i * D j i) = rhs.ofLp (c,k) := by
  intro k
  rw [← heq, euclidean_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [signedPrincipal_row]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz j i]

/-- Use a single almost-everywhere set for all first slots. The supplied
forcing and the zeroth slot are replaced only in the right-hand side. -/
private theorem representative_equation
    (O : Set E4) (g : MetricField)
    (A : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C)
    (Z : Slots O) (w R P : E4 → C)
    (c : Fin 3) (D : Fin 4 → Fin 4 → E4 → ℝ)
    (hw : (fun x => Z [] x) =ᵐ[(volume : Measure E4).restrict O] w)
    (hR : P =ᵐ[(volume : Measure E4).restrict O] R)
    (hd : ∀ j, ∀ᵐ x ∂(volume : Measure E4).restrict O,
      ∀ i, (Z [j] x).ofLp (c,i) = D j i x)
    (heq : (fun x => ∑ j : Fin 4, signedPrincipal (g x) 1 j (Z [j] x))
      =ᵐ[(volume : Measure E4).restrict O]
      fun x => P x + A x (Z [] x) + T x (Z [] x) (Z [] x)) :
    ∀ᵐ x ∂(volume : Measure E4).restrict O, ∀ k : Fin 4,
      (∑ j, ∑ i, signedRaw (g x) 1 k j i * D j i x) =
        (R x + A x (w x) + T x (w x) (w x)).ofLp (c,k) := by
  filter_upwards [hw, hR, ae_all_iff.mpr hd, heq] with x hx hr hdx he
  change Z [] x = w x at hx
  change (∑ j : Fin 4, signedPrincipal (g x) 1 j (Z [j] x)) =
    P x + A x (Z [] x) + T x (Z [] x) (Z [] x) at he
  rw [hx, hr] at he
  exact read_signed_equation g x (fun j => Z [j] x)
    (R x + A x (w x) + T x (w x) (w x)) c (fun j i => D j i x) hdx he

theorem the_same_physical_trace_family_gives_the_ordered_scalar_weak_equations_with_one_uniform_sixth_power_bound :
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
    ∀ (E Q C₃ C₆ C_sec δ M : ℝ),
    0 ≤ E → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ C_sec → 0 ≤ δ → 0 ≤ M →
    (∀ n, ‖a₄ n‖ ≤ δ) →
    (∀ n, SamePhysicalLocalW16 b (a n) (a₄ n) ρ E 8 Q C₃ C₆ C_sec M) →
    ∃ (A : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ A Ball ∧ ContDiffOn ℝ ∞ T Ball ∧
      ∃ L : ℝ, 0 < L ∧
      ∀ (O : Set E4), IsOpen O → O ⊆ innerBall →
      let muO := (volume : Measure E4).restrict O
      ∀ (n : ℕ) (w : E4 → C) (R : E4 → C),
        w =ᵐ[muO] (fun x => enc (val n x)) →
        R =ᵐ[muO] (fun x => ext (adj n x)) →
        let H := fun x => R x + A x (w x) + T x (w x) (w x)
        ∀ c : Fin 3,
          let y := fun (i : Fin 4) (x : E4) => (w x).ofLp (c,i)
          let J := derivativeColor b (a n) c
          (∀ i, MemLp (y i) 6 muO ∧ (eLpNorm (y i) 6 muO).toReal ≤ L) ∧
          (∀ j i, MemLp (J j i) 6 muO ∧ (eLpNorm (J j i) 6 muO).toReal ≤ L ∧
            lebesgueWeakJet O (y i) (J j i) j) ∧
          (∀ᵐ x ∂muO, ∀ k : Fin 4,
            (∑ j, ∑ i, signedRaw (g x) 1 k j i * J j i x) = (H x).ofLp (c,k)) := by
  intro _ _ b X tr a a₄ g G ρ N ξ U F u enc ext val adj
    htr hg hp hmetric hfam E Q C₃ C₆ C_sec δ M
    hE hQ hC₃ hC₆ hsec hδ hM hbound hphys
  -- Fix one pair of operators for the entire sequence of trace data.
  obtain ⟨A, T, hA, hT, hsystem⟩ :=
    the_same_trace_family_has_one_ordered_signed_system_with_fixed_linear_and_quadratic_corrections
      b X tr a a₄ g G ρ N ξ U F htr hg hp hmetric hfam
  -- The physical density is the same for every member of the sequence.
  obtain ⟨M₀, M₁, hm₀, hm₁, hgraphs, hvalues, hderivs⟩ :=
    the_actual_uniform_physical_w16_gives_the_same_holder_input
      3 b X a a₄ (fun _ => ρ) E 8 Q C₃ C₆ C_sec δ M
      hE (by norm_num) hQ hC₃ hC₆ hsec hδ hM hbound hphys
  let L := M₀ + M₁ + 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos (add_nonneg hm₀ hm₁) one_pos
  have h₀ : M₀ ≤ L :=
    (le_add_of_nonneg_right hm₁).trans (le_add_of_nonneg_right zero_le_one)
  have h₁ : M₁ ≤ L :=
    (le_add_of_nonneg_left hm₀).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨A, T, hA, hT, L, hL, ?_⟩
  intro O hO hsub muO
  have hball : O ⊆ Ball :=
    hsub.trans (Metric.ball_subset_ball (by norm_num))
  obtain ⟨Z, hZ⟩ := hsystem O hball
  intro n w R hw hR H c y J
  obtain ⟨_, hz, hzD, heq⟩ := hZ n
  obtain ⟨v, hv⟩ := hgraphs n c
  have hy (i : Fin 4) : y i =ᵐ[muO] fieldColor b (a n) c i := by
    filter_upwards [hw] with x hx
    change w x = enc (val n x) at hx
    exact congrArg (fun t : C => t.ofLp (c,i)) hx
  have hval (i : Fin 4) :
      (eLpNorm (fieldColor b (a n) c i) 6
        ((volume : Measure E4).restrict innerBall)).toReal ≤ L :=
    (hvalues n c i).trans h₀
  have hder (j i : Fin 4) :
      (eLpNorm (J j i) 6 ((volume : Measure E4).restrict innerBall)).toReal ≤ L :=
    (hderivs n c j i).trans h₁
  obtain ⟨hfield, hweak⟩ :=
    graph_on_open_window hO hsub (fieldColor b (a n) c) y J v hv L hval hder hy
  refine ⟨hfield, hweak, ?_⟩
  have hzero : (fun x => Z n [] x) =ᵐ[muO] w :=
    hz.trans hw.symm
  have hfirst (j : Fin 4) :
      ∀ᵐ x ∂muO, ∀ i, (Z n [j] x).ofLp (c,i) = J j i x := by
    filter_upwards [hzD j] with x hx
    intro i
    change Z n [j] x = enc (fun l => (u n l).2 j x) at hx
    exact congrArg (fun t : C => t.ofLp (c,i)) hx
  exact representative_equation O g A T (Z n) w R (fun x => ext (adj n x))
    c J hzero hR.symm hfirst heq

end KnotHolonomy.ProofExecution20261113.OriginalTheSameActualPhysicalGaugesProduceUniformScalarWeakSixthPowerSystemsForTheirRepresentatives

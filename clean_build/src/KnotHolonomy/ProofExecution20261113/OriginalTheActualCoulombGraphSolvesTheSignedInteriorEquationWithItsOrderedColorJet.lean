import KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeColorComponentsGiveTheSameOrderedEuclideanWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalTheSameFullGaugeAndProjectedCurvatureGiveTheActualSignedTwelveRowForcing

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
open OriginalPhysicalGaugeColorComponentsGiveTheSameOrderedEuclideanWeakJet OriginalTheSameFullGaugeAndProjectedCurvatureGiveTheActualSignedTwelveRowForcing
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
  (physicalRestriction same_physical_restriction_has_the_literal_read
   same_actual_ordered_weak_jets_restrict_to_the_smaller_patch)
set_option maxHeartbeats 156000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCoulombGraphSolvesTheSignedInteriorEquationWithItsOrderedColorJet

/-- Transfer one literal read through the restriction of its L² class.
Measure domination holds for every subset, including nonmeasurable ones. -/
private theorem restrict_literal_slot
    (O : Set E4) (hO : O ⊆ Ball)
    (f : Lp C 2 μ) (r : E4 → C)
    (hf : (fun x => f x) =ᵐ[μ] r) :
    (fun x => physicalRestriction Ball O hO f x) =ᵐ[(volume : Measure E4).restrict O] r := by
  have hle : (volume : Measure E4).restrict O ≤ μ :=
    Measure.restrict_mono hO le_rfl
  have hread : (fun x => f x) =ᵐ[(volume : Measure E4).restrict O] r :=
    ae_mono hle hf
  exact (same_physical_restriction_has_the_literal_read Ball O hO f).trans hread

/-- The empty and singleton words all come from the same restricted
family. The four derivative reads hold off one common exceptional set. -/
private theorem restrict_ordered_reads_together
    (O : Set E4) (hO : O ⊆ Ball)
    (J : Slots Ball) (hJ : OrderedWeakJets Ball 1 J)
    (v : E4 → C) (d : Fin 4 → E4 → C)
    (hzero : (fun x => J [] x) =ᵐ[μ] v)
    (hone : ∀ j, (fun x => J [j] x) =ᵐ[μ] d j) :
    let K : Slots O := fun w => physicalRestriction Ball O hO (J w)
    let ν := (volume : Measure E4).restrict O
    OrderedWeakJets O 1 K ∧
      ((fun x => K [] x) =ᵐ[ν] v) ∧
      (∀ᵐ x ∂ν, ∀ j, K [j] x = d j x) := by
  intro K ν
  have hweak : OrderedWeakJets O 1 K :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
      Ball O hO 1 J hJ
  have hbase : (fun x => K [] x) =ᵐ[ν] v :=
    restrict_literal_slot O hO (J []) v hzero
  have hdir (j : Fin 4) : ∀ᵐ x ∂ν, K [j] x = d j x :=
    restrict_literal_slot O hO (J [j]) (d j) (hone j)
  exact ⟨hweak, hbase, ae_all_iff.mpr hdir⟩

/-- Transport the entire signed equation, including the metric at the
same point. This uses only the singleton slots of the restricted family. -/
private theorem restricted_signed_sum
    (O : Set E4) (hO : O ⊆ Ball)
    (g : MetricField) (K : Slots O)
    (d : Fin 4 → E4 → C) (rhs : E4 → C)
    (hdir : ∀ᵐ x ∂(volume : Measure E4).restrict O, ∀ j, K [j] x = d j x)
    (heq : ∀ᵐ x ∂μ,
      (∑ j : Fin 4, signedPrincipal (g x) 1 j (d j x)) = rhs x) :
    (fun x => ∑ j : Fin 4, signedPrincipal (g x) 1 j (K [j] x))
      =ᵐ[(volume : Measure E4).restrict O] rhs := by
  have hle : (volume : Measure E4).restrict O ≤ μ :=
    Measure.restrict_mono hO le_rfl
  filter_upwards [hdir, ae_mono hle heq] with x hx hsum
  calc
    (∑ j : Fin 4, signedPrincipal (g x) 1 j (K [j] x)) =
        ∑ j : Fin 4, signedPrincipal (g x) 1 j (d j x) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hx j]
    _ = rhs x := hsum

theorem the_actual_trace_graph_and_gauged_curvature_solve_the_signed_twelve_component_equation_on_each_subwindow :
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ)
    (g G : MetricField) (ρ : E4 → ℝ) (N : Sphere → Fin 4 → ℝ)
    (ξ : E4 → PairValues) (U : E4 → SU2) (F : Fin 4 → Fin 4 → E4 → V),
    let u : FieldJet 2 := fun i => (a i).val
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    let val := fun x i => (u i).1 x
    let raw := fun (x : E4) (R : PairValues) (a : Fin 4) =>
      forcingRead R a + (∑ i : Fin 4, lowerCorrection ρ G x a i • val x i) -
        quadraticRead (g x) (val x) a
    let signed := fun (x : E4) (R : PairValues) =>
      enc (fun a => (if a = 0 then (-1 : ℝ) else 1) • raw x R a)
    let adj := fun x p => actualAd (U x) (ξ x p)
    actualTraceGraph X tr →
    (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) →
    physicalCoefficientRows g ρ G N →
    metricDelta ρ G u =ᵐ[μ] (0 : E4 → V) →
    (∀ᵐ x ∂μ, ∀ i j, curvatureRow (val x) (fun k l => (u l).2 k x) i j =
        actualAd (U x) (F i j x)) →
    (∀ᵐ x ∂physicalVolume Ball ρ, ∀ p,
        positiveProjectedPair (g x) (nativePairRead (fun i j => F i j x)) p = ξ x p) →
    ∀ O : Set E4, O ⊆ Ball →
    let muO := (volume : Measure E4).restrict O
    ∃ J : Slots O, OrderedWeakJets O 1 J ∧
      ((fun x => J [] x) =ᵐ[muO] fun x => enc (val x)) ∧
      (∀ j, (fun x => J [j] x) =ᵐ[muO] fun x => enc (fun i => (u i).2 j x)) ∧
      ((fun x => ∑ j : Fin 4, signedPrincipal (g x) 1 j (J [j] x)) =ᵐ[muO]
        fun x => signed x (adj x)) := by
  intro _ _ b X tr a a₄ g G ρ N ξ U F u enc val raw signed adj
  intro hgraph hread hmetric hdelta hcurv hproj
  let v : E4 → C := fun x => enc (val x)
  let d : Fin 4 → E4 → C :=
    fun j x => enc (fun i => (u i).2 j x)
  let rhs : E4 → C := fun x => signed x (adj x)
  obtain ⟨J, hJ, hzero, hone⟩ :=
    the_original_coulomb_graph_gives_one_ordered_weak_jet_in_all_twelve_color_components
      b X tr a a₄ hgraph hread
  have hrows :=
    the_actual_unitary_read_of_the_physical_projection_is_the_same_signed_twelve_row_forcing
      b g G ρ N u ξ U F hmetric hdelta hcurv hproj
  have heq : ∀ᵐ x ∂μ,
      (∑ j : Fin 4, signedPrincipal (g x) 1 j (d j x)) = rhs x := by
    filter_upwards [hrows] with x hx
    exact hx.2.2
  intro O hO muO
  let K : Slots O := fun w => physicalRestriction Ball O hO (J w)
  have hpatch : OrderedWeakJets O 1 K ∧
      ((fun x => K [] x) =ᵐ[muO] v) ∧
      (∀ᵐ x ∂muO, ∀ j, K [j] x = d j x) :=
    restrict_ordered_reads_together O hO J hJ v d hzero hone
  obtain ⟨hweak, hbase, hdir⟩ := hpatch
  refine ⟨K, hweak, hbase, ?_, ?_⟩
  · intro j
    filter_upwards [hdir] with x hx
    exact hx j
  · exact restricted_signed_sum O hO g K d rhs hdir heq

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCoulombGraphSolvesTheSignedInteriorEquationWithItsOrderedColorJet

import KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeColorComponentsGiveTheSameOrderedEuclideanWeakJet

/-- Reconstruct a square-integrable vector from its literal real entries.
The basis reconstruction is pointwise, before passage to equivalence classes. -/
private theorem memLp_of_all_color_entries
    (u : E4 → C)
    (hu : ∀ p : Fin 3 × Fin 4, MemLp (fun x => u x p) 2 μ) :
    MemLp u 2 μ := by
  let e := EuclideanSpace.basisFun (Fin 3 × Fin 4) ℝ
  let insertEntry : Fin 3 × Fin 4 → ℝ →L[ℝ] C :=
    fun p => (ContinuousLinearMap.id ℝ ℝ).smulRight (e p)
  let term : Fin 3 × Fin 4 → E4 → C :=
    fun p x => insertEntry p (u x p)
  have hterm (p : Fin 3 × Fin 4) : MemLp (term p) 2 μ :=
    (insertEntry p).comp_memLp' (hu p)
  have hsum : MemLp (fun x => ∑ p, term p x) 2 μ :=
    memLp_finsetSum Finset.univ (f := term) fun p _ => hterm p
  have hrec (x : E4) : ∑ p, term p x = u x := by
    change ∑ p, u x p • e p = u x
    exact e.sum_repr (u x)
  exact hsum.ae_eq (Eventually.of_forall hrec)

/-- Each projected test is supported in the same open ball. The derivative
uses the same ambient basis vector as the scalar Lebesgue identity. -/
private theorem coordinate_test_on_ball
    (p : Fin 3 × Fin 4) (j : Fin 4)
    (v : E4 → C) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ball) :
    let φ := fun x => v x p
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ball ∧
      ∀ x, coordinateDerivative φ j x =
        (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))) p := by
  let P : C →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 × Fin 4 => ℝ) p
  let w := P ∘ v
  have hw : ContDiff ℝ ∞ w := P.contDiff.comp hv
  have hwc : HasCompactSupport w := hc.comp_left (map_zero P)
  have hws : tsupport w ⊆ Ball :=
    (tsupport_comp_subset (map_zero P) v).trans hs
  refine ⟨hw, hwc, hws, ?_⟩
  intro x
  have hdx : HasFDerivAt v (fderiv ℝ v x) x :=
    (hv.differentiable (by simp) x).hasFDerivAt
  have hchain : fderiv ℝ w x = P.comp (fderiv ℝ v x) :=
    (P.hasFDerivAt.comp x hdx).fderiv
  change fderiv ℝ w x (EuclideanSpace.single j (1 : ℝ)) =
    P (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)))
  rw [hchain]
  rfl

/-- A pairing with an arbitrary vector test can be integrated entry by
entry if the scalar products are integrable. This also transports an
almost everywhere equality for the chosen vector representative. -/
private theorem integral_pairing_by_entries
    (f u v : E4 → C) (hfu : f =ᵐ[μ] u)
    (hint : ∀ p : Fin 3 × Fin 4,
      Integrable (fun x => u x p * v x p) μ) :
    (∫ x, inner ℝ (f x) (v x) ∂μ) =
      ∑ p : Fin 3 × Fin 4, ∫ x, u x p * v x p ∂μ := by
  let term := fun (p : Fin 3 × Fin 4) (x : E4) => u x p * v x p
  have hentry (x : E4) : inner ℝ (u x) (v x) = ∑ p, term p x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro p _
    change inner ℝ (u x p) (v x p) = u x p * v x p
    simp [Real.inner_apply, mul_comm]
  calc
    (∫ x, inner ℝ (f x) (v x) ∂μ) =
        ∫ x, ∑ p, term p x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hfu] with x hx
      rw [hx]
      exact hentry x
    _ = ∑ p, ∫ x, term p x ∂μ :=
      integral_finsetSum Finset.univ (f := term) fun p _ => hint p

/-- Assemble the twelve distributional identities in one fixed direction.
Both families of integrability proofs come from the scalar weak jets. -/
private theorem weak_pairing_in_one_direction
    (u d : E4 → C) (j : Fin 4)
    (hweak : ∀ p : Fin 3 × Fin 4,
      lebesgueWeakJet Ball (fun x => u x p) (fun x => d x p) j)
    (U D : Lp C 2 μ)
    (hu : (fun x => U x) =ᵐ[μ] u)
    (hd : (fun x => D x) =ᵐ[μ] d)
    (v : E4 → C) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ball) :
    (∫ x, inner ℝ (D x) (v x) ∂μ) =
      -(∫ x, inner ℝ (U x)
        (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))) ∂μ) := by
  let dv : E4 → C :=
    fun x => fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
  have hscalar (p : Fin 3 × Fin 4) :
      Integrable (fun x => d x p * v x p) μ ∧
      Integrable (fun x => u x p * dv x p) μ ∧
      (∫ x, d x p * v x p ∂μ) = -(∫ x, u x p * dv x p ∂μ) := by
    obtain ⟨hp, hpc, hps, hpd⟩ :=
      coordinate_test_on_ball p j v hv hc hs
    let φ : E4 → ℝ := fun x => v x p
    have hder : coordinateDerivative φ j = fun x => dv x p :=
      funext hpd
    have hrow :
        Integrable (fun x => d x p * φ x) μ ∧
        Integrable (fun x => u x p * coordinateDerivative φ j x) μ ∧
        (∫ x, d x p * φ x ∂μ) =
          -(∫ x, u x p * coordinateDerivative φ j x ∂μ) :=
      hweak p φ hp hpc hps
    rw [hder] at hrow
    exact hrow
  have hleft (p : Fin 3 × Fin 4) :
      Integrable (fun x => d x p * v x p) μ :=
    (hscalar p).1
  have hright (p : Fin 3 × Fin 4) :
      Integrable (fun x => u x p * dv x p) μ :=
    (hscalar p).2.1
  calc
    (∫ x, inner ℝ (D x) (v x) ∂μ) =
        ∑ p : Fin 3 × Fin 4, ∫ x, d x p * v x p ∂μ :=
      integral_pairing_by_entries D d v hd hleft
    _ = ∑ p : Fin 3 × Fin 4, -(∫ x, u x p * dv x p ∂μ) := by
      apply Finset.sum_congr rfl
      intro p _
      exact (hscalar p).2.2
    _ = -(∑ p : Fin 3 × Fin 4, ∫ x, u x p * dv x p ∂μ) :=
      by rw [Finset.sum_neg_distrib]
    _ = -(∫ x, inner ℝ (U x) (dv x) ∂μ) :=
      congrArg Neg.neg (integral_pairing_by_entries U u dv hu hright).symm

/-- Only the empty word can be differentiated at order one. Longer
words have zero slots, and no identity uses them. -/
private theorem ordered_family_of_scalar_rows
    (u : E4 → C) (d : Fin 4 → E4 → C)
    (hu : ∀ p : Fin 3 × Fin 4, MemLp (fun x => u x p) 2 μ)
    (hd : ∀ j, ∀ p : Fin 3 × Fin 4, MemLp (fun x => d j x p) 2 μ)
    (hweak : ∀ j, ∀ p : Fin 3 × Fin 4,
      lebesgueWeakJet Ball (fun x => u x p) (fun x => d j x p) j) :
    ∃ J : Slots Ball, OrderedWeakJets Ball 1 J ∧
      ((fun x => J [] x) =ᵐ[μ] u) ∧
      (∀ j, (fun x => J [j] x) =ᵐ[μ] d j) := by
  have hbase : MemLp u 2 μ :=
    memLp_of_all_color_entries u hu
  have hdir (j : Fin 4) : MemLp (d j) 2 μ :=
    memLp_of_all_color_entries (d j) (hd j)
  let U : Lp C 2 μ := hbase.toLp u
  let D : Fin 4 → Lp C 2 μ := fun j => (hdir j).toLp (d j)
  have hU : (fun x => U x) =ᵐ[μ] u :=
    hbase.coeFn_toLp
  have hD (j : Fin 4) : (fun x => D j x) =ᵐ[μ] d j :=
    (hdir j).coeFn_toLp
  let J : Slots Ball := fun word =>
    match word with
    | [] => U
    | [j] => D j
    | _ :: _ :: _ => 0
  have hzero : (fun x => J [] x) =ᵐ[μ] u :=
    hU
  have hone (j : Fin 4) : (fun x => J [j] x) =ᵐ[μ] d j :=
    hD j
  refine ⟨J, ?_, hzero, hone⟩
  intro word j hlen
  have he : word = [] := by
    cases word with
    | nil => rfl
    | cons i tail => simp at hlen
  subst word
  intro v hv hc hs
  exact weak_pairing_in_one_direction u (d j) j (hweak j)
    U (D j) hU (hD j) v hv hc hs

theorem the_original_coulomb_graph_gives_one_ordered_weak_jet_in_all_twelve_color_components :
  ∀ [Fact (1 ≤ (2 : ℝ≥0∞))] [Fact (1 ≤ (4 : ℝ≥0∞))]
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (a : Fin 4 → X) (a₄ : Fin 4 → Lp V 4 μ),
    let enc := fun F : Fin 4 → V => (WithLp.toLp 2
      (fun p : Fin 3 × Fin 4 => colorRead b p.1 (F p.2)) : C)
    actualTraceGraph X tr →
    (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).val.1 x) →
    ∃ J : Slots Ball, OrderedWeakJets Ball 1 J ∧
      ((fun x => J [] x) =ᵐ[μ] fun x => enc (fun i => (a i).val.1 x)) ∧
      (∀ j, (fun x => J [j] x) =ᵐ[μ] fun x => enc (fun i => (a i).val.2 j x)) := by
  intro _ _ b X tr a a₄ enc hgraph hread
  obtain ⟨hfield, hderiv⟩ :=
    the_same_coulomb_color_graph_keeps_its_actual_lebesgue_jets
      3 b X tr a a₄ hgraph hread
  let u : E4 → C := fun x =>
    enc (fun i => (a i).val.1 x)
  let d : Fin 4 → E4 → C := fun j x =>
    enc (fun i => (a i).val.2 j x)
  have hfieldEntry (p : Fin 3 × Fin 4) :
      (fun x => u x p) = fieldColor b a p.1 p.2 := by
    rfl
  have hderivEntry (j : Fin 4) (p : Fin 3 × Fin 4) :
      (fun x => d j x p) = derivativeColor b a p.1 j p.2 := by
    rfl
  have hfour (p : Fin 3 × Fin 4) : MemLp (fun x => u x p) 4 μ := by
    rw [hfieldEntry p]
    exact (hfield p.1 p.2).1
  have htwo (p : Fin 3 × Fin 4) : MemLp (fun x => u x p) 2 μ := by
    letI : IsFiniteMeasure μ := by
      constructor
      rw [OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ,
        Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact measure_ball_lt_top
    exact (hfour p).mono_exponent (by norm_num)
  have hdir (j : Fin 4) (p : Fin 3 × Fin 4) :
      MemLp (fun x => d j x p) 2 μ := by
    rw [hderivEntry j p]
    exact (hderiv p.1 j p.2).1
  have hweak (j : Fin 4) (p : Fin 3 × Fin 4) :
      lebesgueWeakJet Ball (fun x => u x p) (fun x => d j x p) j := by
    rw [hfieldEntry p, hderivEntry j p]
    exact (hderiv p.1 j p.2).2
  exact ordered_family_of_scalar_rows u d htwo hdir hweak

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeColorComponentsGiveTheSameOrderedEuclideanWeakJet

import KnotHolonomy.ProofExecution20261113.OriginalOutgoingTrajectoryKeepsItsActualBoundaryPath
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter Topology
open scoped unitInterval Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalVaryingOutgoingStartDescendsContinuously

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open FloerGeometricContracts FloerCriticalContracts FloerPerturbations BoundaryFloerGauge
open OriginalOutgoingTrajectoryKeepsItsActualBoundaryPath
open private compactValues compactValues_continuous logit odds clockShift
  clockShift_continuous clockShift_zero clockShift_one clockShift_interior clockShift_logit
  from KnotHolonomy.ProofExecution20261113.OriginalOutgoingTrajectoryKeepsItsActualBoundaryPath

section VaryingStart
variable {K : Representative} {n ell k : ℕ} {hn : (n : ℝ) ≠ 0}
  {A : SmoothConnection K} {B : BoundaryRealizationData K n ell hn A k}
  {V : TotalGradientOutput K n ell hn A k B} {pi : Perturbation}
  (R : OriginalCriticalConfiguration K n ell hn A k B pi)

/-- The actual native trajectories with varying strong incoming critical points
and the same strong outgoing point. The topology below does not use the
disjoint union topology of individually fixed-end fibers. -/
def OriginalVaryingRight : Type :=
  Σ C : OriginalCriticalConfiguration K n ell hn A k B pi,
    TemporalTrajectory K n ell hn A k B V pi C R

abbrev rawStart (a : OriginalVaryingRight (V := V) R) :
    OriginalCriticalConfiguration K n ell hn A k B pi :=
  (show Σ C : OriginalCriticalConfiguration K n ell hn A k B pi,
    TemporalTrajectory K n ell hn A k B V pi C R from a).1

abbrev nativeTrajectory (a : OriginalVaryingRight (V := V) R) :
    TemporalTrajectory K n ell hn A k B V pi (rawStart R a) R :=
  (show Σ C : OriginalCriticalConfiguration K n ell hn A k B pi,
    TemporalTrajectory K n ell hn A k B V pi C R from a).2

/-- Compact-open readout in the original strong configuration, before gauge.
Both endpoints are part of the actual compactified readout. -/
def rawCompact (a : OriginalVaryingRight (V := V) R) :
    C(unitInterval, Configuration K n ell hn A k) :=
  let p := nativeTrajectory R a
  ⟨compactValues p.curve (rawStart R a).val R.val,
    compactValues_continuous p.curve (rawStart R a).val R.val
      p.continuous p.limit_minus p.limit_plus⟩

instance varyingRightTopology : TopologicalSpace (OriginalVaryingRight (V := V) R) :=
  TopologicalSpace.induced (rawCompact (V := V) R) inferInstance

private theorem rawStart_continuous :
    Continuous (fun a : OriginalVaryingRight (V := V) R => (rawStart R a).val) := by
  have h : Continuous (rawCompact (V := V) R) := continuous_induced_dom
  have he : Continuous (fun f : C(unitInterval, Configuration K n ell hn A k) => f 0) :=
    continuous_eval_const _
  have hx := he.comp h
  change Continuous (fun a : OriginalVaryingRight (V := V) R =>
    compactValues (nativeTrajectory R a).curve (rawStart R a).val R.val 0) at hx
  simpa [compactValues] using hx

/-- The single completed 3D gauge is fixed for every real t, exactly as on the
B2738 fixed-start fibers. No sequence of freely changing gauges is used. -/
def OriginalVaryingGaugeShift
    (a b : OriginalVaryingRight (V := V) R) : Prop :=
  ∃ (g : GaugeCompletion K n ell hn A k) (s : ℝ),
    ∀ t : ℝ, (g, (nativeTrajectory R a).curve (t + s), (nativeTrajectory R b).curve t) ∈
      originalActionGraph K n ell hn A k

private theorem originalGraphAtStart (a b : OriginalVaryingRight (V := V) R)
    (g : GaugeCompletion K n ell hn A k) (s : ℝ)
    (h : ∀ t : ℝ, (g, (nativeTrajectory R a).curve (t + s), (nativeTrajectory R b).curve t) ∈
      originalActionGraph K n ell hn A k) :
    (g, (rawStart R a).val, (rawStart R b).val) ∈ originalActionGraph K n ell hn A k := by
  have hs : Tendsto (fun t : ℝ => t + s) atBot atBot := by
    refine tendsto_atBot.2 (fun b => (eventually_le_atBot (b - s)).mono ?_)
    intro t ht
    linarith only [ht]
  have ha := (nativeTrajectory R a).limit_minus.comp hs
  have hb := (nativeTrajectory R b).limit_minus
  have hgg : Tendsto (fun _ : ℝ => g) atBot (𝓝 g) := tendsto_const_nhds
  have hlim : Tendsto
      (fun t : ℝ => (g, (nativeTrajectory R a).curve (t + s), (nativeTrajectory R b).curve t))
      atBot (𝓝 (g, (rawStart R a).val, (rawStart R b).val)) :=
    hgg.prodMk_nhds (ha.prodMk_nhds hb)
  have hclosed : IsClosed (originalActionGraph K n ell hn A k) := isClosed_closure
  exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall h)

def OriginalVaryingRightQuot : Type :=
  Quot (OriginalVaryingGaugeShift (V := V) R)

def projectRight (a : OriginalVaryingRight (V := V) R) :
    OriginalVaryingRightQuot (V := V) R :=
  Quot.mk _ a

instance varyingRightQuotTopology : TopologicalSpace (OriginalVaryingRightQuot (V := V) R) :=
  TopologicalSpace.coinduced (projectRight (V := V) R) inferInstance

def startClass : OriginalVaryingRightQuot (V := V) R → OriginalGaugeQuotient K n ell hn A k :=
  Quot.lift (fun a : OriginalVaryingRight (V := V) R =>
    originalGaugeClass K n ell hn A k (rawStart R a).val)
    (fun a b ⟨g, s, h⟩ => Quot.sound
      (show OriginalGaugeRelation K n ell hn A k (rawStart R a).val (rawStart R b).val from
        ⟨g, originalGraphAtStart R a b g s h⟩))

def projectedCompact (a : OriginalVaryingRight (V := V) R) :
    unitInterval → OriginalGaugeQuotient K n ell hn A k :=
  originalGaugeClass K n ell hn A k ∘ rawCompact R a

private theorem projectedCompact_actual (a : OriginalVaryingRight (V := V) R)
    (t : unitInterval) : projectedCompact R a t = originalClassPath (nativeTrajectory R a) t := by
  have hRight := (the_same_outgoing_trajectory_keeps_its_actual_boundary_path
    K n ell k hn A B V pi (rawStart R a) R).1 (nativeTrajectory R a)
  by_cases h0 : t = 0
  · subst t
    simp [projectedCompact, rawCompact, compactValues]
  by_cases h1 : t = 1
  · subst t
    rw [hRight.2.2.2.1]
    simp [projectedCompact, rawCompact, compactValues]
  rw [hRight.2.2.2.2 t h0 h1]
  simp [projectedCompact, rawCompact, compactValues, h0, h1, logit, odds]

/-- The witnessed matching space retains the actual gauge in its product.
Its projection with the witness forgotten is not asserted to be closed. -/
def witnessedMatch (C : OriginalCriticalConfiguration K n ell hn A k B pi) :
    Set (GaugeCompletion K n ell hn A k × OriginalVaryingRight (V := V) R) :=
  {p | (p.1, C.val, (rawStart R p.2).val) ∈ originalActionGraph K n ell hn A k}

end VaryingStart

def ExpectedWholeB2746 : Prop :=
  ∀ (K : Representative) (n ell k : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) (B : BoundaryRealizationData K n ell hn A k)
    (V : TotalGradientOutput K n ell hn A k B) (pi : Perturbation)
    (R : OriginalCriticalConfiguration K n ell hn A k B pi),
    let F := OriginalVaryingRight (V := V) R
    let q := originalGaugeClass K n ell hn A k
    (Continuous (startClass (V := V) R)) ∧
    (∀ a : F, startClass R (projectRight R a) = q (rawStart R a).val ∧
      ∀ t : unitInterval, projectedCompact R a t = originalClassPath (nativeTrajectory R a) t) ∧
    (∀ (a b : F) (g : GaugeCompletion K n ell hn A k) (s : ℝ),
      (∀ t : ℝ, (g, (nativeTrajectory R a).curve (t+s), (nativeTrajectory R b).curve t) ∈
        originalActionGraph K n ell hn A k) →
      (g, (rawStart R a).val, (rawStart R b).val) ∈ originalActionGraph K n ell hn A k ∧
      ∃ r : C(unitInterval, unitInterval), r 0 = 0 ∧ r 1 = 1 ∧
        ∀ t : unitInterval, projectedCompact R a (r t) = projectedCompact R b t) ∧
    (∀ C : OriginalCriticalConfiguration K n ell hn A k B pi,
      IsClosed (witnessedMatch (V := V) R C) ∧
      ∀ p ∈ witnessedMatch (V := V) R C, startClass R (projectRight R p.2) = q C.val)

set_option maxHeartbeats 3000000 in
theorem the_actual_varying_outgoing_start_descends_continuously : ExpectedWholeB2746 := by
  intro K n ell k hn A B V pi R F q
  have hqc := originalGaugeClass_continuous K n ell hn A k
  refine ⟨?_, fun a => ⟨rfl, projectedCompact_actual R a⟩, ?_, ?_⟩
  · exact continuous_coinduced_dom.mpr (hqc.comp (rawStart_continuous (V := V) R))
  · intro a b g s h
    have hs := originalGraphAtStart R a b g s h
    let r : C(unitInterval, unitInterval) :=
      ⟨clockShift (Real.exp s) (Real.exp_pos s), clockShift_continuous (Real.exp s) (Real.exp_pos s)⟩
    have h0 : r 0 = 0 := clockShift_zero (Real.exp s) (Real.exp_pos s)
    have h1 : r 1 = 1 := clockShift_one (Real.exp s) (Real.exp_pos s)
    refine ⟨hs, r, h0, h1, ?_⟩
    intro t
    by_cases ht0 : t = 0
    · subst t
      rw [h0]
      have hInit : q (rawStart R a).val = q (rawStart R b).val :=
        Quot.sound (show OriginalGaugeRelation K n ell hn A k (rawStart R a).val (rawStart R b).val from ⟨g, hs⟩)
      simpa [projectedCompact, rawCompact, compactValues, q] using hInit
    by_cases ht1 : t = 1
    · subst t
      rw [h1]
      simp [projectedCompact, rawCompact, compactValues]
    have hr : r t ≠ 0 ∧ r t ≠ 1 := clockShift_interior (Real.exp s) (Real.exp_pos s) t ht0 ht1
    change q (compactValues (nativeTrajectory R a).curve (rawStart R a).val R.val (r t)) =
      q (compactValues (nativeTrajectory R b).curve (rawStart R b).val R.val t)
    simp only [compactValues, ite_eq_right hr.1, ite_eq_right hr.2, ite_eq_right ht0, ite_eq_right ht1]
    rw [show logit (r t) = logit t + s from clockShift_logit s t ht0 ht1]
    exact Quot.sound (show OriginalGaugeRelation K n ell hn A k
      ((nativeTrajectory R a).curve (logit t + s)) ((nativeTrajectory R b).curve (logit t)) from
      ⟨g, h (logit t)⟩)
  · intro C
    let f := fun p : GaugeCompletion K n ell hn A k × F => (p.1, C.val, (rawStart R p.2).val)
    have hf : Continuous f :=
      continuous_fst.prodMk (continuous_const.prodMk ((rawStart_continuous (V := V) R).comp continuous_snd))
    have hclosed : IsClosed (originalActionGraph K n ell hn A k) := isClosed_closure
    refine ⟨hclosed.preimage hf, ?_⟩
    intro p hp
    exact (Quot.sound (show OriginalGaugeRelation K n ell hn A k C.val (rawStart R p.2).val from
      ⟨p.1, hp⟩)).symm

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
universe u

def ExpectedCompactBodyB2746 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    let Y := ASDGeometry.endKnot (K := K) true
    ∀ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0) (A : SmoothConnection Y)
      (B : BoundaryRealizationData Y ν ell hn A k) (V : TotalGradientOutput Y ν ell hn A k B)
      (pi : Perturbation) (C R : OriginalCriticalConfiguration Y ν ell hn A k B pi)
      (c : FloerGeometricContracts.Core Y ν ell hn A k),
      (c : FloerGeometricContracts.Configuration Y ν ell hn A k) = C.val →
      FloerGeometricContracts.coreConnection A c.val = S.boundary true →
      ∀ (a : CobordismPerturbations.ConnectionCore S) (H : Set (Completion.Ambient d)),
        IsCompact H →
        (∀ z : ASDGeometry.Complement S.completion, z.val ∉ H → a.val.val z = 0) →
        let q := originalGaugeClass Y ν ell hn A k
        let F := OriginalVaryingRight (V := V) R
        ∀ (a₀ b : F), rawStart R a₀ = C → projectRight R a₀ = projectRight R b →
          ∃ (Rbody : CobordismPerturbations.EndRestrictionOutput S
              (CobordismPerturbations.coreConnection S a)) (T : ℝ),
            1 < T ∧
            (∀ (r : Completion.PositiveTime), T ≤ r.val → ∀ hr : 1 < r.val,
              Rbody.connection true r hr = FloerGeometricContracts.coreConnection A c.val) ∧
            startClass R (projectRight R b) =
              q (c : FloerGeometricContracts.Configuration Y ν ell hn A k) ∧
            originalClassPath (nativeTrajectory R b) 0 =
              q (c : FloerGeometricContracts.Configuration Y ν ell hn A k) ∧
            Tendsto (q ∘ (nativeTrajectory R b).curve) atBot
              (𝓝 (q (c : FloerGeometricContracts.Configuration Y ν ell hn A k)))

set_option maxHeartbeats 3000000 in
/-- The literal compact body comparison works for any representative on the
real varying-start right orbit, not just the selected smooth middle carrier. -/
theorem the_same_compact_body_read_survives_the_actual_right_start_orbit :
    ExpectedCompactBodyB2746.{u} := by
  intro K d ν omega S hGeom Y ell k hn A B V pi C R c hC hRead a H hH hSupp q F a₀ b hStart hOrbit
  obtain ⟨Rbody, T, hT, hTail, _⟩ :=
    the_same_selected_middle_core_is_read_by_the_body_cut_and_right_path
      S hGeom ell k hn A B V pi C R c hC hRead a H hH hSupp
  have hEval : q (rawStart R a₀).val = q (rawStart R b).val :=
    congrArg (startClass R) hOrbit
  have hEq : q C.val = q (rawStart R b).val := by
    simpa only [hStart] using hEval
  have hQ : q (rawStart R b).val = q (c : FloerGeometricContracts.Configuration Y ν ell hn A k) :=
    hEq.symm.trans (congrArg q hC.symm)
  have hPath := (the_same_outgoing_trajectory_keeps_its_actual_boundary_path
    Y ν ell k hn A B V pi (rawStart R b) R).1 (nativeTrajectory R b)
  exact ⟨Rbody, T, hT, hTail, hQ, hPath.2.2.1.trans hQ, hQ ▸ hPath.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalVaryingOutgoingStartDescendsContinuously

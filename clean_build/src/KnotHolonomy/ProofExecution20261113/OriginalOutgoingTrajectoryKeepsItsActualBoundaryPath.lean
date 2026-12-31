import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreEndCutReadsItsLiteralBoundary
import KnotHolonomy.FullContracts20261013.FloerCriticalContracts
import KnotHolonomy.FullContracts20261013.HonestLift
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter Topology
open scoped unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalOutgoingTrajectoryKeepsItsActualBoundaryPath

private def odds (u : unitInterval) : ℝ := (u : ℝ) / (1 - (u : ℝ))
private def logit (u : unitInterval) : ℝ := Real.log (odds u)

private theorem val_pos {u : unitInterval} (h : u ≠ 0) : 0 < (u : ℝ) :=
  lt_of_le_of_ne u.property.1 (unitInterval.coe_ne_zero.mpr h).symm

private theorem val_lt_one {u : unitInterval} (h : u ≠ 1) : (u : ℝ) < 1 :=
  lt_of_le_of_ne u.property.2 (unitInterval.coe_ne_one.mpr h)

private theorem near_zero_interior : ∀ᶠ u : unitInterval in 𝓝[≠] (0 : unitInterval),
    u ≠ 0 ∧ u ≠ 1 := by
  have h0 : ∀ᶠ u : unitInterval in 𝓝[≠] (0 : unitInterval), u ≠ 0 := by
    have hMem : ∀ᶠ u : unitInterval in 𝓝[≠] (0 : unitInterval), u ∈ ({(0 : unitInterval)}ᶜ : Set unitInterval) :=
      self_mem_nhdsWithin
    exact hMem.mono fun _ hu => by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hu
  have h1 : ∀ᶠ u : unitInterval in 𝓝[≠] (0 : unitInterval), u ≠ 1 :=
    eventually_ne_nhdsWithin (by simp : (0 : unitInterval) ≠ 1)
  exact h0.and h1

private theorem near_one_interior : ∀ᶠ u : unitInterval in 𝓝[≠] (1 : unitInterval),
    u ≠ 0 ∧ u ≠ 1 := by
  have h1 : ∀ᶠ u : unitInterval in 𝓝[≠] (1 : unitInterval), u ≠ 1 := by
    have hMem : ∀ᶠ u : unitInterval in 𝓝[≠] (1 : unitInterval), u ∈ ({(1 : unitInterval)}ᶜ : Set unitInterval) :=
      self_mem_nhdsWithin
    exact hMem.mono fun _ hu => by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hu
  have h0 : ∀ᶠ u : unitInterval in 𝓝[≠] (1 : unitInterval), u ≠ 0 :=
    eventually_ne_nhdsWithin (by simp : (1 : unitInterval) ≠ 0)
  exact h0.and h1

private theorem logit_at_zero : Tendsto logit (𝓝[≠] (0 : unitInterval)) atBot := by
  have hcast : Continuous (fun u : unitInterval => (u : ℝ)) := continuous_subtype_val
  have hOdds : ContinuousAt odds 0 := by
    exact hcast.continuousAt.div (continuous_const.sub hcast).continuousAt (by simp)
  have hNear : Tendsto odds (𝓝[≠] (0 : unitInterval)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [odds] using hOdds.tendsto.mono_left nhdsWithin_le_nhds
    · exact near_zero_interior.mono fun u hu =>
        div_pos (val_pos hu.1) (sub_pos.mpr (val_lt_one hu.2))
  exact Real.tendsto_log_nhdsGT_zero.comp hNear

private theorem logit_symm (u : unitInterval) : logit (unitInterval.symm u) = -logit u := by
  unfold logit odds
  rw [unitInterval.coe_symm_eq, sub_sub_cancel, ← inv_div, Real.log_inv]

private theorem logit_at_one : Tendsto logit (𝓝[≠] (1 : unitInterval)) atTop := by
  have hSymm : Tendsto unitInterval.symm (𝓝[≠] (1 : unitInterval)) (𝓝[≠] (0 : unitInterval)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [unitInterval.symm_one] using
        (unitInterval.continuous_symm.continuousAt (x := (1 : unitInterval))).tendsto.mono_left
          nhdsWithin_le_nhds
    · exact near_one_interior.mono fun u hu => by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, unitInterval.symm_eq_zero] using hu.2
  have h := tendsto_neg_atBot_atTop.comp (logit_at_zero.comp hSymm)
  apply h.congr
  intro u
  change -logit (unitInterval.symm u) = logit u
  rw [logit_symm, neg_neg]

private theorem logit_continuousAt {u : unitInterval} (h0 : u ≠ 0) (h1 : u ≠ 1) :
    ContinuousAt logit u := by
  have hCast : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
  have hD := (sub_pos.mpr (val_lt_one h1)).ne'
  have h : ContinuousAt odds u :=
    hCast.continuousAt.div (continuous_const.sub hCast).continuousAt hD
  have ho : odds u ≠ 0 := div_ne_zero (val_pos h0).ne' hD
  exact (Real.continuousAt_log ho).comp h

private def compactValues {Q : Type*} (f : ℝ → Q) (C R : Q) (u : unitInterval) : Q :=
  if u = 0 then C else if u = 1 then R else f (logit u)

private theorem compactValues_continuous {Q : Type*} [TopologicalSpace Q]
    (f : ℝ → Q) (C R : Q) (hc : Continuous f)
    (h0 : Tendsto f atBot (𝓝 C)) (h1 : Tendsto f atTop (𝓝 R)) :
    Continuous (compactValues f C R) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu0 : u = 0
  · subst u
    rw [continuousAt_iff_punctured_nhds, show compactValues f C R 0 = C by simp [compactValues]]
    exact (h0.comp logit_at_zero).congr' <| near_zero_interior.mono fun t ht => by
      simp [compactValues, ht.1, ht.2]
  by_cases hu1 : u = 1
  · subst u
    rw [continuousAt_iff_punctured_nhds, show compactValues f C R 1 = R by simp [compactValues]]
    exact (h1.comp logit_at_one).congr' <| near_one_interior.mono fun t ht => by
      simp [compactValues, ht.1, ht.2]
  have hn (t : unitInterval) (h : u ≠ t) : ∀ᶠ v in 𝓝 u, v ≠ t := by
    have hMem : ∀ᶠ v in 𝓝 u, v ∈ ({t}ᶜ : Set unitInterval) :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simpa using h)
    exact hMem.mono fun _ hv => by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hv
  have hg : ContinuousAt (fun t => f (logit t)) u := hc.continuousAt.comp (logit_continuousAt hu0 hu1)
  exact hg.congr (by filter_upwards [hn 0 hu0, hn 1 hu1] with t ht0 ht1
                     simp [compactValues, ht0, ht1])

private theorem clockDen_pos (a : ℝ) (ha : 0 < a) (u : unitInterval) :
    0 < 1 - (u : ℝ) + a * (u : ℝ) := by
  by_cases h : u = 0
  · simp [h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr u.property.2) (mul_pos ha (val_pos h))

private def clockShift (a : ℝ) (ha : 0 < a) (u : unitInterval) : unitInterval :=
  ⟨a * (u : ℝ) / (1 - (u : ℝ) + a * (u : ℝ)),
    div_nonneg (mul_nonneg ha.le u.property.1) (clockDen_pos a ha u).le,
    (div_le_one (clockDen_pos a ha u)).mpr (by linarith only [u.property.2])⟩

private theorem clockShift_continuous (a : ℝ) (ha : 0 < a) : Continuous (clockShift a ha) := by
  apply Continuous.subtype_mk
  have h : Continuous (fun u : unitInterval => (u : ℝ)) := continuous_subtype_val
  exact (continuous_const.mul h).div ((continuous_const.sub h).add (continuous_const.mul h))
    (fun u => (clockDen_pos a ha u).ne')

private theorem clockShift_zero (a : ℝ) (ha : 0 < a) : clockShift a ha 0 = 0 := by
  apply Subtype.ext
  simp [clockShift]

private theorem clockShift_one (a : ℝ) (ha : 0 < a) : clockShift a ha 1 = 1 := by
  apply Subtype.ext
  simp [clockShift, ha.ne']

private theorem clockShift_interior (a : ℝ) (ha : 0 < a) (u : unitInterval)
    (h0 : u ≠ 0) (h1 : u ≠ 1) : clockShift a ha u ≠ 0 ∧ clockShift a ha u ≠ 1 := by
  constructor
  · exact unitInterval.coe_ne_zero.mp (div_pos (mul_pos ha (val_pos h0)) (clockDen_pos a ha u)).ne'
  · apply unitInterval.coe_ne_one.mp
    apply ne_of_lt
    exact (div_lt_one (clockDen_pos a ha u)).mpr (by linarith only [val_lt_one h1])

private theorem clockShift_logit (s : ℝ) (u : unitInterval) (h0 : u ≠ 0) (h1 : u ≠ 1) :
    logit (clockShift (Real.exp s) (Real.exp_pos _) u) = logit u + s := by
  let a := Real.exp s
  have ha : 0 < a := Real.exp_pos s
  have hD := (clockDen_pos a ha u).ne'
  have hu := (sub_pos.mpr (val_lt_one h1)).ne'
  have ho : odds u ≠ 0 := div_ne_zero (val_pos h0).ne' hu
  have hRat : odds (clockShift a ha u) = odds u * a := by
    change (a * (u : ℝ) / (1 - (u : ℝ) + a * (u : ℝ))) /
      (1 - (a * (u : ℝ) / (1 - (u : ℝ) + a * (u : ℝ)))) = (u : ℝ) / (1 - (u : ℝ)) * a
    have hB : 1 - (a * (u : ℝ) / (1 - (u : ℝ) + a * (u : ℝ))) =
        (1 - (u : ℝ)) / (1 - (u : ℝ) + a * (u : ℝ)) := by
      field_simp [hD]
      ring
    rw [hB, div_div_div_cancel_right₀ hD]
    ring
  change Real.log (odds (clockShift a ha u)) = Real.log (odds u) + s
  rw [hRat, Real.log_mul ho ha.ne', show Real.log a = s from Real.log_exp s]


open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open FloerGeometricContracts FloerCriticalContracts FloerPerturbations BoundaryFloerGauge

section OriginalRightCarrier
variable {K : Representative} {n ell k : ℕ} {hn : (n : ℝ) ≠ 0}
  {A : SmoothConnection K} {B : BoundaryRealizationData K n ell hn A k}
  {V : TotalGradientOutput K n ell hn A k B} {pi : Perturbation}
  {C R : OriginalCriticalConfiguration K n ell hn A k B pi}

/-- One and the same completed boundary gauge and a literal real translation.
The graph is the original closure of the actual native smooth gauge-action
triples; no quotient compatibility or endpoint identity is an input. -/
def originalGaugeShift (a b : TemporalTrajectory K n ell hn A k B V pi C R) : Prop :=
  ∃ (g : GaugeCompletion K n ell hn A k) (s : ℝ),
    ∀ t : ℝ, (g, a.curve (t + s), b.curve t) ∈ originalActionGraph K n ell hn A k

/-- The actual right autonomous path in the original boundary gauge quotient,
including its two genuine strong endpoints. -/
def originalClassPath (a : TemporalTrajectory K n ell hn A k B V pi C R) :
    Path (originalGaugeClass K n ell hn A k C.val) (originalGaugeClass K n ell hn A k R.val) := by
  let q := originalGaugeClass K n ell hn A k
  let f := q ∘ a.curve
  have hq := originalGaugeClass_continuous K n ell hn A k
  refine { toFun := compactValues f (q C.val) (q R.val)
           continuous_toFun := compactValues_continuous f (q C.val) (q R.val) (hq.comp a.continuous)
             (hq.continuousAt.tendsto.comp a.limit_minus) (hq.continuousAt.tendsto.comp a.limit_plus)
           source' := ?_, target' := ?_ }
  · simp [compactValues, q]
  · simp [compactValues, q]

private theorem originalClassPath_homotopic {a b : TemporalTrajectory K n ell hn A k B V pi C R}
    (h : originalGaugeShift a b) :
    Path.Homotopic (originalClassPath a) (originalClassPath b) := by
  obtain ⟨g, s, h⟩ := h
  let r := clockShift (Real.exp s) (Real.exp_pos s)
  have hrc : Continuous r := clockShift_continuous _ _
  have hr0 : r 0 = 0 := clockShift_zero _ _
  have hr1 : r 1 = 1 := clockShift_one _ _
  have he : originalClassPath b = (originalClassPath a).reparam r hrc hr0 hr1 := by
    ext t
    by_cases ht0 : t = 0
    · subst t
      change originalClassPath b 0 = originalClassPath a (r 0)
      rw [hr0, (originalClassPath b).source, (originalClassPath a).source]
    by_cases ht1 : t = 1
    · subst t
      change originalClassPath b 1 = originalClassPath a (r 1)
      rw [hr1, (originalClassPath b).target, (originalClassPath a).target]
    have hr : r t ≠ 0 ∧ r t ≠ 1 := clockShift_interior (Real.exp s) (Real.exp_pos s) t ht0 ht1
    change compactValues ((originalGaugeClass K n ell hn A k) ∘ b.curve) _ _ t =
      compactValues ((originalGaugeClass K n ell hn A k) ∘ a.curve) _ _ (r t)
    simp only [compactValues, ite_eq_right ht0, ite_eq_right ht1, ite_eq_right hr.1, ite_eq_right hr.2, Function.comp_apply]
    rw [show logit (r t) = logit t + s from clockShift_logit s t ht0 ht1]
    exact (Quot.sound (show OriginalGaugeRelation K n ell hn A k
        (a.curve (logit t + s)) (b.curve (logit t)) from ⟨g, h (logit t)⟩)).symm
  rw [he]
  exact ⟨Path.Homotopy.reparam _ r hrc hr0 hr1⟩

end OriginalRightCarrier

def ExpectedWholeB2738 : Prop :=
  ∀ (K : Representative) (n ell k : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) (B : BoundaryRealizationData K n ell hn A k)
    (V : TotalGradientOutput K n ell hn A k B) (pi : Perturbation)
    (C R : OriginalCriticalConfiguration K n ell hn A k B pi),
    let T := TemporalTrajectory K n ell hn A k B V pi C R
    let q := originalGaugeClass K n ell hn A k
    let start := q C.val
    let finish := q R.val
    (∀ a : T,
      Tendsto (q ∘ a.curve) atBot (𝓝 start) ∧ Tendsto (q ∘ a.curve) atTop (𝓝 finish) ∧
      originalClassPath a 0 = start ∧ originalClassPath a 1 = finish ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
        originalClassPath a t = q (a.curve (Real.log ((t : ℝ) / (1 - (t : ℝ)))))) ∧
    (∀ a b : T, originalGaugeShift a b →
      Path.Homotopic (originalClassPath a) (originalClassPath b)) ∧
    (∃ F : Quot (@originalGaugeShift K n ell k hn A B V pi C R) →
        Path.Homotopic.Quotient start finish,
      ∀ a : T, F (Quot.mk _ a) = Path.Homotopic.Quotient.mk (originalClassPath a)) ∧
    (∀ (x : OriginalGaugeQuotient K n ell hn A k)
      (init : Path.Homotopic.Quotient x start) (a b : T), originalGaugeShift a b →
        HonestLift.extend init (originalClassPath a) = HonestLift.extend init (originalClassPath b))

set_option maxHeartbeats 3000000 in
/-- The actual native three-dimensional C→R trajectories keep their same
endpoint-relative class and action on any fixed incoming honest lift under
their completed graph gauge and real translation. This is not a comparison
with the as yet unconstructed full four-dimensional orbit endpoint trace. -/
theorem the_same_outgoing_trajectory_keeps_its_actual_boundary_path : ExpectedWholeB2738 := by
  intro K n ell k hn A B V pi C R T q start finish
  have hq := originalGaugeClass_continuous K n ell hn A k
  have hc (a b : T) (h : originalGaugeShift a b) :
      Path.Homotopic.Quotient.mk (originalClassPath a) =
      Path.Homotopic.Quotient.mk (originalClassPath b) :=
    Path.Homotopic.Quotient.eq.mpr (originalClassPath_homotopic h)
  refine ⟨?_, fun _ _ h => originalClassPath_homotopic h, ?_, ?_⟩
  · intro a
    refine ⟨hq.continuousAt.tendsto.comp a.limit_minus,
      hq.continuousAt.tendsto.comp a.limit_plus,
      (originalClassPath a).source, (originalClassPath a).target, ?_⟩
    intro t ht0 ht1
    change compactValues (q ∘ a.curve) start finish t = _
    simp [compactValues, ht0, ht1, logit, odds]
  · exact ⟨Quot.lift (fun a : T => Path.Homotopic.Quotient.mk (originalClassPath a))
      (fun a b h => hc a b h), fun _ => rfl⟩
  · intro x init a b h
    exact congrArg (fun p : Path.Homotopic.Quotient start finish =>
      (⟨finish, init.trans p⟩ : HonestLift.BasedLift (OriginalGaugeQuotient K n ell hn A k) x)) (hc a b h)


open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry
open scoped Manifold

universe u

def ExpectedBodyCoreMiddleB2738 : Prop :=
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
        (∀ q : ASDGeometry.Complement S.completion, q.val ∉ H → a.val.val q = 0) →
        let qC := originalGaugeClass Y ν ell hn A k
          (c : FloerGeometricContracts.Configuration Y ν ell hn A k)
        ∃ (Rbody : CobordismPerturbations.EndRestrictionOutput S
            (CobordismPerturbations.coreConnection S a)) (T : ℝ),
          1 < T ∧
          (∀ (r : Completion.PositiveTime), T ≤ r.val → ∀ hr : 1 < r.val,
            Rbody.connection true r hr = FloerGeometricContracts.coreConnection A c.val) ∧
          (∀ aR : TemporalTrajectory Y ν ell hn A k B V pi C R,
            originalClassPath aR 0 = qC ∧
            Tendsto (originalGaugeClass Y ν ell hn A k ∘ aR.curve) atBot (𝓝 qC))

set_option maxHeartbeats 3000000 in
/-- The selected literal native C witness on the original outgoing physical
end binds the compactly cut body and the actual right class-path start, without
identifying the still outstanding noncompact body trace. -/
theorem the_same_selected_middle_core_is_read_by_the_body_cut_and_right_path :
    ExpectedBodyCoreMiddleB2738.{u} := by
  intro K d ν omega S hGeometry Y ell k hn A B V pi C R c hC hRead a H hH hSupport qC
  obtain ⟨Rbody, _, _, hTail⟩ :=
    OriginalPhysicalCoreEndCutReadsItsLiteralBoundary.the_same_physical_core_end_cut_reads_its_literal_boundary
      S hGeometry a
  obtain ⟨T, hT, hBody⟩ := hTail H hH hSupport
  have hRight := (the_same_outgoing_trajectory_keeps_its_actual_boundary_path
    Y ν ell k hn A B V pi C R).1
  refine ⟨Rbody, T, hT, fun r ht hr => (hBody true r ht hr).trans hRead.symm, ?_⟩
  have hEq : qC = originalGaugeClass Y ν ell hn A k C.val :=
    congrArg (originalGaugeClass Y ν ell hn A k) hC
  intro aR
  rw [hEq]
  exact ⟨(hRight aR).2.2.1, (hRight aR).1⟩

end KnotHolonomy.ProofExecution20261113.OriginalOutgoingTrajectoryKeepsItsActualBoundaryPath

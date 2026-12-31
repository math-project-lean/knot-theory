import KnotHolonomy.ProofExecution20261113.OriginalOneSignedCoefficientFormulaGivesTheActualEndReadingOnTheWholePositiveCollar
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteEndLiftVanishesNearItsActualSurface

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open private endSlice sliceParameter slice_off_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDFiniteEndLiftVanishesNearItsActualSurface
open OriginalASDPerturbationHasItsActualSignedEndLift
open OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport
open OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open private closedEndCarrier_isClosed closedEndCarrier_disjoint_surface from
  KnotHolonomy.ProofExecution20261113.OriginalASDFiniteEndLiftVanishesNearItsActualSurface
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxHeartbeats 760000000
set_option maxRecDepth 157000
set_option synthInstance.maxHeartbeats 5710000
set_option synthInstance.maxSize 7000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalBothTimedEndsHaveACommonActualParameterAndClosedSpatialSupportsForAllSingleGenerators

universe u

theorem one_true_time_selector_and_prior_closed_sets_work_for_all_reweighted_actual_singleton_lifts :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), (ν : ℝ) ≠ 0 →
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let M := Completion.Ambient disk
    let Z := fun e => Complement (ASDGeometry.endKnot (K := Knot) e)
    let loc := fun e => endSlice S.completion e
    ∀ P₀ : FamilyAt Knot,
    ∃ (time : M → Bool × ℝ) (H : ℕ → Set M),
      (∀ e r, ∀ y : Z e, time (loc e r y).val = (e, r.val)) ∧
      (∀ i, IsClosed (H i) ∧ Disjoint (H i) (range (Completion.surfaceMap disk)) ∧
        ∀ p ∈ H i, ∃ (e : Bool) (r : Completion.PositiveTime) (y : Z e),
          1 ≤ r.val ∧ p = (loc e r y).val) ∧
      ∀ Q : FamilyAt Knot, (∀ e, (Q e).generator = (P₀ e).generator) →
      ∀ (V : ∀ e, SmoothGradientOutput ν (Q e)) (A : E.NativeConnection)
        (R : EndRestrictionOutput S A),
        ∃ Y : ℕ → ASDClosedGraph.TwoForm E, ∀ i,
          actualTimedLift S Q V (fun e _ => lp.single 1 i ((Q e).weight i)) A R (Y i) ∧
          (∀ p : ASDGeometry.Complement S.completion, p.val ∉ H i → Y i p = 0) := by
  classical
  intro K d ν omega S hν E M Z loc P₀
  let embed : Bool × (UnitS3 × Completion.PositiveTime) → M :=
    fun x => ASDGeometry.openEndMap (d := d) x.1 x.2
  have hinj : Injective embed := by
    rintro ⟨e,p⟩ ⟨f,q⟩ h
    obtain ⟨he,hp⟩ :=
      (the_original_perturbed_open_ends_have_their_actual_inverse_tangents S).2 e f p q h
    exact Prod.ext he hp
  let read : Bool × (UnitS3 × Completion.PositiveTime) → Bool × ℝ :=
    fun x => (x.1, x.2.2.val)
  let fallback : M → Bool × ℝ := fun _ => (false, 0)
  let C (i : ℕ) (e : Bool) : Set UnitS3 :=
    (fun y : Z e => y.val) '' finiteCurveSupport (P₀ e) (i + 1)
  let H (i : ℕ) : Set M :=
    closedEndCarrier d false (C i false) ∪ closedEndCarrier d true (C i true)
  refine ⟨Function.extend embed read fallback, H, ?_, ?_, ?_⟩
  · intro e r y
    exact hinj.extend_apply read fallback (e, y.val, r)
  · intro i
    have spatial (e : Bool) :
        IsCompact (C i e) ∧ Disjoint (C i e) (range (KnotEnd K e)) := by
      have h := finiteCurveSupportAndHolonomy (P₀ e) (i + 1)
      exact ⟨h.2.1, h.2.2.2.1⟩
    refine ⟨(closedEndCarrier_isClosed d false (spatial false).1).union
        (closedEndCarrier_isClosed d true (spatial true).1),
      Set.disjoint_union_left.mpr
        ⟨closedEndCarrier_disjoint_surface S.completion false (spatial false).2,
         closedEndCarrier_disjoint_surface S.completion true (spatial true).2⟩, ?_⟩
    intro p hp
    obtain ⟨e, he⟩ : ∃ e, p ∈ closedEndCarrier d e (C i e) := by
      rcases hp with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    rcases he with ⟨⟨b,t⟩, ⟨⟨x,hx,hb⟩,ht⟩,rfl⟩
    rcases hx with ⟨y,_,rfl⟩
    let r : Completion.PositiveTime := ⟨t.val, by
      change (0 : ℝ) < t.val
      exact zero_lt_one.trans_le ht⟩
    refine ⟨e,r,y,ht,?_⟩
    change (if e then Completion.outerBoundary d else Completion.innerBoundary d) y.val = b at hb
    subst b
    cases e <;> rfl
  · intro Q hg V A R
    let P (i : ℕ) : CobordismPerturbations.Data K :=
      ⟨Q, fun e => lp.single 1 i ((Q e).weight i), fun _ => 0,
        fun _ _ => 1, fun _ _ => 0⟩
    have lifts (i : ℕ) := (the_original_perturbation_has_its_actual_signed_end_lift
      S (P i) V A R).exists
    choose Y hY using lifts
    refine ⟨Y, ?_⟩
    intro i
    constructor
    · refine ⟨(hY i).1, ?_⟩
      intro e p ht hp v w z
      simpa only [CobordismPerturbations.Data.normalizedGradient, P, one_smul,
        zero_smul, smul_zero, add_zero] using (hY i).2 e p ht hp v w z
    · have hfix : ∀ (e : Bool) (j : ℕ), i + 1 ≤ j → (P i).fixed e j = 0 := by
        intro e j hj
        exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 i ((Q e).weight i) (Nat.ne_of_gt hj)
      have htrans : ∀ (e : Bool) (j : ℕ), i + 1 ≤ j → (P i).transition e j = 0 :=
        fun _ _ _ => rfl
      have hfinite := actualFiniteEndLiftVanishesNearItsSurface S (P i) V
        (fun _ => i + 1) hν hfix htrans A R (Y i) (hY i)
      have hC (e : Bool) : finiteEndSpatialCarrier (P i) (fun _ => i + 1) e = C i e := by
        change (fun y : Z e => y.val) '' finiteCurveSupport (Q e) (i + 1) = _
        unfold C finiteCurveSupport
        rw [hg e]
      have hH : finiteEndAmbientCarrier d (P i) (fun _ => i + 1) = H i := by
        unfold finiteEndAmbientCarrier H
        rw [hC false, hC true]
      intro p hp
      apply hfinite.2.2.2.2.2.2.1 p
      rw [hH]
      exact hp

end KnotHolonomy.ProofExecution20261113.OriginalBothTimedEndsHaveACommonActualParameterAndClosedSpatialSupportsForAllSingleGenerators

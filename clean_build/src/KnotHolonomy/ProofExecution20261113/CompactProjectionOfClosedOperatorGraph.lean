import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.CompactProjectionOfClosedOperatorGraph

universe u v

open Set
open Function
open Submodule
open scoped Topology

set_option autoImplicit false

run_cmd Lean.logInfo "B449_ACTUAL_CLOSED_GRAPH_CONTEXT"

theorem original_completed_domain_parameterization_gives_compact_graph_projection :
    ∀ (V : Type u) (H : Type v)
        [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
        [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H],
      ∀ (G : Submodule ℂ (H × H)), IsClosed (G : Set (H × H)) →
      ∀ (i A : V →L[ℂ] H), Function.Injective i →
        (∀ x : V, (i x, A x) ∈ G) →
        (∀ y : G, ∃ x : V, (y : H × H) = (i x, A x)) →
        IsCompactOperator i →
        let j : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL;
        ∃ e : V ≃L[ℂ] G,
          (∀ x : V, (e x : H × H) = (i x, A x)) ∧
          j = i.comp e.symm.toContinuousLinearMap ∧ IsCompactOperator j := by
  intro V H _ _ _ _ _ _ G hG i A hi hInto hOnto hCompact
  let j : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL
  change ∃ e : V ≃L[ℂ] G, (∀ x : V, (e x : H × H) = (i x, A x)) ∧
    j = i.comp e.symm.toContinuousLinearMap ∧ IsCompactOperator j
  have hComplete : CompleteSpace G := hG.isComplete.completeSpace_coe
  let forward : V →L[ℂ] G := (i.prod A).codRestrict G hInto
  have hForward (x : V) : (forward x : H × H) = (i x, A x) := rfl
  have hInjective : Function.Injective forward := by
    intro x y hxy
    have hVal := congrArg (fun z : G => (z : H × H)) hxy
    rw [hForward x, hForward y] at hVal
    exact hi (congrArg Prod.fst hVal)
  have hSurjective : Function.Surjective forward := by
    intro y
    obtain ⟨x, hx⟩ := hOnto y
    exact ⟨x, Subtype.ext ((hForward x).trans hx.symm)⟩
  let e : V ≃L[ℂ] G :=
    ContinuousLinearEquiv.ofBijective forward
      (LinearMap.ker_eq_bot.mpr hInjective) (LinearMap.range_eq_top.mpr hSurjective)
  have hEval (x : V) : (e x : H × H) = (i x, A x) := hForward x
  have hProjection : j = i.comp e.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    have hy : (y : H × H) = (i (e.symm y), A (e.symm y)) := by
      simpa only [e.apply_symm_apply] using hEval (e.symm y)
    change (y : H × H).1 = i (e.symm y)
    exact congrArg Prod.fst hy
  refine ⟨e, hEval, hProjection, ?_⟩
  rw [hProjection]
  exact hCompact.comp_clm e.symm.toContinuousLinearMap

end KnotHolonomy.ProofExecution20261113.CompactProjectionOfClosedOperatorGraph

run_cmd Lean.logInfo "B449_SOURCE_EOF"

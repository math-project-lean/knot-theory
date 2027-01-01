import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E02NativeRepresentativeDescent
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction
open NativeCompactTestStages NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {F : A.Chart → Type v} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable {R : NativeLinearTransport A F} (L : NativeAtlasLaws A)
include L in
theorem deckChartReadback {i : A.Chart} {x : A.Model} (hx : x ∈ A.domain i)
    (k : ZMod (A.order i)) (s t : NativeCompactCore.Core A F R)
    (he : s.val i (A.deck i k x) = t.val i (A.deck i k x)) : s.val i x = t.val i x := by
  have h := congrArg (R.deck i (-k) (A.deck i k x)) he
  rw [← s.property.2.1.1 i (-k) _ (A.deck_mem i k x hx), ← t.property.2.1.1 i (-k) _ (A.deck_mem i k x hx),← A.deck_add i (-k) k x hx,neg_add_cancel,A.deck_zero i x hx] at h
  exact h
open NativeSobolevCompletion
open Filter
theorem physicalCauchyReadback {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (u : completedCore form) (t : E)
    (s : ℕ → E) (hs : Tendsto (fun n => coreInsertion form (s n)) atTop (nhds u)) :
    Tendsto (fun n => form.inner (s n) t) atTop (nhds (weakCoreAction form u t)) := by
  have h : Continuous (fun v : completedCore form => inner ℝ v (coreInsertion form t)) := by fun_prop
  have hh := (h.tendsto u).comp hs
  simpa only [Function.comp_def,coreInsertion_inner,weakCoreAction,LinearMap.coe_mk,AddHom.coe_mk] using hh
#print axioms physicalCauchyReadback
#print axioms deckChartReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction

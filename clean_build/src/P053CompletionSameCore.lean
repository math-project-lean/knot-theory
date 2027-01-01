import P053CompletionPairingReadback

/-! Canonical identity on the same original compact core, completed in
two proved identical physical norms. This is used only for exact donor
form readbacks, with no replacement of the original norm. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
open Function
open scoped Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevCompletion
namespace P053.CompletionSameCore
universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E]

def equiv (A B : PreInnerProductSpace.Core ℝ E)
    (h : ∀ a, B.inner a a = A.inner a a) : completedCore A ≃ₗᵢ[ℝ] completedCore B := by
  let e := CompletionPairingReadback.embeddingIsometry A B LinearMap.id h
  let f := CompletionPairingReadback.embeddingIsometry B A LinearMap.id (fun a => (h a).symm)
  apply LinearIsometryEquiv.ofSurjective e
  intro u
  refine ⟨f u,?_⟩
  have he : (fun v => e (f v)) = (fun v : completedCore B => v) :=
    (coreInsertion_denseRange B).equalizer (e.continuous.comp f.continuous) continuous_id
      (funext fun a => by
        change CompletionAmbient.embedding A B LinearMap.id
          (CompletionAmbient.embedding B A LinearMap.id (coreInsertion B a)) = coreInsertion B a
        rw [CompletionAmbient.embedding_core B A LinearMap.id (fun a => (h a).symm),
          CompletionAmbient.embedding_core A B LinearMap.id h]
        rfl)
  exact congrFun he u

theorem equiv_core (A B : PreInnerProductSpace.Core ℝ E)
    (h : ∀ a, B.inner a a = A.inner a a) (a : E) :
    equiv A B h (coreInsertion A a) = coreInsertion B a :=
  CompletionAmbient.embedding_core A B LinearMap.id h a

#print axioms equiv
#print axioms equiv_core
end P053.CompletionSameCore

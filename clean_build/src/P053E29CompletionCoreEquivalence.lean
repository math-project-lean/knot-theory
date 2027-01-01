import P053CompletionPairingReadback

/-! Extend a proved equivalence of two actual compact cores with identical
physical forms. Density is only the canonical density in each completion;
this gives no density or surjectivity statement about an original raw carrier. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
open Function
open scoped Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevCompletion
namespace P053.E29CompletionCoreEquivalence
universe u v
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]
  (A : PreInnerProductSpace.Core ℝ E) (B : PreInnerProductSpace.Core ℝ F)
  (L : E ≃ₗ[ℝ] F) (h : ∀ a, B.inner (L a) (L a) = A.inner a a)

include h in
theorem inverse_inner (b : F) :
    A.inner (L.symm b) (L.symm b) = B.inner b b := by
  simpa only [L.apply_symm_apply] using (h (L.symm b)).symm

def equiv : completedCore A ≃ₗᵢ[ℝ] completedCore B := by
  let e := CompletionPairingReadback.embeddingIsometry A B L.toLinearMap h
  let f := CompletionPairingReadback.embeddingIsometry B A L.symm.toLinearMap
    (inverse_inner A B L h)
  apply LinearIsometryEquiv.ofSurjective e
  intro u
  refine ⟨f u, ?_⟩
  have he : (fun v => e (f v)) = (fun v : completedCore B => v) :=
    (coreInsertion_denseRange B).equalizer (e.continuous.comp f.continuous) continuous_id
      (funext fun a => by
        change CompletionAmbient.embedding A B L.toLinearMap
          (CompletionAmbient.embedding B A L.symm.toLinearMap (coreInsertion B a)) =
            coreInsertion B a
        rw [CompletionAmbient.embedding_core B A L.symm.toLinearMap (inverse_inner A B L h),
          CompletionAmbient.embedding_core A B L.toLinearMap h]
        exact congrArg (coreInsertion B) (L.apply_symm_apply a))
  exact congrFun he u

theorem equiv_core (a : E) :
    equiv A B L h (coreInsertion A a) = coreInsertion B (L a) :=
  CompletionAmbient.embedding_core A B L.toLinearMap h a

theorem equiv_symm_core (b : F) :
    (equiv A B L h).symm (coreInsertion B b) = coreInsertion A (L.symm b) := by
  apply (equiv A B L h).injective
  rw [LinearIsometryEquiv.apply_symm_apply, equiv_core, L.apply_symm_apply]

#print axioms equiv
#print axioms equiv_core
#print axioms equiv_symm_core
end P053.E29CompletionCoreEquivalence

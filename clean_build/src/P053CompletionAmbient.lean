import P053CompletionSubmodule

/-! Construct the original completed band operator from its bounded
compact ambient realization. Exact norm equality and dense-core readback
replace any requirement to reconstruct arbitrary local packets into a
globally invariant compact core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
open Set Function
open scoped Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeSobolevCompletion

namespace P053.CompletionAmbient
universe u v
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {F : Type v} [AddCommGroup F] [Module ℝ F]
  (A : PreInnerProductSpace.Core ℝ E) (B : PreInnerProductSpace.Core ℝ F)
  (L : E →ₗ[ℝ] F) (hInner : ∀ a, B.inner (L a) (L a) = A.inner a a)

include hInner in
theorem core_norm (a : E) : ‖coreInsertion B (L a)‖ = ‖coreInsertion A a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coreInsertion_norm_sq,coreInsertion_norm_sq]
  exact hInner a

def embedding : completedCore A →L[ℝ] completedCore B :=
  P053.CompletionSubmodule.lift A B L

include hInner in
theorem embedding_core (a : E) :
    embedding A B L (coreInsertion A a) = coreInsertion B (L a) :=
  P053.CompletionSubmodule.lift_core A B L 1
    (fun a => by rw [core_norm A B L hInner,one_mul]) a

include hInner in
theorem embedding_norm (u : completedCore A) : ‖embedding A B L u‖ = ‖u‖ := by
  have he : (fun v => ‖embedding A B L v‖) = (fun v : completedCore A => ‖v‖) :=
    (coreInsertion_denseRange A).equalizer (embedding A B L).continuous.norm continuous_norm
      (funext fun a => by
        change ‖embedding A B L (coreInsertion A a)‖ = ‖coreInsertion A a‖
        rw [embedding_core A B L hInner,core_norm A B L hInner])
  exact congrFun he u

variable (Ahi : PreInnerProductSpace.Core ℝ E) (bandCore : E →ₗ[ℝ] E)

def band : completedCore Ahi →L[ℝ] completedCore A :=
  P053.CompletionSubmodule.lift Ahi A bandCore

variable (K : completedCore Ahi →L[ℝ] completedCore B)
  (hK : ∀ a, K (coreInsertion Ahi a) = coreInsertion B (L (bandCore a)))

include hInner hK in
theorem band_core_bound (a : E) :
    ‖coreInsertion A (bandCore a)‖ ≤ ‖K‖ * ‖coreInsertion Ahi a‖ := by
  rw [← core_norm A B L hInner,← hK]
  exact K.le_opNorm _

include hInner hK in
theorem band_core (a : E) :
    band A Ahi bandCore (coreInsertion Ahi a) = coreInsertion A (bandCore a) :=
  P053.CompletionSubmodule.lift_core Ahi A bandCore ‖K‖
    (band_core_bound A B L hInner Ahi bandCore K hK) a

include hInner hK in
theorem embedding_band :
    (embedding A B L).comp (band A Ahi bandCore) = K := by
  apply DFunLike.coe_injective
  exact (coreInsertion_denseRange Ahi).equalizer
    ((embedding A B L).comp (band A Ahi bandCore)).continuous K.continuous
    (funext fun a => by
      change embedding A B L (band A Ahi bandCore (coreInsertion Ahi a)) = K (coreInsertion Ahi a)
      rw [band_core A B L hInner Ahi bandCore K hK,embedding_core A B L hInner,hK])

include hInner hK in
theorem band_compact (hcompact : IsCompactOperator K) : IsCompactOperator (band A Ahi bandCore) := by
  apply P038.RellichCompactTransport.compact_of_norm_lower_bound
    (embedding A B L) 1 (by intro y; rw [embedding_norm A B L hInner]; simp)
  rw [embedding_band A B L hInner Ahi bandCore K hK]
  exact hcompact

#print axioms embedding_norm
#print axioms band_core
#print axioms band_compact
end P053.CompletionAmbient

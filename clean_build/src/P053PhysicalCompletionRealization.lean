import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03

/-! The I13 physical test realization is constructed from the actual
bounded order-zero inclusion and the original core weight multiplier.
Its continuity and dense-core physical pairing are theorems. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open scoped Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevCompletion

namespace P053.PhysicalCompletionRealization
universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  (F0 Fm : PreInnerProductSpace.Core ℝ E)
  (D : completedCore Fm →L[ℝ] completedCore F0) (W : E →ₗ[ℝ] E)

def realization : completedCore Fm →ₗ[ℝ] (E →ₗ[ℝ] ℝ) where
  toFun u := {
    toFun a := inner ℝ (D u) (coreInsertion F0 (W a))
    map_add' := by intro a b; rw [map_add,map_add,inner_add_right]
    map_smul' := by
      intro c a
      rw [map_smul,map_smul]
      exact inner_smul_right (D u) (coreInsertion F0 (W a)) c }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro a
    change inner ℝ (D (u+v)) (coreInsertion F0 (W a)) =
      inner ℝ (D u) (coreInsertion F0 (W a)) + inner ℝ (D v) (coreInsertion F0 (W a))
    rw [map_add,inner_add_left]
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro a
    change inner ℝ (D (c • u)) (coreInsertion F0 (W a)) =
      c * inner ℝ (D u) (coreInsertion F0 (W a))
    rw [map_smul]
    exact real_inner_smul_left (D u) (coreInsertion F0 (W a)) c

theorem continuous_test (a : E) : Continuous (fun u => realization F0 Fm D W u a) :=
  D.continuous.inner continuous_const

theorem core_readback
    (hD : ∀ a, D (coreInsertion Fm a) = coreInsertion F0 a) (a b : E) :
    realization F0 Fm D W (coreInsertion Fm a) b = F0.inner a (W b) := by
  change inner ℝ (D (coreInsertion Fm a)) (coreInsertion F0 (W b)) = _
  rw [hD,coreInsertion_inner]

#print axioms realization
#print axioms core_readback
end P053.PhysicalCompletionRealization

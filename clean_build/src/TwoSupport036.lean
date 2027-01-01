import LocalPair
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Compactness.Compact
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Knot036.Chart
open scoped ContDiff Manifold
open Set Filter Function Topology
open scoped Topology BigOperators Matrix


universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

theorem uniform_two_support {Y : Type*} [TopologicalSpace Y] {E : Y → Type*}
    [∀ q, AddCommGroup (E q)] [∀ q, Module ℂ (E q)]
    (a : (Fin 2 → ℂ) →ₗ[ℂ] ((q : Y) → E q))
    (hc : ∀ v, IsCompact (closure {q | a v q ≠ 0})) :
    ∃ K : Set Y, IsCompact K ∧ ∀ v q, a v q ≠ 0 → q ∈ K := by
  let b := Pi.basisFun ℂ (Fin 2)
  let K := ⋃ i, closure {q | a (b i) q ≠ 0}
  refine ⟨K,isCompact_iUnion (fun i => hc (b i)),?_⟩
  intro v q h
  by_contra hq
  have hz (i : Fin 2) : a (b i) q = 0 := by
    by_contra h'
    exact hq (mem_iUnion.mpr ⟨i,subset_closure h'⟩)
  apply h
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,Pi.smul_apply,hz,smul_zero]

#print axioms uniform_two_support
end Knot036.Tail
end

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryChart
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

def tangentialInsert4 : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun z := WithLp.toLp 2 (Fin.cases 0 z)
  map_add' x y := by
    ext i
    cases i using Fin.cases <;> simp
  map_smul' c x := by
    ext i
    cases i using Fin.cases <;> simp

def tangentialInsertCLM4 : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  tangentialInsert4.toContinuousLinearMap

theorem tangentialInsert4_zero (z : Fin 3 → ℝ) :
    (tangentialInsertCLM4 z).ofLp 0 = 0 := rfl

theorem tangentialInsert4_succ (z : Fin 3 → ℝ) (i : Fin 3) :
    (tangentialInsertCLM4 z).ofLp i.succ = z i := rfl

/-- The zero-normal model boundary is explicitly Euclidean three-space.
This map keeps the original ordered tangential coordinates. -/
def nativeBoundaryEuclideanHomeomorph : nativeHalfBoundary4 ≃ₜ (Fin 3 → ℝ) where
  toFun z i := z.val.val.ofLp i.succ
  invFun z := ⟨⟨tangentialInsertCLM4 z,by rw [tangentialInsert4_zero]⟩,
    tangentialInsert4_zero z⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    cases i using Fin.cases with
    | zero => exact z.property.symm
    | succ j => rfl
  right_inv z := rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact (EuclideanSpace.proj i.succ).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun :=
    (tangentialInsertCLM4.continuous.subtype_mk
      (fun z => by rw [tangentialInsert4_zero])).subtype_mk
        (fun z => tangentialInsert4_zero z)

#print axioms tangentialInsertCLM4
#print axioms nativeBoundaryEuclideanHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

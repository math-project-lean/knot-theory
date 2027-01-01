import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01BoundaryCoordinateSmoothness
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Explicit full Euclidean-four split into the SAME ordered tangential-three
coordinates and its signed normal coordinate. -/
def tangentNormalSplitLinear4 : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] ((Fin 3 → ℝ) × ℝ) where
  toLinearMap := (tangentialProjectCLM4.prod (EuclideanSpace.proj (0 : Fin 4))).toLinearMap
  invFun z := tangentialInsertCLM4 z.1 + z.2 • normalUnit4
  left_inv z := by
    ext i
    cases i using Fin.cases with
    | zero =>
      change 0 + z.ofLp 0 * 1 = z.ofLp 0
      simp
    | succ j =>
      change z.ofLp j.succ + z.ofLp 0 * normalUnit4.ofLp j.succ = z.ofLp j.succ
      simp [normalUnit4]
  right_inv z := by
    apply Prod.ext
    · funext i
      change z.1 i + z.2 * normalUnit4.ofLp i.succ = z.1 i
      simp [normalUnit4]
    · change 0 + z.2 * 1 = z.2
      simp

def tangentNormalSplit4 : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ((Fin 3 → ℝ) × ℝ) :=
  tangentNormalSplitLinear4.toContinuousLinearEquiv

theorem tangentNormalSplit4_apply (z : EuclideanSpace ℝ (Fin 4)) :
    tangentNormalSplit4 z = (tangentialProjectCLM4 z,z.ofLp 0) := rfl

theorem tangentNormalSplit4_symm_apply (u : Fin 3 → ℝ) (t : ℝ) :
    tangentNormalSplit4.symm (u,t) = tangentialInsertCLM4 u + t • normalUnit4 := rfl

#print axioms tangentNormalSplit4
#print axioms tangentNormalSplit4_apply
#print axioms tangentNormalSplit4_symm_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

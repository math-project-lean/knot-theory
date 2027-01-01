import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Lean.Elab.Command

run_cmd do
  IO.println "PHASE=P053FourDimensionalNormalSplit_imports_ready"
  (← IO.getStdout).flush

/-! The ordered four coordinates are split into their first two real
coordinates and the same complex normal plane given by coordinates 2,3. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 100000
open scoped Topology InnerProductSpace
namespace P053.ParallelMetricExtension4D
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

def canonicalNormalProjection : E →L[ℝ] E2 := LinearMap.toContinuousLinearMap {
  toFun z := WithLp.toLp 2 ![z 2, z 3]
  map_add' z w := by ext i; fin_cases i <;> rfl
  map_smul' c z := by ext i; fin_cases i <;> rfl }

def canonicalSplit : E ≃L[ℝ] (E2 × ℂ) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)).trans
    ((ContinuousLinearEquiv.refl ℝ E2).prodCongr
      Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv)

theorem canonicalSplit_normal (z : E) :
    (canonicalSplit z).2 =
      Complex.orthonormalBasisOneI.repr.symm (canonicalNormalProjection z) := by
  change Complex.orthonormalBasisOneI.repr.symm
    (((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)) z).2) = _
  apply congrArg Complex.orthonormalBasisOneI.repr.symm
  ext i
  fin_cases i <;> rfl

theorem canonicalNormalProjection_eq_zero_iff (z : E) :
    canonicalNormalProjection z = 0 ↔ (canonicalSplit z).2 = 0 := by
  rw [canonicalSplit_normal]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    exact h.trans (map_zero _).symm

theorem canonicalSplit_normal_norm (z : E) :
    ‖(canonicalSplit z).2‖ = ‖canonicalNormalProjection z‖ := by
  rw [canonicalSplit_normal]
  exact Complex.orthonormalBasisOneI.repr.symm.norm_map _

#print axioms canonicalSplit_normal
#print axioms canonicalNormalProjection_eq_zero_iff
#print axioms canonicalSplit_normal_norm
end P053.ParallelMetricExtension4D

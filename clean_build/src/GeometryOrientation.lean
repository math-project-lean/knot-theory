import GeometryCoframe
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  (g : E →L[ℝ] E →L[ℝ] ℝ)
  (hsym : ∀ v w, g v w = g w v)
  (hpos : ∀ v, v ≠ 0 → 0 < g v v)
  (b : Module.Basis (Fin r) ℝ E)

theorem metricGramSchmidt_triangular (i j : Fin r) (hij : i < j) :
    b.repr (metricGramSchmidt g hsym hpos b i) j = 0 := by
  letI : Module ℝ E := inferInstance
  let C := positiveMetricCore g hsym hpos
  letI : InnerProductSpace.Core ℝ E := C
  letI : NormedAddCommGroup E := C.toNormedAddCommGroup
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  exact InnerProductSpace.gramSchmidt_triangular hij b

theorem metricGramSchmidt_diagonal (j : Fin r) :
    b.repr (metricGramSchmidt g hsym hpos b j) j = 1 := by
  classical
  rw [metricGramSchmidt_recursive]
  simp only [map_sub, map_sum, map_smul, Finsupp.sub_apply,
    Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_eq_same]
  have hz : ∑ k ∈ Finset.Iio j,
      (g (metricGramSchmidt g hsym hpos b k) (b j) /
        g (metricGramSchmidt g hsym hpos b k) (metricGramSchmidt g hsym hpos b k)) *
        b.repr (metricGramSchmidt g hsym hpos b k) j = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [metricGramSchmidt_triangular g hsym hpos b k j (Finset.mem_Iio.mp hk), mul_zero]
  rw [hz, sub_zero]

theorem metricUnitFrame_triangular (i j : Fin r) (hij : i < j) :
    b.repr (metricUnitFrame g hsym hpos b i) j = 0 := by
  simp only [metricUnitFrame, map_smul, Finsupp.smul_apply, smul_eq_mul,
    metricGramSchmidt_triangular g hsym hpos b i j hij, mul_zero]

theorem metricUnitFrame_diagonal_pos (j : Fin r) :
    0 < b.repr (metricUnitFrame g hsym hpos b j) j := by
  simp only [metricUnitFrame, map_smul, Finsupp.smul_apply, smul_eq_mul,
    metricGramSchmidt_diagonal, mul_one]
  exact inv_pos.mpr (Real.sqrt_pos.mpr
    (hpos _ (metricGramSchmidt_nonzero g hsym hpos b j)))

/-- Gram--Schmidt preserves the orientation of the actual fixed coordinates. -/
theorem metricUnitFrame_det_pos :
    0 < (b.toMatrix (metricUnitFrame g hsym hpos b)).det := by
  have htri : (b.toMatrix (metricUnitFrame g hsym hpos b)).IsUpperTriangular := by
    intro i j hij
    exact metricUnitFrame_triangular g hsym hpos b j i hij
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_pos (fun j _ => metricUnitFrame_diagonal_pos g hsym hpos b j)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry

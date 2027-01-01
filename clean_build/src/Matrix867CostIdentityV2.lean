import Joint860QualifiedV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03MatrixFromTensor
noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Topology ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03
theorem matrix867_bilinear_exact {m : ℕ} (B : Coord m →L[ℝ] Coord m →L[ℝ] ℝ)
    (v w : Coord m) : ∑ i, ∑ j, v i * tensorMatrix B i j * w j = B v w := by
  have split (x : Coord m) : ∑ i, x i • axisVector i = x := by
    funext i
    simp [Finset.sum_apply,axisVector,Pi.single_apply]
  conv_rhs => rw [← split v, ← split w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    tensorMatrix, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem matrix867_metricSquare_exact {m : ℕ} (T : Coord m → Coord m →L[ℝ] Coord m →L[ℝ] ℝ)
    (z v : Coord m) : GC06.metricSquare (fun q => tensorMatrix (T q)) z v = T z v v :=
  matrix867_bilinear_exact (T z) v v
#print axioms matrix867_metricSquare_exact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03

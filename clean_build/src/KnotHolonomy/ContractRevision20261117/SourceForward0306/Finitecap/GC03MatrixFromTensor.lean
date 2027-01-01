import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02OriginalCapFiniteTensor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03OpenBoxUniqueness
import Mathlib.LinearAlgebra.Matrix.PosDef
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03

def tensorMatrix {m : ℕ} (B : Coord m →L[ℝ] Coord m →L[ℝ] ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => B (axisVector i) (axisVector j)

theorem tensorMatrix_posDef {m : ℕ} (B : Coord m →L[ℝ] Coord m →L[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ v, v ≠ 0 → 0 < B v v) : (tensorMatrix B).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose_apply,tensorMatrix,hs (axisVector j) (axisVector i)]
  · intro v hv
    convert hp v hv using 1
    have split (x : Coord m) : ∑ i, x i • axisVector i = x := by
      funext i
      simp [Finset.sum_apply,axisVector,Pi.single_apply]
    conv_rhs => rw [← split v]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul,Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,tensorMatrix,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs (axisVector j) (axisVector i)]
    ring

theorem tensorMatrix_contDiffOn {m : ℕ} (T : Coord m → Coord m →L[ℝ] Coord m →L[ℝ] ℝ)
    (U : Set (Coord m)) (hT : ContDiffOn ℝ ∞ T U) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun p => tensorMatrix (T p) i j) U :=
  (hT.clm_apply contDiffOn_const).clm_apply contDiffOn_const
#print axioms tensorMatrix_posDef
#print axioms tensorMatrix_contDiffOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03

import FreezeChart
import TwistedMatrix
import SpinAlgebra

noncomputable section

open scoped BigOperators

namespace Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

private theorem compose_basis (R : Frame4) (k i : Fin 4) :
    (∑ j : Fin 4, (R (unit j)) k * (R.symm (unit i)) j) = if k = i then 1 else 0 := by
  let L : Plane →L[ℝ] ℝ := (EuclideanSpace.proj k).comp R.toContinuousLinearMap
  let v : Plane := R.symm (unit i)
  have hBasis : (∑ j : Fin 4, v j • unit j) = v := by
    simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  calc
    _ = ∑ j : Fin 4, v j * L (unit j) :=
      Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    _ = L (∑ j : Fin 4, v j • unit j) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = L v := congrArg L hBasis
    _ = _ := by
      change R (R.symm (unit i)) k = _
      exact (congrArg (fun u : Plane => u k) (R.apply_symm_apply (unit i))).trans
        (EuclideanSpace.single_apply i (1 : ℝ) k)

private theorem unfreeze_symbol (A : FirstMatrix) (R : Frame4) (y : Plane) (k : Fin 4) :
    (∑ j : Fin 4, (R (unit j)) k • changeA A R y j 0) = A k y := by
  calc
    _ = ∑ j : Fin 4, ∑ i : Fin 4, ((R (unit j)) k * (R.symm (unit i)) j) • A i y := by
      simp only [changeA, map_zero, add_zero, Finset.smul_sum, smul_smul]
    _ = ∑ i : Fin 4, (if k = i then (1 : ℝ) else 0) • A i y := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, compose_basis]
    _ = _ := by
      rw [Fintype.sum_eq_single k]
      · simp <;> exact one_smul ℝ _
      · intro i hi
        rw [if_neg (Ne.symm hi)]
        exact zero_smul ℝ (A i y)

theorem freeze_formula (A : FirstMatrix) (R : Frame4) (y : Plane)
    (h : ∀ (j : Fin 4) (v : Fibre),
      changeA A R y j 0 v = P046.SymbolMatrix.asdEuclidean (Pi.single j (1 : ℝ)) v)
    (k : Fin 4) :
    A k y = ∑ j : Fin 4, (R (unit j)) k • P046.SymbolMatrix.asdEuclidean (Pi.single j (1 : ℝ)) := by
  calc
    _ = ∑ j : Fin 4, (R (unit j)) k • changeA A R y j 0 :=
      (unfreeze_symbol A R y k).symm
    _ = _ := Finset.sum_congr rfl (fun j _ =>
      congrArg (fun L : FlatOp => (R (unit j)) k • L) (ContinuousLinearMap.ext (h j)))

theorem spin_of_freeze (A : FirstMatrix) (R : Frame4) (y : Plane)
    (h : ∀ (j : Fin 4) (v : Fibre),
      changeA A R y j 0 v = P046.SymbolMatrix.asdEuclidean (Pi.single j (1 : ℝ)) v)
    (k : Fin 4) : IsSpin (A k y) := by
  rw [freeze_formula A R y h k]
  exact IsSpin.sum Finset.univ _
    (fun j _ => (IsSpin.asd (Pi.single j (1 : ℝ))).smul ((R (unit j)) k))

#print axioms freeze_formula
#print axioms spin_of_freeze

end Knot036.Chart
end

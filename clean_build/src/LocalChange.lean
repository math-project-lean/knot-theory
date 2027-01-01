import FreezeChart
import TwistedMatrix
import SpinDerivative
import PhysicalASDSymbol

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open scoped BigOperators

namespace Knot036.Chart

private theorem unit_coordinates (v : Plane) :
    (∑ j : Fin 4, v j • unit j) = v := by
  simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

theorem change_coupled (A : FirstMatrix) (B : ZeroMatrix) (C : Connection RGB)
    (y : Plane) (R : Frame4) :
    changeB (coupled A B (turnedForm C (turn C y))) R y =
      coupled (changeA A R y) (changeB B R y) (localForm C y R) := by
  funext x
  let z : Plane := y + R x
  let c (i j : Fin 4) : ℝ := R.symm (unit i) j
  have hBasis (i : Fin 4) : (∑ j, c i j • R (unit j)) = unit i := by
    calc
      _ = R (∑ j, c i j • unit j) := by simp only [map_sum, map_smul]
      _ = R (R.symm (unit i)) := congrArg R (unit_coordinates (R.symm (unit i)))
      _ = _ := R.apply_symm_apply (unit i)
  let form : Plane →ₗ[ℝ] ColOp :=
    { toFun := gauged C (turn C y) z
      map_add' := gauged_add C (turn C y) z
      map_smul' := gauged_smul C (turn C y) z }
  have hRead (i : Fin 4) :
      spread (turnedForm C (turn C y) i z) =
        ∑ j, c i j • spread (localForm C y R j x) := by
    change spread (form (unit i)) = ∑ j, c i j • spread (form (R (unit j)))
    calc
      _ = spread (form (∑ j, c i j • R (unit j))) :=
        congrArg (fun w : Plane => spread (form w)) (hBasis i).symm
      _ = _ := by simp only [map_sum, map_smul]
  change B z + (∑ i, A i z * spread (turnedForm C (turn C y) i z)) =
    B z + ∑ j, (∑ i, c i j • A i z) * spread (localForm C y R j x)
  congr 1
  simp only [hRead, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  apply ContinuousLinearMap.ext
  intro v
  simp

#print axioms change_coupled

end Knot036.Chart

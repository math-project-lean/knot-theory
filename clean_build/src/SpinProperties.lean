import FreezeChart
import TwistedMatrix
import SpinDerivative
import SpinAlgebra

noncomputable section

open Filter
open Set
open Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

private abbrev flatAdj : FlatOp ≃ₗᵢ[ℝ] FlatOp := ContinuousLinearMap.adjoint

theorem IsSpin.oppA {U : Set Plane} (A : FirstMatrix)
    (hA : ∀ i z, z ∈ U → IsSpin (A i z)) (i : Fin 4) (z : Plane) (hz : z ∈ U) :
    IsSpin (Knot036.Chart.oppA A i z) :=
  (hA i z hz).adjoint.neg

theorem IsSpin.oppB {U : Set Plane} (A : FirstMatrix) (B : ZeroMatrix)
    (hU : IsOpen U) (hSmooth : ∀ j, ContDiffOn ℝ ∞ (A j) U)
    (hA : ∀ j z, z ∈ U → IsSpin (A j z)) (hB : ∀ z ∈ U, IsSpin (B z))
    (z : Plane) (hz : z ∈ U) : IsSpin (Knot036.Chart.oppB A B z) := by
  unfold Knot036.Chart.oppB
  apply (hB z hz).adjoint.sub
  refine IsSpin.sum Finset.univ _ (fun j _ => ?_)
  have hSmoothAdj : ContDiffOn ℝ ∞ (fun x => (A j x).adjoint) U :=
    flatAdj.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn (hSmooth j)
  have hDiff : DifferentiableAt ℝ (fun x => (A j x).adjoint) z :=
    (hSmoothAdj.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  exact IsSpin.deriv (fun x => (A j x).adjoint) z (unit j) hDiff
    ((hU.eventually_mem hz).mono (fun x hx => (hA j x hx).adjoint))

theorem IsSpin.changeA {U : Set Plane} (A : FirstMatrix)
    (hA : ∀ i z, z ∈ U → IsSpin (A i z))
    (R : Frame4) (y x : Plane) (hx : y + R x ∈ U) (j : Fin 4) :
    IsSpin (Knot036.Chart.changeA A R y j x) := by
  unfold Knot036.Chart.changeA
  exact IsSpin.sum Finset.univ _
    (fun i _ => (hA i (y + R x) hx).smul (R.symm (unit i) j))

theorem IsSpin.changeB {U : Set Plane} (B : ZeroMatrix)
    (hB : ∀ z ∈ U, IsSpin (B z)) (R : Frame4) (y x : Plane) (hx : y + R x ∈ U) :
    IsSpin (Knot036.Chart.changeB B R y x) :=
  hB (y + R x) hx

theorem oppB_coupled {U : Set Plane} (A : FirstMatrix) (B : ZeroMatrix) (c : Colours)
    (hA : ∀ j z, z ∈ U → IsSpin (A j z))
    (hsk : ∀ j z, z ∈ U → (c j z).adjoint = -c j z)
    (z : Plane) (hz : z ∈ U) :
    oppB A (coupled A B c) z = coupled (oppA A) (oppB A B) c z := by
  have hTerm (j : Fin 4) :
      flatAdj (A j z * spread (c j z)) = -(flatAdj (A j z)) * spread (c j z) := by
    calc
      _ = (spread (c j z)).adjoint * (A j z).adjoint :=
        ContinuousLinearMap.adjoint_comp (A j z) (spread (c j z))
      _ = _ := by
        rw [← spread_adjoint, hsk j z hz, map_neg]
        simp only [neg_mul]
        exact congrArg Neg.neg (((hA j z hz).adjoint.commute (c j z)).symm)
  let D : FlatOp := ∑ j, fderiv ℝ (fun x => (A j x).adjoint) z (unit j)
  change flatAdj (B z + ∑ j, A j z * spread (c j z)) - D =
    flatAdj (B z) - D + ∑ j, -(flatAdj (A j z)) * spread (c j z)
  simp only [map_add, map_sum, hTerm]
  abel

#print axioms IsSpin.oppA
#print axioms IsSpin.oppB
#print axioms IsSpin.changeA
#print axioms IsSpin.changeB
#print axioms oppB_coupled

end Knot036.Chart
end

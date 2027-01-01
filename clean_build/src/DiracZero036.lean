import DiracFirst036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {W : Set Plane} {A a : FirstMatrix} {G : MetricArray} {Γ : TangentConn}
  {C D : FibreConn}

theorem diracTerm_smooth (hs : ∀ k, ContDiffOn ℝ ∞ (a k) W)
    (hC : ContDiffOn ℝ ∞ C W) : ContDiffOn ℝ ∞ (diracTerm a C) W :=
  ContDiffOn.sum (fun k _ => (hs k).mul (hC.clm_apply contDiffOn_const))

theorem diracTerm_deriv (ha : ∀ k, DifferentiableAt ℝ (a k) 0)
    (hC : DifferentiableAt ℝ C 0) (v : Plane) :
    fderiv ℝ (diracTerm a C) 0 v =
      ∑ j, (a j 0 * fderiv ℝ C 0 v (unit j) + fderiv ℝ (a j) 0 v * C 0 (unit j)) := by
  have hc (j : Fin 4) : DifferentiableAt ℝ (fun x => C x (unit j)) 0 :=
    hC.clm_apply (differentiableAt_const _)
  have hd (j : Fin 4) (_ : j ∈ Finset.univ) :
      DifferentiableAt ℝ (fun x => a j x * C x (unit j)) 0 := (ha j).mul (hc j)
  unfold diracTerm
  rw [fderiv_fun_sum hd, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul' (ha j) (hc j)]
  change a j 0 * fderiv ℝ (fun x => C x (unit j)) 0 v +
    fderiv ℝ (a j) 0 v * C 0 (unit j) = _
  rw [(hC.hasFDerivAt.clm_apply (hasFDerivAt_const (unit j) (0 : Plane))).fderiv]
  simp

theorem dirac_zero_expand (ha : ∀ k, DifferentiableAt ℝ (a k) 0)
    (hC : DifferentiableAt ℝ C 0) (A : FirstMatrix) (B : ZeroMatrix) :
    zeroField A B (diracTerm a C) 0 =
      (∑ j, (B 0 * a j 0 + ∑ i, A i 0 * fderiv ℝ (a j) 0 (unit i)) * C 0 (unit j)) +
      ∑ i, ∑ j, A i 0 * a j 0 * fderiv ℝ C 0 (unit i) (unit j) := by
  unfold zeroField
  simp only [diracTerm_deriv ha hC]
  rw [show diracTerm a C 0 = ∑ j, a j 0 * C 0 (unit j) from rfl]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun j i => A i 0 * (fderiv ℝ (a j) 0 (unit i) * C 0 (unit j)))]
  abel

theorem dirac_zero (h : scalarSecond A a G W) (ht : symmetricConn Γ W)
    (hp : parallelSymbol a C D Γ W) (h0 : (0 : Plane) ∈ W)
    (ha : ∀ k, DifferentiableAt ℝ (a k) 0) (hC : DifferentiableAt ℝ C 0) :
    zeroField A (diracTerm A D) (diracTerm a C) 0 =
      (∑ j, geometricDrift G Γ j 0 • C 0 (unit j)) +
      ∑ i, ∑ j, A i 0 * a j 0 * (fderiv ℝ C 0 (unit i) (unit j) +
        C 0 (unit i) * C 0 (unit j)) := by
  rw [dirac_zero_expand ha hC]
  simp only [dirac_parallel h ht hp 0 h0, add_mul, Finset.sum_mul, op_smul_mul, one_mul, mul_add,
    Finset.sum_add_distrib,mul_assoc]
  rw [Finset.sum_comm (f := fun j i => A i 0 * (a j 0 * (C 0 (unit i) * C 0 (unit j))))]
  abel
#print axioms diracTerm_smooth
#print axioms diracTerm_deriv
#print axioms dirac_zero_expand
#print axioms dirac_zero
end Knot036.Chart
end

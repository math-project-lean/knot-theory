import DiracData036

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

theorem op_mul_smul (r : ℝ) (L M : FlatOp) : L * (r • M) = r • (L * M) := by
  apply ContinuousLinearMap.ext
  intro v
  simp

theorem op_smul_mul (r : ℝ) (L M : FlatOp) : (r • L) * M = r • (L * M) := rfl

theorem second_symmetric (h : scalarSecond A a G W) (x : Plane) (hx : x ∈ W)
    (i j : Fin 4) : G i j x = G j i x := by
  have he := (h x hx i j).symm.trans ((add_comm _ _).trans (h x hx j i))
  have hv := congrArg (fun L : FlatOp => fibreMatrix L (0,0) (0,0)) he
  simp only [fibreMatrix_smul, Matrix.smul_apply, fibreMatrix_one, Matrix.one_apply,ite_true,
    smul_eq_mul,mul_one] at hv
  linarith

theorem christ_contraction (h : scalarSecond A a G W) (ht : symmetricConn Γ W)
    (x : Plane) (hx : x ∈ W) (k : Fin 4) :
    (∑ i, ∑ j, christ Γ x i j k • (A i x * a j x)) =
      - (geometricDrift G Γ k x • (1 : FlatOp)) := by
  apply fibreMatrix_injective
  apply Matrix.ext
  intro m n
  let P (i j : Fin 4) := christ Γ x i j k * fibreMatrix (A i x * a j x) m n
  let Y (i j : Fin 4) := G i j x * christ Γ x i j k * (1:Band) m n
  have e (i j : Fin 4) : P i j + P j i = -(2:ℝ) * Y i j := by
    have hs : christ Γ x j i k = christ Γ x i j k :=
      congrArg (fun z : Plane => z k) (ht x hx (unit j) (unit i))
    have he := congrArg (fun L : FlatOp => fibreMatrix L m n) (h x hx i j)
    simp only [fibreMatrix_add,Matrix.add_apply,fibreMatrix_smul,Matrix.smul_apply,
      smul_eq_mul,fibreMatrix_one] at he
    unfold P Y
    rw [hs,←mul_add,he]
    ring
  have e' := congrArg (fun Z : Fin 4 → Fin 4 → ℝ => ∑ i, ∑ j, Z i j)
    (funext (fun i => funext (e i)))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at e'
  rw [←Finset.sum_comm (f := P)] at e'
  simp only [fibreMatrix_sum,Matrix.sum_apply,fibreMatrix_smul,Matrix.smul_apply,
    smul_eq_mul,fibreMatrix_one,fibreMatrix_neg,Matrix.neg_apply,geometricDrift,Finset.sum_mul]
  change (∑ i, ∑ j, P i j) = -(∑ i, ∑ j, Y i j)
  linarith only [e']

theorem dirac_parallel (h : scalarSecond A a G W) (ht : symmetricConn Γ W)
    (hp : parallelSymbol a C D Γ W) (x : Plane) (hx : x ∈ W) (k : Fin 4) :
    diracTerm A D x * a k x + (∑ i, A i x * fderiv ℝ (a k) x (unit i)) =
      geometricDrift G Γ k x • (1 : FlatOp) + ∑ i, A i x * a k x * C x (unit i) := by
  unfold diracTerm
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  have e (i : Fin 4) :
      A i x * D x (unit i) * a k x + A i x * fderiv ℝ (a k) x (unit i) =
        A i x * a k x * C x (unit i) - ∑ j, christ Γ x i j k • (A i x * a j x) := by
    rw [add_comm, mul_assoc (A i x) (D x _),←mul_add,hp x hx i k,mul_sub,
      Finset.mul_sum,←mul_assoc]
    simp only [op_mul_smul]
  simp only [e, Finset.sum_sub_distrib,christ_contraction h ht x hx k]
  abel

theorem dirac_first (h : scalarSecond A a G W) (ht : symmetricConn Γ W)
    (hp : parallelSymbol a C D Γ W) :
    scalarFirst A (diracTerm A D) a (diracTerm a C) G (geometricDrift G Γ) C W := by
  intro x hx k
  have he (i : Fin 4) :
      A i x * a k x * C x (unit i) + A k x * (a i x * C x (unit i)) =
        -((2:ℝ) • (G k i x • C x (unit i))) := by
    rw [←mul_assoc (A k x), ←add_mul,add_comm (A i x * a k x),h x hx,op_smul_mul,one_mul,
      neg_mul]
    apply fibreMatrix_injective
    simp only [fibreMatrix_smul,fibreMatrix_neg,neg_smul,mul_smul]
  unfold oneField
  rw [add_right_comm,dirac_parallel h ht hp x hx k,add_assoc]
  unfold diracTerm connLine
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  simp only [he,Finset.sum_neg_distrib,Finset.smul_sum,sub_eq_add_neg]
#print axioms op_mul_smul
#print axioms op_smul_mul
#print axioms second_symmetric
#print axioms christ_contraction
#print axioms dirac_parallel
#print axioms dirac_first
end Knot036.Chart
end

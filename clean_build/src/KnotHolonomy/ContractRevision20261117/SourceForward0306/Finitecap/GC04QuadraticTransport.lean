import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04ConnectionChange
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
variable {m : ℕ}
def contract (C : DerivMat m) (v : Coord m) : Coord m :=
  ∑ i, v i • (C i).mulVec v
theorem acceleration_contract (g : MetricCoeff m) (q v : Coord m) :
    acceleration g q v = -contract (frameConnection (g q) (metricPartial g q)) v := by
  funext k
  simp only [acceleration,contract,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,
    Matrix.mulVec,dotProduct,smul_eq_mul,Finset.mul_sum,connection_readback,neg_inj]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring
theorem quadratic_transport (J : Mat m) (C B P : DerivMat m) (v : Coord m)
    (law : ∀ i, J*C i = P i + weighted J B i * J) :
    J.mulVec (contract C v) = contract P v + contract B (J.mulVec v) := by
  have eq (i) : J.mulVec ((C i).mulVec v) = (P i).mulVec v +
      ∑ b, J b i • (B b).mulVec (J.mulVec v) := by
    rw [Matrix.mulVec_mulVec,law,Matrix.add_mulVec]
    rw [←Matrix.mulVec_mulVec v (weighted J B i) J]
    have step (w : Coord m) : (weighted J B i).mulVec w = ∑ b, J b i • (B b).mulVec w := by
      funext k
      simp only [weighted,Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,
        Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro a _; ring
    rw [step]
  simp only [contract,Matrix.mulVec_sum,Matrix.mulVec_smul,eq,smul_add,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  simp only [Matrix.mulVec,dotProduct,Finset.sum_smul]
  apply Finset.sum_congr rfl; intro j _; rw [mul_comm (v j)]
#print axioms acceleration_contract
#print axioms quadratic_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04

import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalPairNaturality
noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {C V : Type*} [AddCommGroup C] [AddCommGroup V] [Module ℚ V]
def fractionSpan (f : C →+ V) : Submodule ℚ V where
  carrier := {v | ∃ m : ℕ,0 < m ∧ ∃ c : C, (m:ℚ) • v = f c}
  zero_mem' := ⟨1,by decide,0,by simp⟩
  add_mem' := by
    rintro a b ⟨m,hm,c,ec⟩ ⟨n,hn,d,ed⟩
    refine ⟨m*n,Nat.mul_pos hm hn,n • c + m • d,?_⟩
    rw [map_add,map_nsmul,map_nsmul,Nat.cast_mul,smul_add,mul_comm (m:ℚ),mul_smul,ec,
      mul_comm (n:ℚ),mul_smul,ed]
    simp only [Nat.cast_smul_eq_nsmul]
  smul_mem' := by
    rintro q v ⟨m,hm,c,ec⟩
    refine ⟨q.den*m,Nat.mul_pos q.den_pos hm,q.num • c,?_⟩
    rw [Nat.cast_mul,smul_smul,map_zsmul,← ec,← Int.cast_smul_eq_zsmul ℚ,smul_smul]
    congr 1
    calc
      (q.den : ℚ) * m * q = (q * q.den) * m := by ring
      _ = (q.num : ℚ) * m := by rw [Rat.mul_den_eq_num]
theorem fromInteger_fraction (f : C →+ V) (c : C) : f c ∈ fractionSpan f := ⟨1,by decide,c,by simp⟩
#print axioms fractionSpan
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04

import ActualFirstMembraneOrbit
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "H" => currentH2CObject (CapFilledCarrier x d N)
local notation "D" => positiveDeckHom x d p
local notation "b" => fun (j : Fin N) (i : Fin 2) => currentFilledComplexMembrane x d N (Nat.zero_lt_succ p) j i

theorem actual_first_fourier_sum (hp : 0<p) (i : Fin 2) (eta : ℂ) (root : eta^N=1) :
    physicalFourierAverage x d p eta (b ⟨1,by omega⟩ i) =
    ((N:ℂ)⁻¹ * eta) • ∑ j : Fin p, (eta⁻¹^(j.val+1)-1) • b j.succ i := by
  have ne : eta≠0 := by intro h; simp [h] at root
  have last : eta⁻¹^p=eta := by
    apply mul_right_cancel₀ (pow_ne_zero p ne)
    rw [←mul_pow,inv_mul_cancel₀ ne,one_pow,←pow_succ',root]
  have recu (j : ℕ) : eta⁻¹^j-eta⁻¹^p = eta*(eta⁻¹^(j+1)-1) := by
    rw [last,pow_succ,mul_sub]
    have h : eta*(eta⁻¹^j*eta⁻¹)=eta⁻¹^j := by
      calc _ = (eta*eta⁻¹)*eta⁻¹^j := by ring
           _ = _ := by rw [mul_inv_cancel₀ ne,one_mul]
    rw [h,mul_one]
  simp only [physicalFourierAverage,LinearMap.smul_apply,LinearMap.sum_apply]
  rw [Finset.sum_range_succ,actual_first_membrane_last_orbit x d p hp i]
  have sum : (∑ r ∈ Finset.range p,(eta⁻¹^r) • (D^r) (b ⟨1,by omega⟩ i)) =
    ∑ j : Fin p,(eta⁻¹^j.val) • b j.succ i := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun z : H=>eta⁻¹^j.val • z) (actual_first_membrane_orbit x d p hp i j.val j.isLt)
  rw [sum,smul_neg,Finset.smul_sum,←sub_eq_add_neg,←Finset.sum_sub_distrib]
  simp_rw [←sub_smul,recu,mul_smul]
  rw [←Finset.smul_sum,smul_smul]

theorem actual_eigen_class_single_expansion (eta : ℂ) (i : Fin 2) :
    actualCapEigenClass x d p eta (Pi.single i 1) =
      ∑ j : Fin p,(eta⁻¹^(j.val+1)-1) • b j.succ i := by
  classical
  rw [actualCapEigenClass_physical_expansion,Fin.sum_univ_succ]
  simp only [capEigenvector,Fin.val_zero,pow_zero,sub_self,zero_smul,Pi.zero_apply,Finset.sum_const_zero,zero_add,Fin.val_succ,actualAdjacentMembrane]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.smul_apply,Pi.single_apply,smul_eq_mul]

theorem actual_first_fourier_class (hp : 0<p) (i : Fin 2) (eta : ℂ) (root : eta^N=1) :
    physicalFourierAverage x d p eta (b ⟨1,by omega⟩ i) =
      ((N:ℂ)⁻¹ * eta) • actualCapEigenClass x d p eta (Pi.single i 1) := by
  rw [actual_first_fourier_sum x d p hp i eta root,actual_eigen_class_single_expansion]

#print axioms actual_first_fourier_sum
#print axioms actual_eigen_class_single_expansion
#print axioms actual_first_fourier_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02

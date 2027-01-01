import ActualEigenLinear
noncomputable section
set_option autoImplicit false
set_option warningAsError true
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

def actualEigenPreimage (eta : ℂ) (z : H) : CapVector :=
  ∑ j : Fin p,∑ i : Fin 2,
    ((actualComplexAdjacentCoordinates x d p z).val j.succ i * ((N:ℂ)⁻¹*eta^(j.val+1))) • Pi.single i 1

theorem actual_eigen_preimage_formula (eta : ℂ) (z : H) (i : Fin 2) :
    actualEigenPreimage x d p eta z i =
      (N:ℂ)⁻¹ * ∑ j : Fin p, (actualComplexAdjacentCoordinates x d p z).val j.succ i * eta^(j.val+1) := by
  classical
  simp only [actualEigenPreimage,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_fourier_in_eigen_class_range (hp : 0<p) (eta : ℂ) (root : eta^N=1) (z : H) :
    actualCapEigenClass x d p eta (actualEigenPreimage x d p eta z) =
      physicalFourierAverage x d p eta z := by
  have exp := actual_projected_named_expansion x d p eta z
  rw [Fin.sum_univ_succ] at exp
  have zero (i : Fin 2) : (actualComplexAdjacentCoordinates x d p z).val (0:Fin N) i=0 :=
    congrFun (actualComplexAdjacentCoordinates x d p z).property i
  simp only [zero,zero_smul,Finset.sum_const_zero,zero_add] at exp
  rw [exp]
  change actualEigenLinear x d p eta (actualEigenPreimage x d p eta z) = _
  simp only [actualEigenPreimage,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_named_fourier_class x d p hp j i eta root,smul_smul]
  rfl

theorem actual_eigen_class_surjective (hp : 0<p) (eta : ℂ) (root : eta^N=1) (z : H)
    (he : D z=eta • z) :
    actualCapEigenClass x d p eta (actualEigenPreimage x d p eta z) = z := by
  rw [actual_fourier_in_eigen_class_range x d p hp eta root]
  have ne : eta≠0 := by intro h; simp [h] at root
  exact physicalFourierAverage_fixes_eigen x d p eta ne z he

theorem actual_eigen_linear_range (hp : 0<p) (eta : ℂ) (root : eta^N=1) :
    LinearMap.range (actualEigenLinear x d p eta) = LinearMap.ker (D - eta • LinearMap.id) := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    change D (actualCapEigenClass x d p eta v) - eta • actualCapEigenClass x d p eta v = 0
    exact sub_eq_zero.mpr (actual_all_root_eigen x d p eta root v)
  · intro h
    change D z - eta • z = 0 at h
    exact ⟨actualEigenPreimage x d p eta z,actual_eigen_class_surjective x d p hp eta root z (sub_eq_zero.mp h)⟩
#print axioms actualEigenPreimage
#print axioms actual_eigen_preimage_formula
#print axioms actual_fourier_in_eigen_class_range
#print axioms actual_eigen_class_surjective
#print axioms actual_eigen_linear_range
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02

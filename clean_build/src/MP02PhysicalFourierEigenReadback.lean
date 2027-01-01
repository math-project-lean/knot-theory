import MP02PhysicalFourierNaturality
import ActualAllRootEigen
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
local notation "H" => currentH2CObject (CapFilledCarrier x d (p+1))

theorem actual_deck_power_on_eigen (eta : ℂ) (z : H)
    (he : positiveDeckHom x d p z = eta • z) (r : ℕ) :
    ((positiveDeckHom x d p)^r) z = eta^r • z := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [pow_succ',Module.End.mul_apply,ih,map_smul,he,smul_smul]
    rw [mul_comm]

theorem physicalFourierAverage_fixes_eigen (eta : ℂ) (hne : eta ≠ 0) (z : H)
    (he : positiveDeckHom x d p z = eta • z) :
    physicalFourierAverage x d p eta z = z := by
  simp only [physicalFourierAverage,LinearMap.smul_apply,LinearMap.sum_apply,
    actual_deck_power_on_eigen x d p eta z he,smul_smul]
  have hr (r : ℕ) : (eta⁻¹ ^ r) * eta^r = 1 := by
    rw [←mul_pow,inv_mul_cancel₀ hne,one_pow]
  simp only [hr]
  rw [←Finset.sum_smul]
  have hs : (∑ _r ∈ Finset.range (p+1), (1:ℂ)) = (p+1:ℂ) := by simp
  rw [hs,smul_smul]
  have hn : (p+1:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_succ p).ne'
  rw [inv_mul_cancel₀ hn,one_smul]

theorem actual_fourier_fixes_root_class (eta : ℂ) (root : eta^(p+1)=1) (v : CapVector) :
    physicalFourierAverage x d p eta (actualCapEigenClass x d p eta v) =
      actualCapEigenClass x d p eta v := by
  have he : eta ≠ 0 := by
    intro h
    rw [h,zero_pow (Nat.zero_lt_succ p).ne'] at root
    exact zero_ne_one root
  exact physicalFourierAverage_fixes_eigen x d p eta he _
    (actual_all_root_eigen x d p eta root v)

theorem actual_preimage_average_fixes_root_class (eta : ℂ) (root : eta^(p+1)=1) (v : CapVector) :
    preimageFourierAverage x d p eta
      ((filledH2CoefficientExtension x d (p+1)).inv (actualCapEigenClass x d p eta v)) =
    (filledH2CoefficientExtension x d (p+1)).inv (actualCapEigenClass x d p eta v) := by
  rw [←actual_preimage_fourier_commutes,actual_fourier_fixes_root_class x d p eta root v]

#print axioms physicalFourierAverage_fixes_eigen
#print axioms actual_fourier_fixes_root_class
#print axioms actual_preimage_average_fixes_root_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02

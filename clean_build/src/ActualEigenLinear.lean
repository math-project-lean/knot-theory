import ActualFirstMembraneFourier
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
local notation "b" => fun (j : Fin N) (i : Fin 2) => currentFilledComplexMembrane x d N (Nat.zero_lt_succ p) j i

def actualEigenLinear (eta : ℂ) : CapVector →ₗ[ℂ] H where
  toFun := actualCapEigenClass x d p eta
  map_add' v w := by
    apply (actualComplexAdjacentCoordinates x d p).injective
    apply Subtype.ext
    simp only [map_add,Submodule.coe_add,actualCapEigenClass_coordinates]
    funext j i
    change (eta⁻¹^j.val-1)*(v i+w i) = (eta⁻¹^j.val-1)*v i+(eta⁻¹^j.val-1)*w i
    ring
  map_smul' c v := by
    apply (actualComplexAdjacentCoordinates x d p).injective
    apply Subtype.ext
    simp only [map_smul,Submodule.coe_smul,actualCapEigenClass_coordinates]
    funext j i
    change (eta⁻¹^j.val-1)*(c*v i) = c*((eta⁻¹^j.val-1)*v i)
    ring

theorem physicalFourierAverage_commutes_power (eta : ℂ) (r : ℕ) (z : H) :
    physicalFourierAverage x d p eta ((D^r) z) =
      (D^r) (physicalFourierAverage x d p eta z) := by
  simp only [physicalFourierAverage,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [←Module.End.mul_apply,←Module.End.mul_apply,←pow_add,←pow_add]
  exact congrArg (fun t : ℕ=>(D^t) z) (Nat.add_comm k r)

theorem actual_named_fourier_class (hp : 0<p) (j : Fin p) (i : Fin 2) (eta : ℂ) (root : eta^N=1) :
    physicalFourierAverage x d p eta (b j.succ i) =
      ((N:ℂ)⁻¹*eta^(j.val+1)) • actualCapEigenClass x d p eta (Pi.single i 1) := by
  have orb := actual_first_membrane_orbit x d p hp i j.val j.isLt
  have hj : (⟨j.val+1,by omega⟩ : Fin N) = j.succ := rfl
  rw [hj] at orb
  rw [←orb,physicalFourierAverage_commutes_power,actual_first_fourier_class x d p hp i eta root,map_smul]
  rw [actual_deck_power_on_eigen x d p eta _ (actual_all_root_eigen x d p eta root _) j.val,smul_smul]
  congr 1
  rw [pow_succ]
  ring
#print axioms actualEigenLinear
#print axioms physicalFourierAverage_commutes_power
#print axioms actual_named_fourier_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02

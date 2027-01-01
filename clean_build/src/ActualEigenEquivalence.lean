import ActualEigenSurjectivity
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

theorem actual_eigen_class_injective (hp : 0<p) (eta : ℂ) (h : eta ≠ 1) :
    Function.Injective (actualEigenLinear x d p eta) := by
  intro v w he
  have eq := congrArg (fun z : H => (actualComplexAdjacentCoordinates x d p z).val) he
  change (actualComplexAdjacentCoordinates x d p (actualCapEigenClass x d p eta v)).val =
      (actualComplexAdjacentCoordinates x d p (actualCapEigenClass x d p eta w)).val at eq
  rw [actualCapEigenClass_coordinates,actualCapEigenClass_coordinates] at eq
  funext i
  have hv := congrFun (congrFun eq (⟨1,by omega⟩ : Fin N)) i
  change (eta⁻¹^1-1)*v i=(eta⁻¹^1-1)*w i at hv
  rw [pow_one] at hv
  have ne : eta⁻¹-1≠0 := sub_ne_zero.mpr (fun e => h (inv_eq_one.mp e))
  exact mul_left_cancel₀ ne hv

def actualEigenKernelMap (eta : ℂ) (root : eta^N=1) :
    CapVector →ₗ[ℂ] LinearMap.ker (D - eta • LinearMap.id) :=
  (actualEigenLinear x d p eta).codRestrict _ (fun v => by
    change D (actualCapEigenClass x d p eta v)-eta • actualCapEigenClass x d p eta v=0
    exact sub_eq_zero.mpr (actual_all_root_eigen x d p eta root v))

def actualEigenKernelEquiv (hp : 0<p) (eta : ℂ) (root : eta^N=1) (hne : eta≠1) :
    CapVector ≃ₗ[ℂ] LinearMap.ker (D - eta • LinearMap.id) :=
  LinearEquiv.ofBijective (actualEigenKernelMap x d p eta root) ⟨by
    intro v w he
    exact actual_eigen_class_injective x d p hp eta hne (congrArg Subtype.val he),
    by
      intro z
      refine ⟨actualEigenPreimage x d p eta z.val,?_⟩
      apply Subtype.ext
      have h := z.property
      change D z.val-eta • z.val=0 at h
      exact actual_eigen_class_surjective x d p hp eta root z.val (sub_eq_zero.mp h)⟩

theorem actualEigenKernelEquiv_value (hp : 0<p) (eta : ℂ) (root : eta^N=1) (hne : eta≠1) (v : CapVector) :
    (actualEigenKernelEquiv x d p hp eta root hne v).val = actualCapEigenClass x d p eta v := rfl

#print axioms actual_eigen_class_injective
#print axioms actualEigenKernelMap
#print axioms actualEigenKernelEquiv
#print axioms actualEigenKernelEquiv_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02

import MP01ReelaboratedOriginalExpansions
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open CategoryTheory
open scoped TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Port
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier CurrentCoefficients SC20Actual DG08 DG08.NativeCut MP01Physical SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "F" => CapFilledCarrier x d (p+1)
local notation "K" => LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ))
local notation "N" => p+1
local notation "hn" => Nat.zero_lt_succ p
local notation "B" => nativeAdjacentBasis x d p
local notation "H" => currentH2CObject F
local notation "T" => physicalTensorBalanced x d p

theorem actualComplexAdjacentCoordinates_eq_native_iso :
    actualComplexAdjacentCoordinates x d p = nativeRelEquiv x d p := by
  ext z k i
  exact congrFun (congrFun (actualComplexAdjacentCoordinates_physical x d p z) k) i

/-- The independently computed geometric weighted sum is consumed on the
same filled cap, and has the old prescribed coordinates. -/
def originalWeightedMembraneSum (eta : ℂ) (v : CapVector) : H :=
  ∑ j : Fin N, ∑ i : Fin 2, ((eta⁻¹ ^ j.val - 1) * v i) •
    currentFilledComplexMembrane x d N hn j i

theorem weighted_geometric_sum_coordinates (eta : ℂ) (v : CapVector) :
    (actualComplexAdjacentCoordinates x d p (originalWeightedMembraneSum x d p eta v)).val =
      fun j i => (eta⁻¹ ^ j.val - 1) * v i := by
  have e : actualCapEigenClass x d p eta v = originalWeightedMembraneSum x d p eta v :=
    actualCapEigenClass_physical_expansion x d p eta v
  rw [←e]
  exact actualCapEigenClass_coordinates x d p eta v

theorem weighted_geometric_sum_injective (hp : 0<p) (eta : ℂ) (h : eta ≠ 1) :
    Function.Injective (originalWeightedMembraneSum x d p eta) := by
  intro v w he
  let j : Fin N := ⟨1,by omega⟩
  have r := congrArg (fun z => (actualComplexAdjacentCoordinates x d p z).val) he
  rw [weighted_geometric_sum_coordinates,weighted_geometric_sum_coordinates] at r
  have k : eta⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (fun e => h (inv_eq_one.mp e))
  funext i
  have t := congrFun (congrFun r j) i
  change (eta⁻¹ ^ 1 - 1) * v i = (eta⁻¹ ^ 1 - 1) * w i at t
  rw [pow_one] at t
  exact mul_left_cancel₀ k t
#print axioms actualComplexAdjacentCoordinates_eq_native_iso
#print axioms weighted_geometric_sum_coordinates
#print axioms weighted_geometric_sum_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Port

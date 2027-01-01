import MP01OriginalComplexSheetBasis
import MP01OriginalNamedComplexAdjacent
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Physical
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier CurrentCoefficients SC20Actual DG08 DG08.NativeCut
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "F" => CapFilledCarrier x d (p+1)
local notation "K" => LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ))
local notation "B" => orderedPhysicalQBasis x d p
local notation "T" => physicalTensorBalanced x d p
private def adjacentQ (j : Fin (p+1)) (i : Fin 2) : K :=
  ⟨_,physicalAdjacentBandArray_balanced x d p j i⟩

private def anchoredQ (j : Fin (p+1)) (i : Fin 2) : K :=
  (physicalSheetKernelCoordinates x d p (Fin 2 → ℚ)).symm
    (fun k => if k.succ = j then Pi.single i 1 else 0)
private theorem anchored_zero (i : Fin 2) : anchoredQ x d p 0 i = 0 := by
  apply (physicalSheetKernelCoordinates x d p (Fin 2 → ℚ)).injective
  simp [anchoredQ]; rfl
private theorem adj_diff (j : Fin (p+1)) (i : Fin 2) :
    adjacentQ x d p j i = anchoredQ x d p j i - anchoredQ x d p (currentPreviousSheet (p+1) j) i := by
  apply (physicalSheetKernelCoordinates x d p (Fin 2 → ℚ)).injective
  rw [map_sub]
  simp only [anchoredQ,LinearEquiv.apply_symm_apply]
  funext k
  change (physicalUnitBand x d p j i _ - physicalUnitBand x d p (currentPreviousSheet (p+1) j) i _) = _
  simp only [physicalUnitBand,Equiv.symm_apply_apply,Pi.sub_apply]
private theorem basis_is_anchor (j : Fin p) (i : Fin 2) :
    B (j,i) = anchoredQ x d p j.succ i := by
  apply (physicalSheetKernelCoordinates x d p (Fin 2 → ℚ)).injective
  rw [anchoredQ,LinearEquiv.apply_symm_apply]
  ext k l
  simp only [orderedPhysicalQBasis, Module.Basis.map_apply, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  change ((Pi.basisFun ℚ (Fin p × Fin 2)) (j,i)) (k,l) = _
  by_cases hj : k = j <;> by_cases hi : l = i <;> simp [Pi.basisFun_apply,hj,hi]
private abbrev namedSpan : Submodule ℂ (currentH2CObject F) :=
  Submodule.span ℂ (Set.range fun ji : Fin (p+1) × Fin 2 => currentFilledComplexMembrane x d (p+1) (Nat.zero_lt_succ p) ji.1 ji.2)
private theorem anchor_mem (j : Fin (p+1)) (i : Fin 2) :
    (T).hom ((1:ℂ) ⊗ₜ[ℚ] anchoredQ x d p j i) ∈ namedSpan x d p := by
  induction j using Fin.induction with
  | zero => simp [anchored_zero]
  | succ j ih =>
    have e : anchoredQ x d p j.succ i = adjacentQ x d p j.succ i + anchoredQ x d p j.castSucc i := by
      rw [adj_diff]
      have h : currentPreviousSheet (p+1) j.succ = j.castSucc := Fin.ext (by simp [currentPreviousSheet])
      rw [h,sub_add_cancel]
    rw [e,TensorProduct.tmul_add,map_add]
    apply Submodule.add_mem _ _ ih
    change (T).hom ((1:ℂ) ⊗ₜ[ℚ] (⟨_,_⟩ : K)) ∈ _
    rw [complexAdjacentBand_isNamedMembrane]
    exact Submodule.subset_span ⟨(j.succ,i),rfl⟩
theorem physicalNamedAdjacent_span_complex :
    Submodule.span ℂ (Set.range fun ji : Fin (p+1) × Fin 2 => currentFilledComplexMembrane x d (p+1)
      (Nat.zero_lt_succ p) ji.1 ji.2) = ⊤ := by
  apply top_unique
  intro z _
  rw [←orderedPhysicalCBasis_expand x d p z]
  apply Submodule.sum_mem
  intro ji _
  apply Submodule.smul_mem
  rw [basis_is_anchor]
  exact anchor_mem x d p _ _
#check basisOfTopLeSpanOfCardEqFinrank
#check coe_basisOfTopLeSpanOfCardEqFinrank
#check Module.Finite.of_basis
#print axioms physicalNamedAdjacent_span_complex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Physical

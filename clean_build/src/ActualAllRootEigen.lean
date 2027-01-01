import RootCoefficients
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
open CurrentCoefficients SC20Actual MP01Physical DG08 DG08.NativeCut MP01Port MP01Port.SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
theorem actual_positive_membrane_weighted_eigen (q : ℕ) (eta : ℂ)
    (root : eta^(q+2)=1) (i : Fin 2) :
    (complexH 2).map (TopCat.ofHom (capFilledPositiveDeckMap x d (q+2) (by omega)))
      (∑ j : Fin (q+1),(eta⁻¹^(j.val+1)-1) •
        currentFilledComplexMembrane x d (q+2) (by omega) j.succ i) =
    eta • ∑ j : Fin (q+1),(eta⁻¹^(j.val+1)-1) •
        currentFilledComplexMembrane x d (q+2) (by omega) j.succ i := by
  let T := ((complexH 2).map (TopCat.ofHom (capFilledPositiveDeckMap x d (q+2) (by omega)))).hom
  let b := fun j : Fin (q+1) => currentFilledComplexMembrane x d (q+2) (by omega) j.succ i
  apply WeightedShift.finite_shift q T b (fun j=>eta⁻¹^j-1) eta
  · intro j
    have h := actual_adjacent_deck_nonlast x d (q+1) j.castSucc.succ (by simp) (by have := j.isLt; simp only [Fin.val_succ,Fin.val_castSucc]; omega) i
    have eq : j.castSucc.succ + 1 = j.succ.succ := by
      apply Fin.ext
      rw [Fin.val_add]
      have h1 : (1:Fin (q+2)).val=1 := by
        change 1 % (q+2)=1
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1,Nat.mod_eq_of_lt (by simp only [Fin.val_succ,Fin.val_castSucc]; have := j.isLt;omega)]
      rfl
    simpa only [eq] using h
  · exact actual_adjacent_deck_last x d (q+1) (by omega) i
  · simpa only [pow_one] using WeightedShift.root_coefficient_first (q+1) eta root
  · intro j
    exact WeightedShift.root_coefficient_next (q+1) j.val eta root

theorem actual_all_root_eigen (p : ℕ) (eta : ℂ) (root : eta^(p+1)=1) (v : CapVector) :
    (complexH 2).map (TopCat.ofHom (capFilledPositiveDeckMap x d (p+1) (Nat.zero_lt_succ p)))
      (actualCapEigenClass x d p eta v) =
      eta • actualCapEigenClass x d p eta v := by
  cases p with
  | zero =>
    rw [actualCapEigenClass_physical_expansion]
    simp [capEigenvector,Fin.sum_univ_one]
  | succ q =>
    have exp : actualCapEigenClass x d (q+1) eta v =
      ∑ i : Fin 2,v i • ∑ j : Fin (q+1),(eta⁻¹^(j.val+1)-1) •
        currentFilledComplexMembrane x d (q+2) (by omega) j.succ i := by
      rw [actualCapEigenClass_physical_expansion,Fin.sum_univ_succ]
      simp only [capEigenvector,Fin.val_zero,pow_zero,sub_self,zero_smul,Pi.zero_apply,Finset.sum_const_zero,zero_add,Fin.val_succ,Pi.smul_apply,smul_eq_mul,actualAdjacentMembrane,zero_mul,zero_smul,Finset.sum_const_zero,zero_add]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul,mul_comm]
    rw [exp]
    rw [map_sum]
    simp only [map_smul]
    rw [Finset.smul_sum]
    simp only [actual_positive_membrane_weighted_eigen x d q eta root]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _
#print axioms actual_positive_membrane_weighted_eigen
#print axioms actual_all_root_eigen
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02

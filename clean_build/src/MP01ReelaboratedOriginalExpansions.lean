import MP01OriginalCoordinateReadback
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
abbrev actualAdjacentMembrane (j : Fin N) (i : Fin 2) : H := currentFilledComplexMembrane x d N hn j i
theorem actualAdjacentMembrane_coordinates (j : Fin N) (hj : 0<j.val) (i : Fin 2) :
    (actualComplexAdjacentCoordinates x d p (actualAdjacentMembrane x d p j i)).val = adjacentUnit j (Pi.single i 1) := by
  refine Fin.cases (motive := fun j => 0<j.val →
    (actualComplexAdjacentCoordinates x d p (actualAdjacentMembrane x d p j i)).val = adjacentUnit j (Pi.single i 1))
    (by simp) (fun k _ => ?_) j hj
  have he : (B) (k,i) = actualAdjacentMembrane x d p k.succ i := nativeAdjacentBasis_value x d p (k,i)
  rw [←he,actualComplexAdjacentCoordinates_physical]
  exact nativeRelEquiv_named_succ x d p (k,i)
def capEigenvector (eta : ℂ) (v : CapVector) (j : ℕ) : CapVector := (eta⁻¹ ^ j - 1) • v
theorem capEigenvector_zero (eta : ℂ) (v : CapVector) : capEigenvector eta v 0 = 0 := by simp [capEigenvector]
def actualCapEigenClass (eta : ℂ) (v : CapVector) : H :=
  (actualComplexAdjacentCoordinates x d p).symm
    ⟨fun j=>capEigenvector eta v j.val,capEigenvector_zero eta v⟩

theorem actualCapEigenClass_coordinates (eta : ℂ) (v : CapVector) :
    (actualComplexAdjacentCoordinates x d p (actualCapEigenClass x d p eta v)).val=
      fun j=>capEigenvector eta v j.val :=
  congrArg Subtype.val ((actualComplexAdjacentCoordinates x d p).apply_symm_apply _)

theorem adjacentUnit_expansion {n : ℕ} (u : Fin n→CapVector) :
    (∑ j:Fin n,∑ i:Fin 2,(u j i) • adjacentUnit j (Pi.single i 1))=u := by
  classical
  have hin (v : CapVector) : (∑ i:Fin 2,(v i) • Pi.single i 1)=v := by
    funext l
    fin_cases l <;> simp [Fin.sum_univ_two,Pi.smul_apply]
  funext k
  rw [Finset.sum_apply]
  calc
    (∑ j:Fin n,(∑ i:Fin 2,(u j i) • adjacentUnit j (Pi.single i 1)) k)=
        ∑ j:Fin n,if k=j then u j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_apply]
      by_cases he : k=j
      · simp only [Pi.smul_apply,adjacentUnit,he,ite_true]
        exact hin (u j)
      · simp [Pi.smul_apply,adjacentUnit,he]
    _ = u k := by simp

theorem actualCap_adjacent_expansion (z : H) :
    (∑ j:Fin N,∑ i:Fin 2,
      ((actualComplexAdjacentCoordinates x d p z).val j i) •
        actualAdjacentMembrane x d p j i)=z := by
  let U:=actualComplexAdjacentCoordinates x d p
  let L : H→ₗ[ℂ](Fin N→CapVector) :=
    (relativeCoordinates N hn).subtype.comp U.toLinearMap
  have hmem (j : Fin N) (i : Fin 2) :
      ((U z).val j i) • L (actualAdjacentMembrane x d p j i)=
        ((U z).val j i) • adjacentUnit j (Pi.single i 1) := by
    by_cases hj : 0<j.val
    · exact congrArg (fun a:Fin N→CapVector=>((U z).val j i) • a)
        (actualAdjacentMembrane_coordinates x d p j hj i)
    · have he : j=⟨0,hn⟩ := by
        apply Fin.ext
        change j.val=0
        omega
      subst j
      have hz : (U z).val ⟨0,hn⟩ i=0 := congrFun (U z).property i
      rw [hz,zero_smul,zero_smul]
  apply U.injective
  apply Subtype.ext
  change L (∑ j:Fin N,∑ i:Fin 2,((U z).val j i) • actualAdjacentMembrane x d p j i)=L z
  simp only [map_sum,map_smul]
  calc
    (∑ j:Fin N,∑ i:Fin 2,((U z).val j i) • L (actualAdjacentMembrane x d p j i))=
        ∑ j:Fin N,∑ i:Fin 2,((U z).val j i) • adjacentUnit j (Pi.single i 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      exact hmem j i
    _ = (U z).val := adjacentUnit_expansion _
    _ = L z := rfl

theorem actualCapEigenClass_physical_expansion (eta : ℂ) (v : CapVector) :
    actualCapEigenClass x d p eta v=
      ∑ j:Fin N,∑ i:Fin 2,(capEigenvector eta v j.val i) • actualAdjacentMembrane x d p j i := by
  have h:=actualCap_adjacent_expansion x d p (actualCapEigenClass x d p eta v)
  rw [actualCapEigenClass_coordinates] at h
  exact h.symm

#print axioms actualCap_adjacent_expansion
#print axioms actualCapEigenClass_physical_expansion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Port

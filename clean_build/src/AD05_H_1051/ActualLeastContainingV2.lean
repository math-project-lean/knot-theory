import AD05_H_1051.ActualOriginalJointV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y) (q : ℕ)
/-- The minimum is taken over indices containing the WHOLE actual simplex.
No finite-cover hypothesis is added; the auxiliary well-order is sufficient. -/
theorem actual_least_containing_exists
 (s : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌)) :
 ∃ i, (∀ z, (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋q⦌) s.val) z ∈ U i) ∧
   ∀ j, (∀ z, (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋q⦌) s.val) z ∈ U j) → i ≤ j := by
 let S : Set ι := {i | ∀ z, (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋q⦌) s.val) z ∈ U i}
 have hs : S.Nonempty := actual_small_simplex_label K U q s
 obtain ⟨i,hi,hmin⟩ := wellFounded_lt.has_min S hs
 exact ⟨i,hi,fun j hj => le_of_not_gt (hmin j hj)⟩

def actualLeastIndex (s : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌)) : ι :=
 (actual_least_containing_exists K U q s).choose

theorem actualLeastIndex_mem (s : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌)) :
 ∀ z, (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋q⦌) s.val) z ∈ U (actualLeastIndex K U q s) :=
 (actual_least_containing_exists K U q s).choose_spec.1

theorem actualLeastIndex_le (s : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌))
 (j : ι) (hj : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋q⦌) s.val) z ∈ U j) :
 actualLeastIndex K U q s ≤ j := (actual_least_containing_exists K U q s).choose_spec.2 j hj

def actualLeastPieceSimplex (s : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌)) :
 (supported K (U (actualLeastIndex K U q s))).toSSet.obj (Opposite.op ⦋q⦌) :=
 ⟨s.val,⟨s.property.1,actualLeastIndex_mem K U q s⟩⟩

theorem actualLeastPiece_original (s : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌)) :
 (actualLeastPieceSimplex K U q s).val = s.val := rfl

theorem actualLeastPiece_support (s : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌))
 (B : Set Y) (hB : ∀ z, (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋q⦌) s.val) z ∈ B) :
 ∀ z, (TopCat.toSSetObjEquiv (TopCat.of Y) (Opposite.op ⦋q⦌) (actualLeastPieceSimplex K U q s).val) z ∈ B := hB
#print axioms actual_least_containing_exists
#print axioms actualLeastIndex
#print axioms actualLeastIndex_mem
#print axioms actualLeastIndex_le
#print axioms actualLeastPieceSimplex
#print axioms actualLeastPiece_original
#print axioms actualLeastPiece_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051

import P040DG11RationalCup

/-! Finite ordinal identities for the literal four-term cup-one44 primitive. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 600000
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CupOne44

abbrev face48_01234 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩

abbrev face48_01235 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 3, 5], by decide⟩

abbrev face48_01237 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 3, 7], by decide⟩

abbrev face48_01238 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 3, 8], by decide⟩

abbrev face48_01245 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 4, 5], by decide⟩

abbrev face48_01248 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 4, 8], by decide⟩

abbrev face48_01267 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 6, 7], by decide⟩

abbrev face48_01268 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 6, 8], by decide⟩

abbrev face48_01278 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 7, 8], by decide⟩

abbrev face48_01345 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 3, 4, 5], by decide⟩

abbrev face48_01348 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 3, 4, 8], by decide⟩

abbrev face48_01378 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 3, 7, 8], by decide⟩

abbrev face48_01567 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 5, 6, 7], by decide⟩

abbrev face48_01568 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 5, 6, 8], by decide⟩

abbrev face48_01578 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 5, 7, 8], by decide⟩

abbrev face48_01678 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 6, 7, 8], by decide⟩

abbrev face48_02345 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 2, 3, 4, 5], by decide⟩

abbrev face48_02348 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 2, 3, 4, 8], by decide⟩

abbrev face48_02378 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 2, 3, 7, 8], by decide⟩

abbrev face48_02678 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 2, 6, 7, 8], by decide⟩

abbrev face48_04567 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 4, 5, 6, 7], by decide⟩

abbrev face48_04568 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 4, 5, 6, 8], by decide⟩

abbrev face48_04578 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 4, 5, 7, 8], by decide⟩

abbrev face48_04678 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 4, 6, 7, 8], by decide⟩

abbrev face48_05678 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 5, 6, 7, 8], by decide⟩

abbrev face48_12345 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5], by decide⟩

abbrev face48_12346 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![1, 2, 3, 4, 6], by decide⟩

abbrev face48_12348 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![1, 2, 3, 4, 8], by decide⟩

abbrev face48_12356 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![1, 2, 3, 5, 6], by decide⟩

abbrev face48_12378 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![1, 2, 3, 7, 8], by decide⟩

abbrev face48_12456 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![1, 2, 4, 5, 6], by decide⟩

abbrev face48_12678 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![1, 2, 6, 7, 8], by decide⟩

abbrev face48_13456 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![1, 3, 4, 5, 6], by decide⟩

abbrev face48_15678 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![1, 5, 6, 7, 8], by decide⟩

abbrev face48_23456 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6], by decide⟩

abbrev face48_23457 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![2, 3, 4, 5, 7], by decide⟩

abbrev face48_23467 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![2, 3, 4, 6, 7], by decide⟩

abbrev face48_23567 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![2, 3, 5, 6, 7], by decide⟩

abbrev face48_24567 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![2, 4, 5, 6, 7], by decide⟩

abbrev face48_34567 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![3, 4, 5, 6, 7], by decide⟩

abbrev face48_34568 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![3, 4, 5, 6, 8], by decide⟩

abbrev face48_34578 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![3, 4, 5, 7, 8], by decide⟩

abbrev face48_34678 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![3, 4, 6, 7, 8], by decide⟩

abbrev face48_35678 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![3, 5, 6, 7, 8], by decide⟩

abbrev face48_45678 : ⦋4⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![4, 5, 6, 7, 8], by decide⟩

abbrev left0 : ⦋4⦌ ⟶ ⦋7⦌ :=
  SimplexCategory.mkHom ⟨![0, 4, 5, 6, 7], by decide⟩

abbrev left1 : ⦋4⦌ ⟶ ⦋7⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 5, 6, 7], by decide⟩

abbrev left2 : ⦋4⦌ ⟶ ⦋7⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 6, 7], by decide⟩

abbrev left3 : ⦋4⦌ ⟶ ⦋7⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 3, 7], by decide⟩

def left (j : Fin 4) : ⦋4⦌ ⟶ ⦋7⦌ := ![left0, left1, left2, left3] j

abbrev right0 : ⦋4⦌ ⟶ ⦋7⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4], by decide⟩

abbrev right1 : ⦋4⦌ ⟶ ⦋7⦌ :=
  SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5], by decide⟩

abbrev right2 : ⦋4⦌ ⟶ ⦋7⦌ :=
  SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6], by decide⟩

abbrev right3 : ⦋4⦌ ⟶ ⦋7⦌ :=
  SimplexCategory.mkHom ⟨![3, 4, 5, 6, 7], by decide⟩

def right (j : Fin 4) : ⦋4⦌ ⟶ ⦋7⦌ := ![right0, right1, right2, right3] j

abbrev closureA0 : ⦋5⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 4, 5, 6, 7, 8], by decide⟩

abbrev closureA1 : ⦋5⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 5, 6, 7, 8], by decide⟩

abbrev closureA2 : ⦋5⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 6, 7, 8], by decide⟩

abbrev closureA3 : ⦋5⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 3, 7, 8], by decide⟩

abbrev closureA4 : ⦋5⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 8], by decide⟩

def closureA (j : Fin 5) : ⦋5⦌ ⟶ ⦋8⦌ := ![closureA0, closureA1, closureA2, closureA3, closureA4] j

abbrev closureB0 : ⦋5⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![0, 1, 2, 3, 4, 5], by decide⟩

abbrev closureB1 : ⦋5⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![1, 2, 3, 4, 5, 6], by decide⟩

abbrev closureB2 : ⦋5⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![2, 3, 4, 5, 6, 7], by decide⟩

abbrev closureB3 : ⦋5⦌ ⟶ ⦋8⦌ :=
  SimplexCategory.mkHom ⟨![3, 4, 5, 6, 7, 8], by decide⟩

def closureB (j : Fin 4) : ⦋5⦌ ⟶ ⦋8⦌ := ![closureB0, closureB1, closureB2, closureB3] j

def boundaryLeft (i : Fin 9) (j : Fin 4) : ⦋4⦌ ⟶ ⦋8⦌ :=
  ![![face48_15678, face48_12678, face48_12378, face48_12348], ![face48_05678, face48_02678, face48_02378, face48_02348], ![face48_05678, face48_01678, face48_01378, face48_01348], ![face48_05678, face48_01678, face48_01278, face48_01248], ![face48_05678, face48_01678, face48_01278, face48_01238], ![face48_04678, face48_01678, face48_01278, face48_01238], ![face48_04578, face48_01578, face48_01278, face48_01238], ![face48_04568, face48_01568, face48_01268, face48_01238], ![face48_04567, face48_01567, face48_01267, face48_01237]] i j

theorem boundaryLeft_eq (i : Fin 9) (j : Fin 4) :
    left j ≫ SimplexCategory.δ i = boundaryLeft i j := by
  fin_cases i <;> fin_cases j <;> apply SimplexCategory.Hom.ext <;> ext k <;> fin_cases k <;> rfl

def boundaryRight (i : Fin 9) (j : Fin 4) : ⦋4⦌ ⟶ ⦋8⦌ :=
  ![![face48_12345, face48_23456, face48_34567, face48_45678], ![face48_02345, face48_23456, face48_34567, face48_45678], ![face48_01345, face48_13456, face48_34567, face48_45678], ![face48_01245, face48_12456, face48_24567, face48_45678], ![face48_01235, face48_12356, face48_23567, face48_35678], ![face48_01234, face48_12346, face48_23467, face48_34678], ![face48_01234, face48_12345, face48_23457, face48_34578], ![face48_01234, face48_12345, face48_23456, face48_34568], ![face48_01234, face48_12345, face48_23456, face48_34567]] i j

theorem boundaryRight_eq (i : Fin 9) (j : Fin 4) :
    right j ≫ SimplexCategory.δ i = boundaryRight i j := by
  fin_cases i <;> fin_cases j <;> apply SimplexCategory.Hom.ext <;> ext k <;> fin_cases k <;> rfl

def closureAFace (i : Fin 5) (j : Fin 6) : ⦋4⦌ ⟶ ⦋8⦌ :=
  ![![face48_45678, face48_05678, face48_04678, face48_04578, face48_04568, face48_04567], ![face48_15678, face48_05678, face48_01678, face48_01578, face48_01568, face48_01567], ![face48_12678, face48_02678, face48_01678, face48_01278, face48_01268, face48_01267], ![face48_12378, face48_02378, face48_01378, face48_01278, face48_01238, face48_01237], ![face48_12348, face48_02348, face48_01348, face48_01248, face48_01238, face48_01234]] i j

theorem closureAFace_eq (i : Fin 5) (j : Fin 6) :
    SimplexCategory.δ j ≫ closureA i = closureAFace i j := by
  fin_cases i <;> fin_cases j <;> apply SimplexCategory.Hom.ext <;> ext k <;> fin_cases k <;> rfl

def closureBFace (i : Fin 4) (j : Fin 6) : ⦋4⦌ ⟶ ⦋8⦌ :=
  ![![face48_12345, face48_02345, face48_01345, face48_01245, face48_01235, face48_01234], ![face48_23456, face48_13456, face48_12456, face48_12356, face48_12346, face48_12345], ![face48_34567, face48_24567, face48_23567, face48_23467, face48_23457, face48_23456], ![face48_45678, face48_35678, face48_34678, face48_34578, face48_34568, face48_34567]] i j

theorem closureBFace_eq (i : Fin 4) (j : Fin 6) :
    SimplexCategory.δ j ≫ closureB i = closureBFace i j := by
  fin_cases i <;> fin_cases j <;> apply SimplexCategory.Hom.ext <;> ext k <;> fin_cases k <;> rfl

theorem front_eq : DG01.awFront 4 4 = face48_01234 := by
  apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl
theorem back_eq : DG01.awBack 4 4 = face48_45678 := by
  apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl

#print axioms boundaryLeft_eq
#print axioms closureAFace_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CupOne44

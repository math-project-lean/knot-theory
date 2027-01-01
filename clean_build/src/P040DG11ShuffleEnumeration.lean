import P040DG11NormalizedFaces
import TE03PureShuffleStaircase

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
open CategoryTheory
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 TE03.PureAW

def words44 : Fin 70 → Finset (Fin 8) :=
  ![{0,1,2,3},
    {0,1,2,4},
    {0,1,2,5},
    {0,1,2,6},
    {0,1,2,7},
    {0,1,3,4},
    {0,1,3,5},
    {0,1,3,6},
    {0,1,3,7},
    {0,1,4,5},
    {0,1,4,6},
    {0,1,4,7},
    {0,1,5,6},
    {0,1,5,7},
    {0,1,6,7},
    {0,2,3,4},
    {0,2,3,5},
    {0,2,3,6},
    {0,2,3,7},
    {0,2,4,5},
    {0,2,4,6},
    {0,2,4,7},
    {0,2,5,6},
    {0,2,5,7},
    {0,2,6,7},
    {0,3,4,5},
    {0,3,4,6},
    {0,3,4,7},
    {0,3,5,6},
    {0,3,5,7},
    {0,3,6,7},
    {0,4,5,6},
    {0,4,5,7},
    {0,4,6,7},
    {0,5,6,7},
    {1,2,3,4},
    {1,2,3,5},
    {1,2,3,6},
    {1,2,3,7},
    {1,2,4,5},
    {1,2,4,6},
    {1,2,4,7},
    {1,2,5,6},
    {1,2,5,7},
    {1,2,6,7},
    {1,3,4,5},
    {1,3,4,6},
    {1,3,4,7},
    {1,3,5,6},
    {1,3,5,7},
    {1,3,6,7},
    {1,4,5,6},
    {1,4,5,7},
    {1,4,6,7},
    {1,5,6,7},
    {2,3,4,5},
    {2,3,4,6},
    {2,3,4,7},
    {2,3,5,6},
    {2,3,5,7},
    {2,3,6,7},
    {2,4,5,6},
    {2,4,5,7},
    {2,4,6,7},
    {2,5,6,7},
    {3,4,5,6},
    {3,4,5,7},
    {3,4,6,7},
    {3,5,6,7},
    {4,5,6,7}]

theorem words44_card (i : Fin 70) : (words44 i).card = 4 := by
  fin_cases i <;> decide

def word44 (i : Fin 70) : ShuffleWord 4 4 := ⟨words44 i,words44_card i⟩

theorem word44_bijective : Function.Bijective word44 := by decide

def word44Equiv : Fin 70 ≃ ShuffleWord 4 4 := Equiv.ofBijective word44 word44_bijective

def words22 : Fin 6 → Finset (Fin 4) :=
  ![{0,1},
    {0,2},
    {0,3},
    {1,2},
    {1,3},
    {2,3}]

theorem words22_card (i : Fin 6) : (words22 i).card = 2 := by
  fin_cases i <;> decide

def word22 (i : Fin 6) : ShuffleWord 2 2 := ⟨words22 i,words22_card i⟩

theorem word22_bijective : Function.Bijective word22 := by decide

def word22Equiv : Fin 6 ≃ ShuffleWord 2 2 := Equiv.ofBijective word22 word22_bijective

def surviving44 (j : Fin 6) : Fin 70 := ⟨9+j.val,by omega⟩

def repeatedOrdinal {n : ℕ} (f : ⦋2⦌ ⟶ ⦋n⦌) : Prop :=
  f.toOrderHom 0 = f.toOrderHom 1 ∨ f.toOrderHom 1 = f.toOrderHom 2

instance {n : ℕ} (f : ⦋2⦌ ⟶ ⦋n⦌) : Decidable (repeatedOrdinal f) := inferInstanceAs (Decidable (_ ∨ _))

theorem word44_non_survivor_repeated (i : Fin 70) (outside : ¬(9 ≤ i.val ∧ i.val < 15)) :
    repeatedOrdinal (DG01.awFront 2 2 ≫ DG01.awFront 4 4 ≫ shuffleLeft (word44 i)) ∨
    repeatedOrdinal (DG01.awBack 2 2 ≫ DG01.awFront 4 4 ≫ shuffleRight (word44 i)) := by
  revert outside
  fin_cases i <;> decide

theorem surviving44_front_left (j : Fin 6) :
    DG01.awFront 2 2 ≫ DG01.awFront 4 4 ≫ shuffleLeft (word44 (surviving44 j)) = DG01.awFront 2 2 := by
  apply SimplexCategory.Hom.ext
  ext k
  fin_cases j <;> fin_cases k <;> rfl

theorem surviving44_front_right (j : Fin 6) :
    DG01.awBack 2 2 ≫ DG01.awFront 4 4 ≫ shuffleRight (word44 (surviving44 j)) = DG01.awFront 2 2 := by
  apply SimplexCategory.Hom.ext
  ext k
  fin_cases j <;> fin_cases k <;> rfl

theorem surviving44_back_left (j : Fin 6) :
    DG01.awBack 4 4 ≫ shuffleLeft (word44 (surviving44 j)) =
      shuffleLeft (word22 j) ≫ DG01.awBack 2 2 := by
  apply SimplexCategory.Hom.ext
  ext k
  fin_cases j <;> fin_cases k <;> rfl

theorem surviving44_back_right (j : Fin 6) :
    DG01.awBack 4 4 ≫ shuffleRight (word44 (surviving44 j)) =
      shuffleRight (word22 j) ≫ DG01.awBack 2 2 := by
  apply SimplexCategory.Hom.ext
  ext k
  fin_cases j <;> fin_cases k <;> rfl

/-- Four swaps place the two front normal blocks in source order. -/
theorem surviving44_sign (j : Fin 6) :
    shuffleSign (word44 (surviving44 j)) = shuffleSign (word22 j) := by
  fin_cases j <;> decide

theorem surviving44_injective : Function.Injective surviving44 := by
  intro a b h
  apply Fin.ext
  have hh := congrArg Fin.val h
  simpa only [surviving44,Nat.add_left_cancel_iff] using hh

theorem mem_surviving44_image (i : Fin 70) :
    i ∈ Finset.univ.image surviving44 ↔ 9 ≤ i.val ∧ i.val < 15 := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    have hj := j.isLt
    dsimp [surviving44]
    omega
  · rintro ⟨lo,hi⟩
    refine Finset.mem_image.mpr ⟨⟨i.val-9,by omega⟩,Finset.mem_univ _,?_⟩
    apply Fin.ext
    dsimp [surviving44]
    omega

theorem sum70_surviving_six {V : Type*} [AddCommMonoid V] (f : Fin 70 → V)
    (vanish : ∀ i, ¬(9 ≤ i.val ∧ i.val < 15) → f i = 0) :
    ∑ i : Fin 70, f i = ∑ j : Fin 6, f (surviving44 j) := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.image surviving44, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact vanish i (fun h => hi ((mem_surviving44_image i).mpr h))
    _ = _ := Finset.sum_image (fun a _ b _ h => surviving44_injective h)

#print axioms word44_bijective
#print axioms surviving44_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11

import TE03PureShuffleStaircase
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

def original22Positions (i : Fin 6) : Finset (Fin 4) :=
  ![{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}] i

def original22Word (i : Fin 6) : ShuffleWord 2 2 :=
  ⟨original22Positions i, by fin_cases i <;> decide⟩

theorem original22Word_injective : Function.Injective original22Word := by
  intro i j h
  have h' := congrArg Subtype.val h
  revert h'
  revert h
  fin_cases i <;> fin_cases j <;> decide

theorem original22Word_bijective : Function.Bijective original22Word := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  exact ⟨original22Word_injective, by decide⟩

def original22WordEquiv : Fin 6 ≃ ShuffleWord 2 2 :=
  Equiv.ofBijective original22Word original22Word_bijective

def original22InversionCount (i : Fin 6) : ℕ := ![0,1,2,2,3,4] i

def original22Coefficient (i : Fin 6) : ℤ := ![1,-1,1,1,-1,1] i

theorem original22_shuffleInversions (i : Fin 6) :
    shuffleInversions (original22Word i) = original22InversionCount i := by
  fin_cases i <;> decide

theorem original22_shuffleSign (i : Fin 6) :
    shuffleSign (original22Word i) = original22Coefficient i := by
  fin_cases i <;> decide

theorem original22_exact_signed_sum (X Y : TopCat.{0})
    (a : originalSimplex X 2) (b : originalSimplex Y 2) :
    shuffleAtUnits X Y a b = ∑ i : Fin 6, original22Coefficient i •
      originalUnit (actualProduct X Y) (shuffleSimplex X Y a b (original22Word i)) := by
  unfold shuffleAtUnits
  rw [← Equiv.sum_comp original22WordEquiv]
  apply Finset.sum_congr rfl
  intro i _
  change shuffleSign (original22Word i) • _ = original22Coefficient i • _
  rw [original22_shuffleSign]
  rfl

#print axioms original22Word_bijective
#print axioms original22_shuffleInversions
#print axioms original22_shuffleSign
#print axioms original22_exact_signed_sum

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06

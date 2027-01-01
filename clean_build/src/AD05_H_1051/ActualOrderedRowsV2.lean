import AD05_H_1051.ActualAugmentedSupportSums
import Mathlib.Order.Fin.Basic
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)

/-- Increasing finite labels; length n has horizontal degree n-1. -/
abbrev actualOrderedLabels (n : ℕ) := Fin n ↪o ι

def actualLabelIntersection {n : ℕ} (l : actualOrderedLabels (ι:=ι) n) : Set Y :=
 {y | ∀ j, y ∈ U (l j)}

/-- The augmented length-zero component is the original SMALL complex.
For nonempty labels the small condition is redundant, proved below. -/
def actualIntersectionSpecies {n : ℕ} (l : actualOrderedLabels (ι:=ι) n) :=
 supported (smallSpecies K U) (actualLabelIntersection U l)

abbrev actualOrderedRow (n q : ℕ) :=
 ∐ (fun l : actualOrderedLabels (ι:=ι) n => (chains (actualIntersectionSpecies K U l)).X q)

def actualDeleteLabel {n : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1)) (j : Fin (n+1)) :
 actualOrderedLabels (ι:=ι) n := (Fin.succAboveOrderEmb j).trans l

theorem actual_intersection_positive {n : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1)) :
 actualIntersectionSpecies K U l = supported K (actualLabelIntersection U l) := by
 ext m s
 constructor
 · exact fun h => ⟨h.1.1,h.2⟩
 · intro h
   refine ⟨⟨h.1,⟨l 0,?_⟩⟩,h.2⟩
   rintro z ⟨t,rfl⟩
   exact h.2 t 0

def actualFaceInclusion {n : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1)) (j : Fin (n+1)) :
 (actualIntersectionSpecies K U l).toSSet ⟶
 (actualIntersectionSpecies K U (actualDeleteLabel l j)).toSSet :=
 SSet.Subcomplex.homOfLE (by
   intro m s hs
   exact ⟨hs.1,fun z k => hs.2 z ((Fin.succAboveOrderEmb j) k)⟩)

/-- Literal alternating deletion of ordered finite-intersection chain summands. -/
def actualHorizontalBoundary (n q : ℕ) : actualOrderedRow K U (n+1) q ⟶ actualOrderedRow K U n q :=
 Sigma.desc (fun l => ∑ j : Fin (n+1), ((-1 : ℤ) ^ j.val) •
   ((SSet.chainComplexMap (actualFaceInclusion K U l j) rationalCoeff).f q ≫
    Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n =>
      (chains (actualIntersectionSpecies K U e)).X q) (actualDeleteLabel l j)))
#print axioms actualOrderedLabels
#print axioms actualLabelIntersection
#print axioms actualIntersectionSpecies
#print axioms actualOrderedRow
#print axioms actualDeleteLabel
#print axioms actual_intersection_positive
#print axioms actualFaceInclusion
#print axioms actualHorizontalBoundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051

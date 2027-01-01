import AD05_H_1051.ActualOrderedInsertionV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)

def actualRowGenerator {n : ℕ} (q : ℕ) (l : actualOrderedLabels (ι:=ι) n)
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) :
 rationalCoeff ⟶ actualOrderedRow K U n q :=
 (actualIntersectionSpecies K U l).toSSet.ιChainComplex (R:=rationalCoeff) s ≫
 Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n => (chains (actualIntersectionSpecies K U e)).X q) l

def actualSmallOfIntersection {n : ℕ} (q : ℕ) (l : actualOrderedLabels (ι:=ι) n)
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) :
 (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌) := ⟨s.val,s.property.1⟩

def actualIntersectionMin {n : ℕ} (q : ℕ) (l : actualOrderedLabels (ι:=ι) n)
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) : ι :=
 actualLeastIndex K U q (actualSmallOfIntersection K U q l s)

theorem actual_intersection_min_le {n : ℕ} (q : ℕ) (l : actualOrderedLabels (ι:=ι) n)
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) (j : Fin n) :
 actualIntersectionMin K U q l s ≤ l j :=
 actualLeastIndex_le K U q (actualSmallOfIntersection K U q l s) (l j) (fun z => s.property.2 z j)

def actualInsertedSimplex {n : ℕ} (q : ℕ) (l : actualOrderedLabels (ι:=ι) n)
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (h : ∀ j, actualIntersectionMin K U q l s ≠ l j) :
 (actualIntersectionSpecies K U (actualPrependLabel (actualIntersectionMin K U q l s) l
  (fun j => lt_of_le_of_ne (actual_intersection_min_le K U q l s j) (h j)))).toSSet.obj (Opposite.op ⦋q⦌) := by
 refine ⟨s.val,⟨s.property.1,?_⟩⟩
 intro z j
 cases j using Fin.cases with
 | zero => exact actualLeastIndex_mem K U q (actualSmallOfIntersection K U q l s) z
 | succ j => exact s.property.2 z j

/-- Same actual simplex, insert its minimum whole-image label or return zero.
No vertical-chain commutation is asserted. -/
def actualHorizontalHomotopy (n q : ℕ) : actualOrderedRow K U n q ⟶ actualOrderedRow K U (n+1) q :=
 Sigma.desc (fun l => Sigma.desc (fun s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌) =>
  if h : ∀ j, actualIntersectionMin K U q l s ≠ l j then
   actualRowGenerator K U q
    (actualPrependLabel (actualIntersectionMin K U q l s) l
     (fun j => lt_of_le_of_ne (actual_intersection_min_le K U q l s j) (h j)))
    (actualInsertedSimplex K U q l s h)
  else 0))
#print axioms actualRowGenerator
#print axioms actualSmallOfIntersection
#print axioms actualIntersectionMin
#print axioms actual_intersection_min_le
#print axioms actualInsertedSimplex
#print axioms actualHorizontalHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051

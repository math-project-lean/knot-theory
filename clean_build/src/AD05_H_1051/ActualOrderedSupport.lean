import AD05_H_1051.ActualOrderedInsertedFacesV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y) (B : Set Y)

abbrev actualOrderedSupportRow (n q : ℕ) :=
 ∐ (fun l : actualOrderedLabels (ι:=ι) n => (chains (supported (actualIntersectionSpecies K U l) B)).X q)

def actualOrderedSupportGenerator {n q : ℕ} (l : actualOrderedLabels (ι:=ι) n)
 (s : (supported (actualIntersectionSpecies K U l) B).toSSet.obj (Opposite.op ⦋q⦌)) :
 rationalCoeff ⟶ actualOrderedSupportRow K U B n q :=
 (supported (actualIntersectionSpecies K U l) B).toSSet.ιChainComplex (R:=rationalCoeff) s ≫
 Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n => (chains (supported (actualIntersectionSpecies K U e) B)).X q) l

def actualOrderedSupportForget (n q : ℕ) : actualOrderedSupportRow K U B n q ⟶ actualOrderedRow K U n q :=
 Sigma.desc (fun l => (supportChainForget (actualIntersectionSpecies K U l) B).f q ≫
  Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n => (chains (actualIntersectionSpecies K U e)).X q) l)

def actualSupportOriginalSimplex {n q : ℕ} (l : actualOrderedLabels (ι:=ι) n)
 (s : (supported (actualIntersectionSpecies K U l) B).toSSet.obj (Opposite.op ⦋q⦌)) :
 (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌) := ⟨s.val,s.property.1⟩

def actualSupportInsertedSimplex {n q : ℕ} (l : actualOrderedLabels (ι:=ι) n)
 (s : (supported (actualIntersectionSpecies K U l) B).toSSet.obj (Opposite.op ⦋q⦌))
 (h : ∀ j, actualIntersectionMin K U q l (actualSupportOriginalSimplex K U B l s) ≠ l j) :
 (supported (actualIntersectionSpecies K U (actualInsertLabel K U l
  (actualSupportOriginalSimplex K U B l s) h)) B).toSSet.obj (Opposite.op ⦋q⦌) :=
 ⟨s.val,⟨(actualInsertedSimplex K U q l (actualSupportOriginalSimplex K U B l s) h).property,s.property.2⟩⟩

def actualOrderedSupportHomotopy (n q : ℕ) :
 actualOrderedSupportRow K U B n q ⟶ actualOrderedSupportRow K U B (n+1) q :=
 Sigma.desc (fun l => Sigma.desc (fun s : (supported (actualIntersectionSpecies K U l) B).toSSet.obj (Opposite.op ⦋q⦌) =>
  if h : ∀ j, actualIntersectionMin K U q l (actualSupportOriginalSimplex K U B l s) ≠ l j then
   actualOrderedSupportGenerator K U B
    (actualInsertLabel K U l (actualSupportOriginalSimplex K U B l s) h)
    (actualSupportInsertedSimplex K U B l s h)
  else 0))

omit [WellFoundedLT ι] in
theorem actual_support_generator_forget {n q : ℕ} (l : actualOrderedLabels (ι:=ι) n)
 (s : (supported (actualIntersectionSpecies K U l) B).toSSet.obj (Opposite.op ⦋q⦌)) :
 actualOrderedSupportGenerator K U B l s ≫ actualOrderedSupportForget K U B n q =
 actualRowGenerator K U q l (actualSupportOriginalSimplex K U B l s) := by
 unfold actualOrderedSupportGenerator
 rw [Category.assoc]
 simp only [actualOrderedSupportForget,Sigma.ι_comp_desc]
 rw [←Category.assoc,SSet.ι_chainComplexMap_f]
 rfl

theorem actual_support_generator_homotopy {n q : ℕ} (l : actualOrderedLabels (ι:=ι) n)
 (s : (supported (actualIntersectionSpecies K U l) B).toSSet.obj (Opposite.op ⦋q⦌)) :
 actualOrderedSupportGenerator K U B l s ≫ actualOrderedSupportHomotopy K U B n q =
 if h : ∀ j, actualIntersectionMin K U q l (actualSupportOriginalSimplex K U B l s) ≠ l j then
  actualOrderedSupportGenerator K U B
   (actualInsertLabel K U l (actualSupportOriginalSimplex K U B l s) h)
   (actualSupportInsertedSimplex K U B l s h)
 else 0 := by
 simp [actualOrderedSupportGenerator,actualOrderedSupportHomotopy,Category.assoc,SSet.ιChainComplex]
#print axioms actualOrderedSupportRow
#print axioms actualOrderedSupportGenerator
#print axioms actualOrderedSupportForget
#print axioms actualSupportOriginalSimplex
#print axioms actualSupportInsertedSimplex
#print axioms actualOrderedSupportHomotopy
#print axioms actual_support_generator_forget
#print axioms actual_support_generator_homotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051

import AD05_H_1051.ActualAugmentedSectionV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y) (B : Set Y)

abbrev actualZeroRowSupported (q : ℕ) :=
 ∐ (fun i : ι => (chains (supported (supported K (U i)) B)).X q)

def actualZeroRowSupportForget (q : ℕ) : actualZeroRowSupported K U B q ⟶ actualZeroRow K U q :=
 Sigma.desc (fun i => (supportChainForget (supported K (U i)) B).f q ≫
   Sigma.ι (fun j : ι => (chains (supported K (U j))).X q) i)

def actualHorizontalSectionSupported (q : ℕ) :
 (chains (supported (smallSpecies K U) B)).X q ⟶ actualZeroRowSupported K U B q :=
 Sigma.desc (fun s : (supported (smallSpecies K U) B).toSSet.obj (Opposite.op ⦋q⦌) =>
   let t : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌) := ⟨s.val,s.property.1⟩
   let i := actualLeastIndex K U q t
   (supported (supported K (U i)) B).toSSet.ιChainComplex (R:=rationalCoeff)
     ⟨s.val,⟨⟨s.property.1.1,actualLeastIndex_mem K U q t⟩,s.property.2⟩⟩ ≫
   Sigma.ι (fun j : ι => (chains (supported (supported K (U j)) B)).X q) i)

/-- The same actual simplex and minimum label commute with arbitrary
geometric support inclusions. No union/crossing-simplex replacement. -/
theorem actual_augmented_support_square (q : ℕ) :
 (supportChainForget (smallSpecies K U) B).f q ≫ actualHorizontalSection K U q =
 actualHorizontalSectionSupported K U B q ≫ actualZeroRowSupportForget K U B q := by
 apply (supported (smallSpecies K U) B).toSSet.chainComplex_hom_ext
 intro s
 let t : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌) := ⟨s.val,s.property.1⟩
 let i := actualLeastIndex K U q t
 let u : (supported (supported K (U i)) B).toSSet.obj (Opposite.op ⦋q⦌) :=
   ⟨s.val,⟨⟨s.property.1.1,actualLeastIndex_mem K U q t⟩,s.property.2⟩⟩
 have hl : (smallSpecies K U).toSSet.ιChainComplex (R:=rationalCoeff) t ≫
   actualHorizontalSection K U q =
   (supported K (U i)).toSSet.ιChainComplex (R:=rationalCoeff)
     (actualLeastPieceSimplex K U q t) ≫
   Sigma.ι (fun j : ι => (chains (supported K (U j))).X q) i := by
   simp [actualHorizontalSection,SSet.ιChainComplex,i]
 have hr : (supported (smallSpecies K U) B).toSSet.ιChainComplex (R:=rationalCoeff) s ≫
   actualHorizontalSectionSupported K U B q =
   (supported (supported K (U i)) B).toSSet.ιChainComplex (R:=rationalCoeff) u ≫
   Sigma.ι (fun j : ι => (chains (supported (supported K (U j)) B)).X q) i := by
   simp [actualHorizontalSectionSupported,SSet.ιChainComplex,t,i,u]
 rw [←Category.assoc,SSet.ι_chainComplexMap_f]
 change (smallSpecies K U).toSSet.ιChainComplex (R:=rationalCoeff) t ≫
   actualHorizontalSection K U q = _
 rw [hl,←Category.assoc,hr,Category.assoc]
 simp only [actualZeroRowSupportForget,Sigma.ι_comp_desc]
 rw [←Category.assoc,SSet.ι_chainComplexMap_f]
 rfl
#print axioms actualZeroRowSupportForget
#print axioms actualHorizontalSectionSupported
#print axioms actual_augmented_support_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051

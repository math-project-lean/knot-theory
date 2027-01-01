import AD05_H_1051.ActualLeastContainingV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)

def actualPieceToSmall (i : ι) : (supported K (U i)).toSSet ⟶ (smallSpecies K U).toSSet :=
 SSet.Subcomplex.homOfLE (by
   intro q s hs
   refine ⟨hs.1,⟨i,?_⟩⟩
   rintro z ⟨t,rfl⟩
   exact hs.2 t)

abbrev actualZeroRow (q : ℕ) := ∐ (fun i : ι => (chains (supported K (U i))).X q)

def actualHorizontalAugmentation (q : ℕ) : actualZeroRow K U q ⟶ (chains (smallSpecies K U)).X q :=
 Sigma.desc (fun i => (SSet.chainComplexMap (actualPieceToSmall K U i) rationalCoeff).f q)

def actualHorizontalSection (q : ℕ) : (chains (smallSpecies K U)).X q ⟶ actualZeroRow K U q :=
 Sigma.desc (fun s : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌) =>
   (supported K (U (actualLeastIndex K U q s))).toSSet.ιChainComplex (R:=rationalCoeff)
     (actualLeastPieceSimplex K U q s) ≫
   Sigma.ι (fun i : ι => (chains (supported K (U i))).X q) (actualLeastIndex K U q s))

/-- Actual augmented horizontal identity delta_0 h_-1=id, on the full
original degree-q small chain object, with the same rational coefficients. -/
theorem actual_augmentation_section (q : ℕ) :
 actualHorizontalSection K U q ≫ actualHorizontalAugmentation K U q = 𝟙 _ := by
 apply (smallSpecies K U).toSSet.chainComplex_hom_ext
 intro s
 have hsec : (smallSpecies K U).toSSet.ιChainComplex (R:=rationalCoeff) s ≫ actualHorizontalSection K U q =
   (supported K (U (actualLeastIndex K U q s))).toSSet.ιChainComplex (R:=rationalCoeff)
     (actualLeastPieceSimplex K U q s) ≫
   Sigma.ι (fun i : ι => (chains (supported K (U i))).X q) (actualLeastIndex K U q s) := by
   simp [actualHorizontalSection,SSet.ιChainComplex]
 rw [←Category.assoc,hsec,Category.assoc]
 simp only [actualHorizontalAugmentation,Sigma.ι_comp_desc]
 rw [SSet.ι_chainComplexMap_f,Category.comp_id]
 rfl
#print axioms actualPieceToSmall
#print axioms actualHorizontalAugmentation
#print axioms actualHorizontalSection
#print axioms actual_augmentation_section
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051

import AD05_T_1059.ActualSupportVertical
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y) (B : Set Y)
def actualSupportFace {n : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1)) (j : Fin (n+1)) :
 (supported (actualIntersectionSpecies K U l) B).toSSet ⟶
 (supported (actualIntersectionSpecies K U (actualDeleteLabel l j)) B).toSSet :=
 SSet.Subcomplex.homOfLE (by
  intro m s hs
  exact ⟨⟨hs.1.1,fun z k => hs.1.2 z ((Fin.succAboveOrderEmb j) k)⟩,hs.2⟩)
theorem actual_support_face_chain {n : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1)) (j : Fin (n+1)) (q : ℕ) :
 (SSet.chainComplexMap (actualSupportFace K U B l j) rationalCoeff).f q ≫
  (supportChainForget (actualIntersectionSpecies K U (actualDeleteLabel l j)) B).f q =
 (supportChainForget (actualIntersectionSpecies K U l) B).f q ≫
  (SSet.chainComplexMap (actualFaceInclusion K U l j) rationalCoeff).f q := by
 apply (supported (actualIntersectionSpecies K U l) B).toSSet.chainComplex_hom_ext
 intro s
 simp only [supportChainForget,←Category.assoc,SSet.ι_chainComplexMap_f]
 rfl
def actualSupportBoundary (n q : ℕ) :
 actualOrderedSupportRow K U B (n+1) q ⟶ actualOrderedSupportRow K U B n q :=
 Sigma.desc (fun l => ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
  ((SSet.chainComplexMap (actualSupportFace K U B l j) rationalCoeff).f q ≫
   Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n => (chains (supported (actualIntersectionSpecies K U e) B)).X q) (actualDeleteLabel l j)))
theorem actual_support_horizontal_square (n q : ℕ) :
 actualOrderedSupportForget K U B (n+1) q ≫ actualHorizontalBoundary K U n q =
 actualSupportBoundary K U B n q ≫ actualOrderedSupportForget K U B n q := by
 apply Sigma.hom_ext
 intro l
 change Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (n+1) => (chains (supported (actualIntersectionSpecies K U e) B)).X q) l ≫
  (actualOrderedSupportForget K U B (n+1) q ≫ actualHorizontalBoundary K U n q) =
 Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (n+1) => (chains (supported (actualIntersectionSpecies K U e) B)).X q) l ≫
  (actualSupportBoundary K U B n q ≫ actualOrderedSupportForget K U B n q)
 rw [←Category.assoc,←Category.assoc]
 unfold actualOrderedSupportForget actualHorizontalBoundary actualSupportBoundary
 rw [Sigma.ι_comp_desc,Sigma.ι_comp_desc]
 simp only [Category.assoc,Sigma.ι_comp_desc,Preadditive.comp_sum,Preadditive.comp_zsmul,Preadditive.sum_comp,Preadditive.zsmul_comp]
 apply Finset.sum_congr rfl
 intro j hj
 rw [←Category.assoc,←Category.assoc,actual_support_face_chain]
#print axioms actualSupportFace
#print axioms actual_support_face_chain
#print axioms actualSupportBoundary
#print axioms actual_support_horizontal_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059

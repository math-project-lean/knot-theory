import AD05_T_1059.OriginalJoint
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
def actualVertical (n p q : ℕ) : actualOrderedRow K U n p ⟶ actualOrderedRow K U n q :=
 Sigma.desc (fun l => (chains (actualIntersectionSpecies K U l)).d p q ≫
  Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n => (chains (actualIntersectionSpecies K U e)).X q) l)
theorem actual_vertical_square (n p q r : ℕ) :
 actualVertical K U n p q ≫ actualVertical K U n q r = 0 := by
 apply Sigma.hom_ext
 intro l
 change Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n => (chains (actualIntersectionSpecies K U e)).X p) l ≫ (actualVertical K U n p q ≫ actualVertical K U n q r) = Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n => (chains (actualIntersectionSpecies K U e)).X p) l ≫ (0 : actualOrderedRow K U n p ⟶ actualOrderedRow K U n r)
 rw [← Category.assoc]
 unfold actualVertical
 rw [Sigma.ι_comp_desc,Category.assoc,Sigma.ι_comp_desc,← Category.assoc,
   HomologicalComplex.d_comp_d,zero_comp,comp_zero]

theorem actual_face_vertical {n : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1))
 (j : Fin (n+1)) (p q : ℕ) :
 (SSet.chainComplexMap (actualFaceInclusion K U l j) rationalCoeff).f p ≫
 (chains (actualIntersectionSpecies K U (actualDeleteLabel l j))).d p q =
 (chains (actualIntersectionSpecies K U l)).d p q ≫
 (SSet.chainComplexMap (actualFaceInclusion K U l j) rationalCoeff).f q :=
 (SSet.chainComplexMap (actualFaceInclusion K U l j) rationalCoeff).comm p q
#print axioms actualVertical
#print axioms actual_vertical_square
#print axioms actual_face_vertical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059

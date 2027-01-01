import AD05_T_1059.ActualFillingInjection
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y) (B : Set Y)
def actualSupportVertical (n p q : ℕ) : actualOrderedSupportRow K U B n p ⟶ actualOrderedSupportRow K U B n q :=
 Sigma.desc (fun l => (chains (supported (actualIntersectionSpecies K U l) B)).d p q ≫
  Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n => (chains (supported (actualIntersectionSpecies K U e) B)).X q) l)
theorem actual_support_vertical_square (n p q : ℕ) :
 actualOrderedSupportForget K U B n p ≫ actualVertical K U n p q =
 actualSupportVertical K U B n p q ≫ actualOrderedSupportForget K U B n q := by
 apply Sigma.hom_ext
 intro l
 change Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n => (chains (supported (actualIntersectionSpecies K U e) B)).X p) l ≫
  (actualOrderedSupportForget K U B n p ≫ actualVertical K U n p q) =
 Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n => (chains (supported (actualIntersectionSpecies K U e) B)).X p) l ≫
  (actualSupportVertical K U B n p q ≫ actualOrderedSupportForget K U B n q)
 rw [←Category.assoc,←Category.assoc]
 unfold actualOrderedSupportForget actualVertical actualSupportVertical
 rw [Sigma.ι_comp_desc,Sigma.ι_comp_desc,Category.assoc,Category.assoc,Sigma.ι_comp_desc,Sigma.ι_comp_desc]
 rw [←Category.assoc,(supportChainForget (actualIntersectionSpecies K U l) B).comm p q,Category.assoc]
#print axioms actualSupportVertical
#print axioms actual_support_vertical_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059

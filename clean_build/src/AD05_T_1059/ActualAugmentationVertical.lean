import AD05_T_1059.ActualMixed
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
theorem actual_readback_vertical (p q : ℕ) :
 actualRowAugmentationReadback K U p ≫ (chains (smallSpecies K U)).d p q =
 actualVertical K U 0 p q ≫ actualRowAugmentationReadback K U q := by
 apply Sigma.hom_ext
 intro l
 change Sigma.ι (fun e : actualOrderedLabels (ι:=ι) 0 => (chains (actualIntersectionSpecies K U e)).X p) l ≫
  (actualRowAugmentationReadback K U p ≫ (chains (smallSpecies K U)).d p q) =
 Sigma.ι (fun e : actualOrderedLabels (ι:=ι) 0 => (chains (actualIntersectionSpecies K U e)).X p) l ≫
  (actualVertical K U 0 p q ≫ actualRowAugmentationReadback K U q)
 rw [←Category.assoc,←Category.assoc]
 unfold actualRowAugmentationReadback actualVertical
 rw [Sigma.ι_comp_desc,Sigma.ι_comp_desc,Category.assoc,Sigma.ι_comp_desc]
 exact (SSet.chainComplexMap (actualIntersectionToSmall K U l) rationalCoeff).comm p q
def actualTotalAugmentation (q : ℕ) : actualOrderedRow K U 1 q ⟶ (chains (smallSpecies K U)).X q :=
 actualHorizontalBoundary K U 0 q ≫ actualRowAugmentationReadback K U q
theorem actual_augmentation_vertical (p q : ℕ) :
 actualTotalAugmentation K U p ≫ (chains (smallSpecies K U)).d p q =
 actualVertical K U 1 p q ≫ actualTotalAugmentation K U q := by
 unfold actualTotalAugmentation
 rw [Category.assoc,actual_readback_vertical,←Category.assoc,actual_vertical_horizontal,Category.assoc]
#print axioms actual_readback_vertical
#print axioms actualTotalAugmentation
#print axioms actual_augmentation_vertical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059

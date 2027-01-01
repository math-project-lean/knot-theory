import PD031024HomologyCapV2
import PD031024MiddleHomotopyV2
import PD031024UncastCoboundary
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)
variable (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
variable (p : ℕ)
variable (ell : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)

theorem relative_coboundary_closed :
    ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+2) (p+1) ≫
      (((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ ell) = 0 := by
  rw [← Category.assoc,HomologicalComplex.d_comp_d,zero_comp]

theorem smallHomologyCap_coboundary (q : ℕ) :
    smallHomologyCap Y A B D C S (p+1)
      (((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ ell)
      (relative_coboundary_closed Y A p ell) q = 0 := by
  let K := (unionSmallPair Y A B).chainComplex coeff
  let T := (TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff
  let alpha := ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ ell
  let L := fun q => unionCap Y A B D C S (p+1) q alpha
  have hL := fun q => unionCap_boundary Y A B D C S (p+1) q alpha
    (relative_coboundary_closed Y A p ell)
  cases q with
  | zero =>
    change gradedZeroHomologyMap K T (p+1) L hL = 0
    unfold gradedZeroHomologyMap
    have h := homologyMap_eq_of_middle
      (gradedZeroShortMap K T (p+1) L hL) 0
      (- (((-1:ℤ)^p) • unionCap Y A B D C S p 1 ell))
      (complexCast K (by omega : p+1-1=p) ≫ unionCap Y A B D C S p 0 ell) (by
        change unionCap Y A B D C S (p+1) 0 _ =
          K.d (p+1) (p+1-1) ≫ (complexCast K (by omega : p+1-1=p) ≫ unionCap Y A B D C S p 0 ell) +
          (- (((-1:ℤ)^p) • unionCap Y A B D C S p 1 ell)) ≫ T.d 1 0 + 0
        simp only [Preadditive.neg_comp,Preadditive.zsmul_comp,add_zero,← sub_eq_add_neg]
        rw [← Category.assoc,d_complexCast]
        simpa only [K,T,alpha,complexCast,eqToHom_refl,Category.id_comp,Nat.add_zero,Nat.zero_add] using unionCap_coboundary_uncast Y A B D C S p 0 ell)
    rw [h,ShortComplex.homologyMap_zero,zero_comp,comp_zero]
  | succ q =>
    change gradedPositiveHomologyMap K T (p+1) L hL q = 0
    unfold gradedPositiveHomologyMap
    have h := homologyMap_eq_of_middle
      (gradedPositiveShortMap K T (p+1) L hL q) 0
      (- (((-1:ℤ)^p) • (complexCast K (by omega : (p+1)+(q+1)=p+(q+2)) ≫ unionCap Y A B D C S p (q+2) ell)))
      (complexCast K (by omega : (p+1)+q=p+(q+1)) ≫ unionCap Y A B D C S p (q+1) ell) (by
        change unionCap Y A B D C S (p+1) (q+1) _ =
          K.d ((p+1)+(q+1)) ((p+1)+q) ≫ (complexCast K (by omega : (p+1)+q=p+(q+1)) ≫ unionCap Y A B D C S p (q+1) ell) +
          (- (((-1:ℤ)^p) • (complexCast K (by omega : (p+1)+(q+1)=p+(q+2)) ≫ unionCap Y A B D C S p (q+2) ell))) ≫ T.d (q+2) (q+1) + 0
        simp only [Preadditive.neg_comp,Preadditive.zsmul_comp,add_zero,← sub_eq_add_neg]
        rw [← Category.assoc, d_complexCast]
        exact unionCap_coboundary_uncast Y A B D C S p (q+1) ell)
    rw [h,ShortComplex.homologyMap_zero,zero_comp,comp_zero]

theorem publicHomologyCap_coboundary (hA : IsOpen A) (hB : IsOpen B) (q : ℕ) :
    publicHomologyCap Y A B D C S (p+1)
      (((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ ell)
      (relative_coboundary_closed Y A p ell) hA hB q = 0 := by
  rw [publicHomologyCap,smallHomologyCap_coboundary,comp_zero]
#print axioms publicHomologyCap_coboundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

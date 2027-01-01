import PD081057LocalCoboundaryUncast
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024
variable (Y : TopCat.{0}) (A B : Set Y) (p : ℕ)
variable (ell : (relQ (subsetPair Y Aᶜ)).X p ⟶ coeff)
theorem actual_local_graded_coboundary (q : ℕ) :
    actualLocalGradedCap Y A B (p+1)
      ((relQ (subsetPair Y Aᶜ)).d (p+1) p ≫ ell)
      (relative_coboundary_closed Y Aᶜ p ell) q = 0 := by
  let K := actualLocalSmallChains Y A B
  let T := awQChains (subsetPair Y B).left
  let alpha := (relQ (subsetPair Y Aᶜ)).d (p+1) p ≫ ell
  let L := fun q => actualLocalCapMap Y A B (p+1) q alpha
  have hL := fun q => actual_local_closed_boundary Y A B (p+1) q alpha
    (relative_coboundary_closed Y Aᶜ p ell)
  cases q with
  | zero =>
    change gradedZeroHomologyMap K T (p+1) L hL = 0
    unfold gradedZeroHomologyMap
    have h := homologyMap_eq_of_middle
      (gradedZeroShortMap K T (p+1) L hL) 0
      (- (((-1:ℤ)^p) • actualLocalCapMap Y A B p 1 ell))
      (complexCast K (by omega : p+1-1=p) ≫ actualLocalCapMap Y A B p 0 ell) (by
        change actualLocalCapMap Y A B (p+1) 0 _ =
          K.d (p+1) (p+1-1) ≫ (complexCast K (by omega : p+1-1=p) ≫ actualLocalCapMap Y A B p 0 ell) +
          (- (((-1:ℤ)^p) • actualLocalCapMap Y A B p 1 ell)) ≫ T.d 1 0 + 0
        simp only [Preadditive.neg_comp,Preadditive.zsmul_comp,add_zero,← sub_eq_add_neg]
        rw [← Category.assoc,d_complexCast]
        simpa only [K,T,alpha,complexCast,eqToHom_refl,Category.id_comp,Nat.add_zero,Nat.zero_add] using actual_local_coboundary_uncast Y A B p 0 ell)
    rw [h,ShortComplex.homologyMap_zero,zero_comp,comp_zero]
  | succ q =>
    change gradedPositiveHomologyMap K T (p+1) L hL q = 0
    unfold gradedPositiveHomologyMap
    have h := homologyMap_eq_of_middle
      (gradedPositiveShortMap K T (p+1) L hL q) 0
      (- (((-1:ℤ)^p) • (complexCast K (by omega : (p+1)+(q+1)=p+(q+2)) ≫ actualLocalCapMap Y A B p (q+2) ell)))
      (complexCast K (by omega : (p+1)+q=p+(q+1)) ≫ actualLocalCapMap Y A B p (q+1) ell) (by
        change actualLocalCapMap Y A B (p+1) (q+1) _ =
          K.d ((p+1)+(q+1)) ((p+1)+q) ≫ (complexCast K (by omega : (p+1)+q=p+(q+1)) ≫ actualLocalCapMap Y A B p (q+1) ell) +
          (- (((-1:ℤ)^p) • (complexCast K (by omega : (p+1)+(q+1)=p+(q+2)) ≫ actualLocalCapMap Y A B p (q+2) ell))) ≫ T.d (q+2) (q+1) + 0
        simp only [Preadditive.neg_comp,Preadditive.zsmul_comp,add_zero,← sub_eq_add_neg]
        rw [← Category.assoc, d_complexCast]
        exact actual_local_coboundary_uncast Y A B p (q+1) ell)
    rw [h,ShortComplex.homologyMap_zero,zero_comp,comp_zero]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

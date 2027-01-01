import PD031024CoboundaryCastV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)
variable (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)

include S

theorem outputCap_coboundary (p q : ℕ)
    (ell : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    complexCast (awQChains Y) (by omega : p+q+1=(p+1)+q) ≫ outputCap Y A B D C (p+1) q
      (((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ ell) =
    (awQChains Y).d (p+q+1) (p+q) ≫ outputCap Y A B D C p q ell -
      ((-1:ℤ)^p) • (outputCap Y A B D C p (q+1) ell ≫
        ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff).d (q+1) q) := by
  have ha := ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplexπ coeff).comm (p+1) p
  have hb := ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplexπ coeff).comm (q+1) q
  change pairπ (subsetPair Y A) (p+1) ≫ _ = (awQChains Y).d (p+1) p ≫ pairπ (subsetPair Y A) p at ha
  change pairπ (subsetPair Y B) (q+1) ≫ _ = (awQChains Y).d (q+1) q ≫ pairπ (subsetPair Y B) q at hb
  have he : (awQChains Y).d (p+1) p ≫ (pairπ (subsetPair Y A) p ≫ ell) =
      pairπ (subsetPair Y A) (p+1) ≫ (((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ ell) := by
    rw [← Category.assoc,← ha,Category.assoc]
  have h := congrArg (fun f => f ≫ pairπ (subsetPair Y B) q)
    (coboundary_cap Y D C S p q (pairπ (subsetPair Y A) p ≫ ell))
  rw [he,Preadditive.sub_comp,Preadditive.zsmul_comp] at h
  simpa only [outputCap,complexCast,PD02Reentry1012.chainCast,Category.assoc,hb] using h

/-- Actual relative coboundary homotopy retains both terms and the degree transport. -/
theorem unionCap_coboundary (p q : ℕ)
    (ell : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    complexCast ((unionSmallPair Y A B).chainComplex coeff) (by omega : p+q+1=(p+1)+q) ≫
      unionCap Y A B D C S (p+1) q
      (((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ ell) =
    ((unionSmallPair Y A B).chainComplex coeff).d (p+q+1) (p+q) ≫ unionCap Y A B D C S p q ell -
      ((-1:ℤ)^p) • (unionCap Y A B D C S p (q+1) ell ≫
        ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff).d (q+1) q) := by
  apply (cancel_epi (degreeπ (unionSmallPair Y A B) (p+q+1))).mp
  have hc := complexCast_natural ((unionSmallPair Y A B).chainComplexπ coeff)
    (by omega : p+q+1=(p+1)+q)
  change degreeπ (unionSmallPair Y A B) (p+q+1) ≫ _ =
    complexCast (awQChains Y) _ ≫ degreeπ (unionSmallPair Y A B) ((p+1)+q) at hc
  have hr : degreeπ (unionSmallPair Y A B) (p+q+1) ≫ unionCap Y A B D C S p (q+1) ell = _ :=
    unionCap_readback Y A B D C S p (q+1) ell
  have hd := ((unionSmallPair Y A B).chainComplexπ coeff).comm (p+q+1) (p+q)
  change degreeπ (unionSmallPair Y A B) (p+q+1) ≫ _ =
    (awQChains Y).d (p+q+1) (p+q) ≫ degreeπ (unionSmallPair Y A B) (p+q) at hd
  rw [← Category.assoc,hc,Category.assoc,unionCap_readback,
    outputCap_coboundary Y A B D C S,Preadditive.comp_sub,Preadditive.comp_zsmul,
    ← Category.assoc,hd,Category.assoc,unionCap_readback,
    ← Category.assoc,hr]
#print axioms unionCap_coboundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

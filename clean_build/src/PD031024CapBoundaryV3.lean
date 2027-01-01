import PD031024UnionCapV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)
variable (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)

theorem relative_cocycle_ambient (p : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
    (hα : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ α = 0) :
    (awQChains Y).d (p+1) p ≫ (pairπ (subsetPair Y A) p ≫ α) = 0 := by
  have h : (awQChains Y).d (p+1) p ≫ pairπ (subsetPair Y A) p =
      pairπ (subsetPair Y A) (p+1) ≫
        ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p :=
    (((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplexπ coeff).comm (p+1) p).symm
  rw [← Category.assoc,h,Category.assoc,hα,comp_zero]

include S

theorem closed_cap_boundary (p q : ℕ) (α : (awQChains Y).X p ⟶ coeff)
    (hα : (awQChains Y).d (p+1) p ≫ α = 0) :
    C.cap Y p (q+1) α ≫ (awQChains Y).d (q+1) q =
      ((-1:ℤ)^p) • ((awQChains Y).d (p+q+1) (p+q) ≫ C.cap Y p q α) := by
  have h := S.boundary Y p q α
  have hz : C.cap Y (p+1) q 0 = 0 := by rw [C.cap_eq,rationalAWChains_zero]
  rw [hα,hz,comp_zero,sub_zero] at h
  exact h

theorem outputCap_boundary (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
    (hα : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ α = 0) :
    outputCap Y A B D C p (q+1) α ≫
      ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff).d (q+1) q =
    ((-1:ℤ)^p) • ((awQChains Y).d (p+q+1) (p+q) ≫ outputCap Y A B D C p q α) := by
  have hB : pairπ (subsetPair Y B) (q+1) ≫
      ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff).d (q+1) q =
        (awQChains Y).d (q+1) q ≫ pairπ (subsetPair Y B) q :=
    ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplexπ coeff).comm (q+1) q
  have hc := closed_cap_boundary Y D C S p q (pairπ (subsetPair Y A) p ≫ α)
    (relative_cocycle_ambient Y A p α hα)
  simp only [outputCap,Category.assoc]
  rw [hB,← Category.assoc,hc,Preadditive.zsmul_comp,Category.assoc]

theorem unionCap_boundary (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
    (hα : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ α = 0) :
    unionCap Y A B D C S p (q+1) α ≫
      ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff).d (q+1) q =
    ((-1:ℤ)^p) • (((unionSmallPair Y A B).chainComplex coeff).d (p+q+1) (p+q) ≫
      unionCap Y A B D C S p q α) := by
  apply (cancel_epi (degreeπ (unionSmallPair Y A B) (p+q+1))).mp
  have hr : degreeπ (unionSmallPair Y A B) (p+q+1) ≫ unionCap Y A B D C S p (q+1) α =
      outputCap Y A B D C p (q+1) α := unionCap_readback Y A B D C S p (q+1) α
  rw [← Category.assoc,hr,outputCap_boundary Y A B D C S p q α hα]
  have hs := ((unionSmallPair Y A B).chainComplexπ coeff).comm (p+q+1) (p+q)
  change degreeπ (unionSmallPair Y A B) (p+q+1) ≫
      ((unionSmallPair Y A B).chainComplex coeff).d (p+q+1) (p+q) =
      (awQChains Y).d (p+q+1) (p+q) ≫ degreeπ (unionSmallPair Y A B) (p+q) at hs
  rw [Preadditive.comp_zsmul,← Category.assoc,hs,Category.assoc,unionCap_readback Y A B D C S p q α]
#print axioms relative_cocycle_ambient
#print axioms closed_cap_boundary
#print axioms unionCap_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

import PD031024RelativeCoboundaryV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap

theorem complexCast_remove (K : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    {i j : ℕ} (h : i=j) {T : ModuleCat.{0} ℚ} {f : K.X j ⟶ T} {g : K.X i ⟶ T}
    (hf : complexCast K h ≫ f = g) : f = complexCast K h.symm ≫ g := by
  subst j
  simpa only [complexCast,eqToHom_refl,Category.id_comp] using hf

theorem d_complexCast (K : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    {i j : ℕ} (h : i=j) (k : ℕ) : K.d k i ≫ complexCast K h = K.d k j := by
  subst j
  simp only [complexCast,eqToHom_refl,Category.comp_id]

variable (Y : TopCat.{0}) (A B : Set Y)
variable (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)

theorem unionCap_coboundary_uncast (p q : ℕ)
    (ell : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    unionCap Y A B D C S (p+1) q
      (((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ ell) =
    ((unionSmallPair Y A B).chainComplex coeff).d ((p+1)+q) (p+q) ≫ unionCap Y A B D C S p q ell -
      ((-1:ℤ)^p) • (complexCast ((unionSmallPair Y A B).chainComplex coeff)
        (by omega : (p+1)+q=p+(q+1)) ≫ unionCap Y A B D C S p (q+1) ell ≫
        ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff).d (q+1) q) := by
  have h := complexCast_remove _ _ (unionCap_coboundary Y A B D C S p q ell)
  simpa only [Preadditive.comp_sub,Preadditive.comp_zsmul,← Category.assoc,complexCast_d] using h
#print axioms unionCap_coboundary_uncast
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

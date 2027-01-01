import PD031024UnionCapV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
theorem cap_add (Y : TopCat.{0}) (p q : ℕ) (a b : (awQChains Y).X p ⟶ coeff) :
    C.cap Y p q (a+b) = C.cap Y p q a + C.cap Y p q b := by
  rw [C.cap_eq,C.cap_eq,C.cap_eq]
  apply (TopCat.toSSet.obj Y).chainComplex_hom_ext
  intro s
  simp only [Preadditive.comp_add,rationalAWChains_onSimplex,Preadditive.add_comp]

theorem unionCap_add (Y : TopCat.{0}) (A B : Set Y) (p q : ℕ)
    (a b : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    unionCap Y A B D C S p q (a+b) = unionCap Y A B D C S p q a + unionCap Y A B D C S p q b := by
  apply (cancel_epi (degreeπ (unionSmallPair Y A B) (p+q))).mp
  rw [Preadditive.comp_add,unionCap_readback,unionCap_readback,unionCap_readback]
  simp only [outputCap,Preadditive.comp_add,cap_add D C,Preadditive.add_comp]
#print axioms unionCap_add
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

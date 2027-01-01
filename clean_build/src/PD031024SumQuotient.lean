import PD031024UnionCapV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)
def sumSubspace (k : ℕ) : Submodule ℚ ((awQChains Y).X k) :=
  LinearMap.range ((qPush (subsetPair Y A).hom).f k).hom ⊔
    LinearMap.range ((qPush (subsetPair Y B).hom).f k).hom

theorem sumCap_annihilates (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    sumSubspace Y A B (p+q) ≤ LinearMap.ker (outputCap Y A B D C p q α).hom := by
  apply sup_le
  · rintro v ⟨a,rfl⟩
    exact ConcreteCategory.congr_hom (outputCap_left Y A B D C S p q α) a
  · rintro v ⟨b,rfl⟩
    exact ConcreteCategory.congr_hom (outputCap_right Y A B D C S p q α) b
/-- Literal quotient by C(A)+C(B), with no excision assumption at chain degree. -/
def sumCap (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    ModuleCat.of ℚ (((awQChains Y).X (p+q)) ⧸ sumSubspace Y A B (p+q)) ⟶
      ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff).X q :=
  ModuleCat.ofHom ((sumSubspace Y A B (p+q)).liftQ (outputCap Y A B D C p q α).hom
    (sumCap_annihilates Y A B D C S p q α))

theorem sumCap_readback (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    ModuleCat.ofHom (sumSubspace Y A B (p+q)).mkQ ≫ sumCap Y A B D C S p q α =
      outputCap Y A B D C p q α := by
  ext c
  rfl

theorem cap_representative_independent (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
    (c d : (awQChains Y).X (p+q)) (h : c-d ∈ sumSubspace Y A B (p+q)) :
    (outputCap Y A B D C p q α).hom c = (outputCap Y A B D C p q α).hom d := by
  have hz := sumCap_annihilates Y A B D C S p q α h
  change (outputCap Y A B D C p q α).hom (c-d) = 0 at hz
  rw [map_sub,sub_eq_zero] at hz
  exact hz
#print axioms sumCap_readback
#print axioms cap_representative_independent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

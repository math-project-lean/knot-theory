import PD031024HomologyAddV3
import PD031024CoboundaryHomologyV6
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap

/-- Unaugmented relative cochain representatives: degree-zero coboundaries are zero,
not differentials of an invented negative-degree cochain. -/
def CochainEquivalent (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) :
    ∀ p : ℕ, (K.X p ⟶ coeff) → (K.X p ⟶ coeff) → Prop
  | 0, a, b => a=b
  | p+1, a, b => ∃ ell : K.X p ⟶ coeff, b = a + K.d (p+1) p ≫ ell

variable (Y : TopCat.{0}) (A B : Set Y)
variable (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
variable (hA : IsOpen A) (hB : IsOpen B)

theorem publicHomologyCap_add_coboundary (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X (p+1) ⟶ coeff)
    (ha : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+2) (p+1) ≫ a = 0)
    (ell : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    publicHomologyCap Y A B D C S (p+1)
      (a + ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ ell)
      (cocycle_add Y A (p+1) a _ ha (relative_coboundary_closed Y A p ell)) hA hB q =
    publicHomologyCap Y A B D C S (p+1) a ha hA hB q := by
  have h := publicHomologyCap_add Y A B D C S (p+1) a _ ha
    (relative_coboundary_closed Y A p ell) hA hB q
  rw [publicHomologyCap_coboundary,add_zero] at h
  exact h

theorem publicHomologyCap_cochain_representatives (p q : ℕ)
    (a b : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
    (ha : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ a = 0)
    (hb : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ b = 0)
    (hab : CochainEquivalent ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff) p a b) :
    publicHomologyCap Y A B D C S p a ha hA hB q =
      publicHomologyCap Y A B D C S p b hb hA hB q := by
  cases p with
  | zero =>
    change a=b at hab
    subst b
    rfl
  | succ p =>
    obtain ⟨ell,rfl⟩ := hab
    exact (publicHomologyCap_add_coboundary Y A B D C S hA hB p q a ha ell).symm
#print axioms publicHomologyCap_cochain_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

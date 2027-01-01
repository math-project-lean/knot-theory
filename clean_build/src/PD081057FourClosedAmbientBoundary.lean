import PD081057FourCellSumCoboundary

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- On the given single closed original four-cell chain, the ambient cap
Leibniz formula retains the original coboundary sign. The cochain need not
be closed; neither a new local chain nor an intersection chain is chosen. -/
theorem actual_four_closed_ambient_coboundary
    (Y : TopCat.{0}) (K L U V : Set Y) (p q : ℕ)
    (A : (awQChains Y).X p ⟶ coeff)
    (c : (actualFourCellChains Y K L U V).X (p+q+1))
    (hc : ((actualFourCellChains Y K L U V).d (p+q+1) (p+q)).hom c = 0) :
    (PD01Data.actual.cap Y (p+1) q ((awQChains Y).d (p+1) p ≫ A)).hom
      (((actualFourCellForget Y K L U V).f ((p+1)+q)).hom
        ((complexCast (actualFourCellChains Y K L U V)
          (by omega : p+q+1 = (p+1)+q)).hom c)) =
    -(((-1 : ℤ)^p) •
      (((awQChains Y).d (q+1) q).hom
        ((PD01Data.actual.cap Y p (q+1) A).hom
          (((actualFourCellForget Y K L U V).f (p+(q+1))).hom c)))) := by
  let F := actualFourCellForget Y K L U V
  let C : (awQChains Y).X (p+q+1) := (F.f (p+q+1)).hom c
  have hcY : ((awQChains Y).d (p+q+1) (p+q)).hom C = 0 := by
    have hd := ConcreteCategory.congr_hom (F.comm (p+q+1) (p+q)) c
    change ((awQChains Y).d (p+q+1) (p+q)).hom C =
      (F.f (p+q)).hom (((actualFourCellChains Y K L U V).d (p+q+1) (p+q)).hom c) at hd
    exact hd.trans (by rw [hc, map_zero])
  have h := coboundary_cap Y SC20.actual PD01Data.actual PD02Data.actual p q A
  change complexCast (awQChains Y) (by omega : p+q+1 = (p+1)+q) ≫ _ = _ at h
  have hC := ConcreteCategory.congr_hom h C
  change (PD01Data.actual.cap Y (p+1) q ((awQChains Y).d (p+1) p ≫ A)).hom
      ((complexCast (awQChains Y) (by omega : p+q+1 = (p+1)+q)).hom C) =
    (PD01Data.actual.cap Y p q A).hom (((awQChains Y).d (p+q+1) (p+q)).hom C) -
      ((-1 : ℤ)^p) • (((awQChains Y).d (q+1) q).hom
        ((PD01Data.actual.cap Y p (q+1) A).hom C)) at hC
  rw [hcY, map_zero, zero_sub] at hC
  have ht := ConcreteCategory.congr_hom
    (complexCast_natural F (by omega : p+q+1 = (p+1)+q)) c
  change (complexCast (awQChains Y) (by omega : p+q+1 = (p+1)+q)).hom C =
    (F.f ((p+1)+q)).hom ((complexCast (actualFourCellChains Y K L U V)
      (by omega : p+q+1 = (p+1)+q)).hom c) at ht
  exact (congrArg (fun w => (PD01Data.actual.cap Y (p+1) q
    ((awQChains Y).d (p+1) p ≫ A)).hom w) ht).symm.trans hC

#print axioms actual_four_closed_ambient_coboundary

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

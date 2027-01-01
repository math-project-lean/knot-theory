import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SupportUnivAbsolute
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap PD05
variable (X : Type) [TopologicalSpace X]
abbrev AbsoluteH (k : ℕ) := (QF.obj (TopCat.toSSet.obj (TopCat.of X))).homology k
def absoluteRestriction (n : ℕ) (K : Set X) : AbsoluteH X n ⟶ supportH n K :=
  (absoluteToUnivSupport X n).hom ≫ supportRestrictH n (subset_univ K)
theorem absolutePositiveUnique (n : ℕ) (o : ∀ p : X,supportH n ({p}:Set X))
    (h : ∃! z : supportH n (univ : Set X),positiveReadback n o z) :
    ∃! w : AbsoluteH X n,∀ p : X,(absoluteRestriction X n {p}).hom w = o p := by
  obtain ⟨z,hz,uniq⟩ := h
  let e := (absoluteToUnivSupport X n).toLinearEquiv
  refine ⟨e.symm z,fun p => ?_,fun y hy => ?_⟩
  · change supportRestriction n _ (e (e.symm z)) = o p
    rw [e.apply_symm_apply]; exact hz ⟨p,mem_univ _⟩
  · apply e.injective;rw [e.apply_symm_apply];apply uniq
    intro p;exact hy p.val
#print axioms absolutePositiveUnique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06

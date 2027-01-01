import PD081057LocalCoboundaryHomology
import PD081057LocalGradedAdd
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actual_local_graded_equivalent (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a b : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0)
    (hb : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ b = 0)
    (hab : CochainEquivalent (relQ (subsetPair Y Kᶜ)) p a b) :
    actualLocalGradedCap Y K U p a ha q = actualLocalGradedCap Y K U p b hb q := by
  cases p with
  | zero =>
    change a=b at hab
    subst b
    rfl
  | succ p =>
    obtain ⟨ell,rfl⟩ := hab
    have h := actual_local_graded_add Y K U (p+1) a _ ha
      (relative_coboundary_closed Y Kᶜ p ell) q
    rw [actual_local_graded_coboundary,add_zero] at h
    exact h.symm

def actualLocalGradedSupportClass (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U) (p q : ℕ)
    (a : supportCohomology Y coeff K p) :
    (awQChains Y).homology (p+q) ⟶ (awQChains (subsetPair Y U).left).homology q :=
  actualLocalAbsoluteGradedCap Y K U hK hU inside p q
    (actualCoclass_representatives Y Kᶜ p a).choose
    (actualCoclass_representatives Y Kᶜ p a).choose_spec.choose

theorem actual_local_graded_class_representative (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    actualLocalGradedSupportClass Y K U hK hU inside p q (actualCoclass Y Kᶜ p a ha) =
      actualLocalAbsoluteGradedCap Y K U hK hU inside p q a ha := by
  let r := actualCoclass_representatives Y Kᶜ p (actualCoclass Y Kᶜ p a ha)
  have h := actual_local_graded_equivalent Y K U p q r.choose a r.choose_spec.choose ha
    (actualCoclass_equivalent Y Kᶜ p r.choose a r.choose_spec.choose ha r.choose_spec.choose_spec)
  change _ ≫ actualLocalGradedCap Y K U p r.choose r.choose_spec.choose q =
    _ ≫ actualLocalGradedCap Y K U p a ha q
  rw [h]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

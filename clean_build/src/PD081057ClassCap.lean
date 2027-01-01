import PD081057CocycleClasses
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

abbrev ActualCapHom (Y : TopCat.{0}) (A B : Set Y) (p q : ℕ) :=
  ((fullUnionPair Y A B).chainComplex coeff).homology (p+q) ⟶
    (relativeChains Y B).homology q

/-- Descent of the original public cap to the actual cohomology quotient.
The resulting map in homology is the genuine original Q-linear morphism. -/
def actualClassCap (Y : TopCat.{0}) (A B : Set Y) (hA : IsOpen A) (hB : IsOpen B)
    (p q : ℕ) (z : (relativeCochains Y A).homology p) : ActualCapHom Y A B p q :=
  publicHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual p
    (actualCoclass_representatives Y A p z).choose
    (actualCoclass_representatives Y A p z).choose_spec.choose hA hB q

theorem actualClassCap_representative (Y : TopCat.{0}) (A B : Set Y) (hA : IsOpen A) (hB : IsOpen B)
    (p q : ℕ) (a : (relativeChains Y A).X p ⟶ coeff)
    (ha : (relativeChains Y A).d (p+1) p ≫ a = 0) :
    actualClassCap Y A B hA hB p q (actualCoclass Y A p a ha) =
      publicHomologyCap Y A B SC20.actual PD01Data.actual PD02Data.actual p a ha hA hB q := by
  let reps := actualCoclass_representatives Y A p (actualCoclass Y A p a ha)
  exact (PD07Data.actual.original_pair Y A B hA hB).cochains p q
    reps.choose a reps.choose_spec.choose ha
    (actualCoclass_equivalent Y A p reps.choose a reps.choose_spec.choose ha reps.choose_spec.choose_spec)

/-- Literal original support cohomology input, not an unrelated quotient or homology dual. -/
def actualSupportClassCap (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L)
    (p q : ℕ) (z : supportCohomology Y coeff K p) : ActualCapHom Y Kᶜ Lᶜ p q :=
  actualClassCap Y Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl p q z
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

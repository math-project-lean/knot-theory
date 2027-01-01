import PD081057LocalCohomologyIndependence
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

def actualLocalSupportClass22 (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U)
    (z : supportCohomology Y coeff K 2) :
    (awQChains Y).homology 4 ⟶ (awQChains (subsetPair Y U).left).homology 2 :=
  actualLocalAbsoluteCap22 Y K U hK hU inside
    (actualCoclass_representatives Y Kᶜ 2 z).choose
    (actualCoclass_representatives Y Kᶜ 2 z).choose_spec.choose

theorem actual_local_support_class_representative (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U)
    (a : (relQ (subsetPair Y Kᶜ)).X 2 ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d 3 2 ≫ a = 0) :
    actualLocalSupportClass22 Y K U hK hU inside (actualCoclass Y Kᶜ 2 a ha) =
      actualLocalAbsoluteCap22 Y K U hK hU inside a ha := by
  let r := actualCoclass_representatives Y Kᶜ 2 (actualCoclass Y Kᶜ 2 a ha)
  have h := actual_local_coclass_independent Y K U r.choose a r.choose_spec.choose ha
    r.choose_spec.choose_spec
  change _ ≫ actualLocalCapHom22 Y K U r.choose r.choose_spec.choose =
    _ ≫ actualLocalCapHom22 Y K U a ha
  rw [h]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

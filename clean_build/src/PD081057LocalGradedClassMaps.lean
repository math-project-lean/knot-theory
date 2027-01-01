import PD081057LocalGradedAbsolute
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actual_support_coclass_map_degree (Y : TopCat.{0}) {K L : Set Y} (h : K ⊆ L)
    (p : ℕ) (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    (supportCohomologyMap coeff p h).hom (actualCoclass Y Kᶜ p a ha) =
    actualCoclass Y Lᶜ p ((PD05.supportRestrictChain h).f p ≫ a)
      (actual_support_restricted_closed_degree Y h p a ha) := by
  exact HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (relCochainMap (PD05.supportRestrictPair h)) a (p+1) (by simp) ha

theorem actual_local_graded_class_map (Y : TopCat.{0}) {K L U : Set Y}
    (h : K ⊆ L) (hK : IsClosed K) (hL : IsClosed L) (hU : IsOpen U) (inside : L ⊆ U)
    (p q : ℕ) (a : supportCohomology Y coeff K p) :
    actualLocalGradedSupportClass Y K U hK hU (h.trans inside) p q a =
    actualLocalGradedSupportClass Y L U hL hU inside p q ((supportCohomologyMap coeff p h).hom a) := by
  obtain ⟨b,hb,rfl⟩ := actualCoclass_representatives Y Kᶜ p a
  rw [actual_support_coclass_map_degree,actual_local_graded_class_representative,
    actual_local_graded_class_representative]
  exact actual_local_absolute_graded_support Y h hK hL hU inside p q b hb

theorem actual_local_graded_class_add (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U) (p q : ℕ)
    (a b : supportCohomology Y coeff K p) :
    actualLocalGradedSupportClass Y K U hK hU inside p q (a+b) =
      actualLocalGradedSupportClass Y K U hK hU inside p q a +
      actualLocalGradedSupportClass Y K U hK hU inside p q b := by
  obtain ⟨c,hc,rfl⟩ := actualCoclass_representatives Y Kᶜ p a
  obtain ⟨d,hd,rfl⟩ := actualCoclass_representatives Y Kᶜ p b
  rw [←actualCoclass_add,actual_local_graded_class_representative,
    actual_local_graded_class_representative,actual_local_graded_class_representative]
  unfold actualLocalAbsoluteGradedCap
  rw [actual_local_graded_add,Preadditive.comp_add]

def actualLocalGradedSupportAdd (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U) (p q : ℕ) :
    supportCohomology Y coeff K p →+
      ((awQChains Y).homology (p+q) ⟶ (awQChains (subsetPair Y U).left).homology q) where
  toFun := actualLocalGradedSupportClass Y K U hK hU inside p q
  map_add' := actual_local_graded_class_add Y K U hK hU inside p q
  map_zero' := by
    have h := actual_local_graded_class_add Y K U hK hU inside p q 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

def actualLocalGradedSupportLinear (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U) (p q : ℕ) :
    supportCohomology Y coeff K p →ₗ[ℚ]
      ((awQChains Y).homology (p+q) ⟶ (awQChains (subsetPair Y U).left).homology q) :=
  (actualLocalGradedSupportAdd Y K U hK hU inside p q).toRatLinearMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

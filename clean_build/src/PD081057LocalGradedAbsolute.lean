import PD081057LocalGradedRefinementV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actual_local_absolute_graded_small (Y : TopCat.{0}) (K U : Set Y)
    (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    HomologicalComplex.homologyMap (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff) (p+q) ≫
      actualLocalAbsoluteGradedCap Y K U hK hU inside p q a ha =
      actualLocalGradedCap Y K U p a ha q := by
  have he : (actualOrdinarySmallIso Y Kᶜ U hK.isOpen_compl hU
      (actual_support_open_cover Y K U inside) (p+q)).hom =
      HomologicalComplex.homologyMap (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff) (p+q) :=
    TauCeti.smallSingularHomologyIso_hom coeff _ _ _ _
  unfold actualLocalAbsoluteGradedCap
  rw [←he,←Category.assoc,Iso.hom_inv_id,Category.id_comp]

theorem actual_local_absolute_graded_support (Y : TopCat.{0}) {K L U : Set Y}
    (h : K ⊆ L) (hK : IsClosed K) (hL : IsClosed L) (hU : IsOpen U) (inside : L ⊆ U)
    (p q : ℕ) (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    actualLocalAbsoluteGradedCap Y K U hK hU (h.trans inside) p q a ha =
    actualLocalAbsoluteGradedCap Y L U hL hU inside p q ((PD05.supportRestrictChain h).f p ≫ a)
      (actual_support_restricted_closed_degree Y h p a ha) := by
  let F := SSet.chainComplexMap (unionSmallDenominator Y Lᶜ U).ι coeff
  have he : (actualOrdinarySmallIso Y Lᶜ U hL.isOpen_compl hU
      (actual_support_open_cover Y L U inside) (p+q)).hom =
      HomologicalComplex.homologyMap F (p+q) :=
    TauCeti.smallSingularHomologyIso_hom coeff _ _ _ _
  have : IsIso (HomologicalComplex.homologyMap F (p+q)) := by rw [←he]; infer_instance
  apply (cancel_epi (HomologicalComplex.homologyMap F (p+q))).mp
  have hf := congrArg (fun f => HomologicalComplex.homologyMap f (p+q))
    (actual_local_small_refinement_forget Y (U:=U) h)
  rw [HomologicalComplex.homologyMap_comp] at hf
  change _ = HomologicalComplex.homologyMap F (p+q) at hf
  rw [←hf,Category.assoc,actual_local_absolute_graded_small,
    actual_local_graded_refinement,hf]
  exact (actual_local_absolute_graded_small Y L U hL hU inside p q _ _).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

import PD081057LocalGradedRepresentatives
import PD081057LocalSupportChain
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

theorem actual_support_restricted_closed_degree (Y : TopCat.{0}) {K L : Set Y} (h : K ⊆ L)
    (p : ℕ) (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    (relQ (subsetPair Y Lᶜ)).d (p+1) p ≫ (PD05.supportRestrictChain h).f p ≫ a = 0 := by
  rw [← Category.assoc,← (PD05.supportRestrictChain h).comm,Category.assoc,ha,comp_zero]

theorem actual_local_graded_refinement (Y : TopCat.{0}) {K L U : Set Y} (h : K ⊆ L)
    (p q : ℕ) (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
    HomologicalComplex.homologyMap (actualLocalSmallRefinement Y (U:=U) h) (p+q) ≫
      actualLocalGradedCap Y K U p a ha q =
    actualLocalGradedCap Y L U p ((PD05.supportRestrictChain h).f p ≫ a)
      (actual_support_restricted_closed_degree Y h p a ha) q := by
  let C := actualLocalSmallChains Y L U
  let C' := actualLocalSmallChains Y K U
  let T := awQChains (subsetPair Y U).left
  let La := fun q => actualLocalCapMap Y L U p q ((PD05.supportRestrictChain h).f p ≫ a)
  let Lb := fun q => actualLocalCapMap Y K U p q a
  have hLa := fun q => actual_local_closed_boundary Y L U p q _
    (actual_support_restricted_closed_degree Y h p a ha)
  have hLb := fun q => actual_local_closed_boundary Y K U p q a ha
  suffices hn : HomologicalComplex.homologyMap (actualLocalSmallRefinement Y (U:=U) h) (p+q) ≫
      actualLocalGradedCap Y K U p a ha q =
      actualLocalGradedCap Y L U p ((PD05.supportRestrictChain h).f p ≫ a)
        (actual_support_restricted_closed_degree Y h p a ha) q ≫
        HomologicalComplex.homologyMap (𝟙 T) q by
    simpa only [T,HomologicalComplex.homologyMap_id,Category.comp_id] using hn
  cases q with
  | zero =>
    change HomologicalComplex.homologyMap _ p ≫ gradedZeroHomologyMap C' T p Lb hLb =
      gradedZeroHomologyMap C T p La hLa ≫ HomologicalComplex.homologyMap _ 0
    unfold gradedZeroHomologyMap
    simp only [Category.assoc]
    apply shortHomology_natural
    change _ = actualLocalCapMap Y L U p 0 ((PD05.supportRestrictChain h).f p ≫ a) ≫ 𝟙 _
    rw [Category.comp_id]
    exact actual_local_support_chain Y h p 0 a
  | succ q =>
    change HomologicalComplex.homologyMap _ (p+(q+1)) ≫ gradedPositiveHomologyMap C' T p Lb hLb q =
      gradedPositiveHomologyMap C T p La hLa q ≫ HomologicalComplex.homologyMap _ (q+1)
    unfold gradedPositiveHomologyMap
    simp only [Category.assoc]
    apply shortHomology_natural
    change _ = actualLocalCapMap Y L U p (q+1) ((PD05.supportRestrictChain h).f p ≫ a) ≫ 𝟙 _
    rw [Category.comp_id]
    exact actual_local_support_chain Y h p (q+1) a
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

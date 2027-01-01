import P040DG11RelativeRepresentatives

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW

theorem absoluteRestriction_is_projection (X : TopCat.{0}) (n : ℕ) (K : Set X) :
    PD06.absoluteRestriction X n K = HomologicalComplex.homologyMap (qSubsetπ Kᶜ) n := by
  unfold PD06.absoluteRestriction
  rw [PD06.absoluteToUnivSupport_is_projection]
  change HomologicalComplex.homologyMap (qSubsetπ ((univ : Set X)ᶜ)) n ≫
    HomologicalComplex.homologyMap (pairChainMap (PD05.supportRestrictPair (subset_univ K))) n = _
  rw [←HomologicalComplex.homologyMap_comp]
  congr 1
  ext i v
  have h := pairπ_natural_f (PD05.supportRestrictPair (subset_univ K)) i
  change (qPush (𝟙 X)).f i ≫ (qSubsetπ Kᶜ).f i =
    (qSubsetπ ((univ : Set X)ᶜ)).f i ≫
      (pairChainMap (PD05.supportRestrictPair (subset_univ K))).f i at h
  simpa [qPush] using ConcreteCategory.congr_hom h.symm v

theorem absolute_cycle_relative (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (c : (awQChains X).X (n+1)) (hc : ((awQChains X).d (n+1) n).hom c = 0) :
    (((qSubsetPair A).chainComplex coeff).d (n+1) n).hom
      (((qSubsetπ A).f (n+1)).hom c) = 0 := by
  have h := ConcreteCategory.congr_hom ((qSubsetπ A).comm (n+1) n) c
  change (((qSubsetPair A).chainComplex coeff).d (n+1) n).hom
    (((qSubsetπ A).f (n+1)).hom c) =
    ((qSubsetπ A).f n).hom (((awQChains X).d (n+1) n).hom c) at h
  rw [h,hc,map_zero]

def absoluteCycleClass (X : TopCat.{0}) (n : ℕ)
    (c : (awQChains X).X (n+1)) (hc : ((awQChains X).d (n+1) n).hom c = 0) :
    (awQChains X).homology (n+1) :=
  ((awQChains X).homologyπ (n+1)).hom ((awQChains X).moduleCatCyclesMk c n (by simp) hc)

theorem absoluteCycleClass_restrict (X : TopCat.{0}) (K : Set X) (n : ℕ)
    (c : (awQChains X).X (n+1)) (hc : ((awQChains X).d (n+1) n).hom c = 0) :
    (PD06.absoluteRestriction X (n+1) K).hom (absoluteCycleClass X n c hc) =
      quotientCycleClass X Kᶜ n c (absolute_cycle_relative X Kᶜ n c hc) := by
  rw [absoluteRestriction_is_projection]
  unfold absoluteCycleClass quotientCycleClass
  exact HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (qSubsetπ Kᶜ) c n (by simp) hc

#print axioms absoluteCycleClass_restrict
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11

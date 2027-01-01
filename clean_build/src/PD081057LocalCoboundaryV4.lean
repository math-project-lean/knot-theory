import PD081057LocalGradedCap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- Both terms are retained, before taking cycles or homology. -/
theorem actual_local_coboundary (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (ell : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff) :
    complexCast (actualLocalSmallChains Y K U) (by omega : p+q+1=(p+1)+q) ≫
      actualLocalCapMap Y K U (p+1) q ((relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ ell) =
      (actualLocalSmallChains Y K U).d (p+q+1) (p+q) ≫ actualLocalCapMap Y K U p q ell -
      ((-1:ℤ)^p) • (actualLocalCapMap Y K U p (q+1) ell ≫
        (awQChains (subsetPair Y U).left).d (q+1) q) := by
  have : Mono ((qPush (subsetPair Y U).hom).f q) :=
    (ModuleCat.mono_iff_injective _).mpr (actual_subspace_chain_injective Y U q)
  apply (cancel_mono ((qPush (subsetPair Y U).hom).f q)).mp
  have hg : (awQChains (subsetPair Y U).left).d (q+1) q ≫ (qPush (subsetPair Y U).hom).f q =
      (qPush (subsetPair Y U).hom).f (q+1) ≫ (awQChains Y).d (q+1) q :=
    ((qPush (subsetPair Y U).hom).comm (q+1) q).symm
  have hs := (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).comm (p+q+1) (p+q)
  have hp := ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplexπ coeff).comm (p+1) p
  change pairπ (subsetPair Y Kᶜ) (p+1) ≫ _ =
    (awQChains Y).d (p+1) p ≫ pairπ (subsetPair Y Kᶜ) p at hp
  have he : (awQChains Y).d (p+1) p ≫ (pairπ (subsetPair Y Kᶜ) p ≫ ell) =
      pairπ (subsetPair Y Kᶜ) (p+1) ≫ ((relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ ell) := by
    rw [←Category.assoc,←hp,Category.assoc]
  have hc := coboundary_cap Y SC20.actual PD01Data.actual PD02Data.actual p q
    (pairπ (subsetPair Y Kᶜ) p ≫ ell)
  rw [he] at hc
  change complexCast (awQChains Y) (by omega : p+q+1=(p+1)+q) ≫ _ = _ at hc
  have ht := complexCast_natural (SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff)
    (by omega : p+q+1=(p+1)+q)
  rw [Preadditive.sub_comp,Preadditive.zsmul_comp]
  simp only [Category.assoc]
  rw [hg]
  simp only [←Category.assoc]
  rw [actualLocalCapMap_readback]
  simp only [Category.assoc,actualLocalCapMap_readback]
  rw [←Category.assoc,←ht,Category.assoc,hc,Preadditive.comp_sub,Preadditive.comp_zsmul]
  simp only [←Category.assoc]
  rw [hs]
  rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

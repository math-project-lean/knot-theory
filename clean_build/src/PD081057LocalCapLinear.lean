import PD081057LocalCapLift
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem actual_subspace_chain_injective (Y : TopCat.{0}) (U : Set Y) (q : ℕ) :
    Function.Injective ((qPush (subsetPair Y U).hom).f q).hom := by
  have hm : Mono (qPush (subsetPair Y U).hom) :=
    PD05.qChainsMap_mono (TopPair.toSSetPair.obj (subsetPair Y U)).hom
  have : Mono ((qPush (subsetPair Y U).hom).f q) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval _ _ q).map
      (qPush (subsetPair Y U).hom)))
  exact (ModuleCat.mono_iff_injective _).mp this

abbrev actualLocalSmallChains (Y : TopCat.{0}) (K U : Set Y) :=
  (unionSmallDenominator Y Kᶜ U).toSSet.chainComplex coeff

/-- The local AW output on an actual small-chain input is unique because the
literal inclusion of singular chains on U is injective. -/
theorem actual_local_cap_existsUnique (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplex coeff).X p ⟶ coeff)
    (b : (actualLocalSmallChains Y K U).X (p+q)) :
    ∃! v : ((TopCat.toSSet.obj (subsetPair Y U).left).chainComplex coeff).X q,
      ((qPush (subsetPair Y U).hom).f q).hom v =
        (PD01Data.actual.cap Y p q (pairπ (subsetPair Y Kᶜ) p ≫ a)).hom
          (((SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).f (p+q)).hom b) := by
  obtain ⟨v,hv⟩ := actual_local_cap_lift Y K U p q a _ ⟨b,rfl⟩
  refine ⟨v,hv,?_⟩
  intro w hw
  exact actual_subspace_chain_injective Y U q (hw.trans hv.symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

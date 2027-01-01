import PD081057OrdinaryTargetJoint
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- A literal small chain for {Kᶜ,U}, capped with the actual relative cochain
supported on K, vanishes in the actual quotient by chains on U. -/
theorem actual_local_cap_quotient_zero (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Y Kᶜ)).chainComplex coeff).X p ⟶ coeff)
    (c : ((TopCat.toSSet.obj Y).chainComplex coeff).X (p+q))
    (small : c ∈ LinearMap.range
      ((SSet.chainComplexMap (unionSmallDenominator Y Kᶜ U).ι coeff).f (p+q)).hom) :
    (pairπ (subsetPair Y U) q).hom
      ((PD01Data.actual.cap Y p q (pairπ (subsetPair Y Kᶜ) p ≫ a)).hom c) = 0 := by
  obtain ⟨b,rfl⟩ := small
  have h := union_denominator_cap_zero Y Kᶜ U SC20.actual
    PD01Data.actual PD02Data.actual p q a
  have he := ConcreteCategory.congr_hom h b
  exact he
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

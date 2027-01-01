import PD081057PhysicalCompactCapV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD02Reentry1012

/-- Actual PD02 sign on ONE closed absolute chain. This is not yet a statement
about the chosen connecting morphism of either long exact sequence. -/
theorem actual_closed_cycle_cap_sign (X : TopCat.{0}) (p q : ℕ)
    (a : (awQChains X).X p ⟶ coeff) (c : (awQChains X).X (p+q+1))
    (hc : (awQChains X).d (p+q+1) (p+q) c = 0) :
    (awQChains X).d (q+1) q (PD01Data.actual.cap X p (q+1) a c) =
      ((-1:ℤ)^(p+1)) • (PD01Data.actual.cap X (p+1) q ((awQChains X).d (p+1) p ≫ a)
        (chainCast X (by omega : p+q+1=(p+1)+q) c)) := by
  have h := ConcreteCategory.congr_hom (PD02Data.actual.boundary X p q a) c
  change (awQChains X).d (q+1) q (PD01Data.actual.cap X p (q+1) a c) =
    ((-1:ℤ)^p) • (PD01Data.actual.cap X p q a ((awQChains X).d (p+q+1) (p+q) c) -
      PD01Data.actual.cap X (p+1) q ((awQChains X).d (p+1) p ≫ a)
        (chainCast X (by omega : p+q+1=(p+1)+q) c)) at h
  simpa only [hc,map_zero,zero_sub,smul_neg,pow_succ,mul_neg,mul_one,neg_smul] using h

theorem actual_absolute_four_cycle (X : TopCat.{0}) (v : (awQChains X).homology 4) :
    ∃ c : (awQChains X).X 4, ∃ hc : (awQChains X).d 4 3 c = 0,
      (awQChains X).homologyπ 4 ((awQChains X).moduleCatCyclesMk c 3 (by simp) hc) = v ∧
      ∀ (T : ModuleCat.{0} ℚ) (a : (awQChains X).X 3 ⟶ T), a ((awQChains X).d 4 3 c) = 0 := by
  obtain ⟨c,hc,hv⟩ := (awQChains X).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) v
  refine ⟨c,hc,hv,?_⟩
  intro T a
  rw [hc]
  exact map_zero a.hom
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

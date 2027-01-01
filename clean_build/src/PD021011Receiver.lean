import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD01
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1011
open DG01 DG01.RationalCap
/-- The original all-degree naturality obligation consumes the canonical PD01 map. -/
theorem cap_natural (D : SC20Data) (P : PD01Data D) {X Y : TopCat.{0}}
 (f : X ⟶ Y) (p q : ℕ) (A : (awQChains Y).X p ⟶ coeff) :
 (qPush f).f (p+q) ≫ P.cap Y p q A =
 P.cap X p q ((qPush f).f p ≫ A) ≫ (qPush f).f q := by
 rw [P.cap_eq, P.cap_eq]
 exact rationalAWChains_natural f p q A

/-- Concrete accepted-SC20 to canonical-PD01 application, no independent carrier choice. -/
theorem original_cap_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
 (A : (awQChains Y).X p ⟶ coeff) :
 (qPush f).f (p+q) ≫ PD01Data.actual.cap Y p q A =
 PD01Data.actual.cap X p q ((qPush f).f p ≫ A) ≫ (qPush f).f q :=
 cap_natural SC20.actual PD01Data.actual f p q A
#print axioms original_cap_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD02Reentry1011

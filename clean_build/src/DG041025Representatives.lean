import DG041025Joint
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025
open DG01 DG01.RationalCap PD03Reentry1024

/-- Simultaneous changes of the actual relative cocycle and the FULL-union
relative cycle. No chosen Thom class or fundamental cycle is an assumption. -/
def BothRepresentatives (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L)
    (p q : ℕ) : Prop :=
  ∀ (a b : ((qSubsetPair Kᶜ).chainComplex coeff).X p ⟶ coeff)
    (ha : ((qSubsetPair Kᶜ).chainComplex coeff).d (p+1) p ≫ a=0)
    (hb : ((qSubsetPair Kᶜ).chainComplex coeff).d (p+1) p ≫ b=0),
    CochainEquivalent ((qSubsetPair Kᶜ).chainComplex coeff) p a b →
    ∀ {T : ModuleCat.{0} ℚ} (x y : T ⟶ (awQChains Y).X (p+q))
    (hx : (x ≫ degreeπ (fullUnionPair Y Kᶜ Lᶜ) (p+q)) ≫ ((fullUnionPair Y Kᶜ Lᶜ).chainComplex coeff).d (p+q) (p+q-1)=0)
    (hy : (y ≫ degreeπ (fullUnionPair Y Kᶜ Lᶜ) (p+q)) ≫ ((fullUnionPair Y Kᶜ Lᶜ).chainComplex coeff).d (p+q) (p+q-1)=0)
    (w : T ⟶ (awQChains Y).X (p+q+1))
    (v : T ⟶ ((fullUnionPair Y Kᶜ Lᶜ).left.chainComplex coeff).X (p+q)),
    x = y + w ≫ (awQChains Y).d (p+q+1) (p+q) + v ≫ fullDenominatorInclusion Y Kᶜ Lᶜ (p+q) →
    cycleClass ((fullUnionPair Y Kᶜ Lᶜ).chainComplex coeff) (p+q) (x ≫ degreeπ (fullUnionPair Y Kᶜ Lᶜ) (p+q)) hx ≫
      publicHomologyCap Y Kᶜ Lᶜ D C S p a ha hK.isOpen_compl hL.isOpen_compl q =
    cycleClass ((fullUnionPair Y Kᶜ Lᶜ).chainComplex coeff) (p+q) (y ≫ degreeπ (fullUnionPair Y Kᶜ Lᶜ) (p+q)) hy ≫
      publicHomologyCap Y Kᶜ Lᶜ D C S p b hb hK.isOpen_compl hL.isOpen_compl q

theorem both_representatives (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Q : PD03Data D C S) (Y : TopCat.{0}) (K L : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (p q : ℕ) :
    BothRepresentatives D C S Y K L hK hL p q := by
  intro a b ha hb hab T x y hx hy w v hxy
  have hc := (Q.pair Y Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl).cochains p q a b ha hb hab
  have hz := (Q.pair Y Kᶜ Lᶜ hK.isOpen_compl hL.isOpen_compl).full_chains p q a ha x y hx hy w v hxy
  exact hz.trans (congrArg (fun f => cycleClass ((fullUnionPair Y Kᶜ Lᶜ).chainComplex coeff)
    (p+q) (y ≫ degreeπ (fullUnionPair Y Kᶜ Lᶜ) (p+q)) hy ≫ f) hc)

/-- Literal closed-support pair used in the normal applications. -/
theorem source_pair (Y : TopCat.{0}) (K L : Set Y) :
    fullUnionPair Y Kᶜ Lᶜ = qSubsetPair (K∩L)ᶜ :=
  DG04Reentry1024.original_support_pair Y K L
#print axioms both_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025

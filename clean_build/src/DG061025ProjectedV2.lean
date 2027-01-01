import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG04
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025
open DG01 DG01.RationalCap PD03Reentry1024
def ProjectedBothRepresentatives (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L)
    (p q : ℕ) {N : ModuleCat.{0} ℚ}
    (out : ((qSubsetPair Lᶜ).chainComplex coeff).homology q ⟶ N) : Prop :=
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
      publicHomologyCap Y Kᶜ Lᶜ D C S p a ha hK.isOpen_compl hL.isOpen_compl q ≫ out =
    cycleClass ((fullUnionPair Y Kᶜ Lᶜ).chainComplex coeff) (p+q) (y ≫ degreeπ (fullUnionPair Y Kᶜ Lᶜ) (p+q)) hy ≫
      publicHomologyCap Y Kᶜ Lᶜ D C S p b hb hK.isOpen_compl hL.isOpen_compl q ≫ out

theorem projected_both (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L)
    (p q : ℕ) (h : BothRepresentatives D C S Y K L hK hL p q)
    {N : ModuleCat.{0} ℚ} (out : ((qSubsetPair Lᶜ).chainComplex coeff).homology q ⟶ N) :
    ProjectedBothRepresentatives D C S Y K L hK hL p q out := by
  intro a b ha hb hab T x y hx hy w v hxy
  have e := h a b ha hb hab x y hx hy w v hxy
  simpa only [Category.assoc] using congrArg (fun f => f ≫ out) e

def firstProjection (Y : TopCat.{0}) : TopCat.of (Y × Y) ⟶ Y :=
  TopCat.ofHom ⟨Prod.fst,continuous_fst⟩

theorem firstProjection_complement (Y : TopCat.{0}) (C : Set Y) :
    MapsTo (firstProjection Y) ((Prod.fst : Y × Y → Y) ⁻¹' C)ᶜ Cᶜ := by
  intro z hz
  exact hz

/-- The literal first-coordinate map of original relative singular homology. -/
def firstSupportHomology (Y : TopCat.{0}) (C : Set Y) (r : ℕ) :
    ((qSubsetPair ((Prod.fst : Y × Y → Y) ⁻¹' C)ᶜ).chainComplex coeff).homology r ⟶
      ((qSubsetPair Cᶜ).chainComplex coeff).homology r :=
  HomologicalComplex.homologyMap (subsetChainsMap (firstProjection Y) (firstProjection_complement Y C)) r

#print axioms projected_both
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1025

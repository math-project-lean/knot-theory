import PD031024PublicCapNaturalityV2
import PD031024CochainRepresentativesV2
import PD031024RelativeRepresentativesV2
import PD031024LiteralQuotientIso
import PD031024FullRelativeRepresentativesV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap

structure UnionCapCertificate (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Y : TopCat.{0}) (A B : Set Y) (hA : IsOpen A) (hB : IsOpen B) : Prop where
  denominator : ∀ k, LinearMap.range ((SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f k).hom = sumSubspace Y A B k
  quotient_cap : ∀ p q (a : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff),
    (literalSumQuotientIso Y A B (p+q)).inv ≫ unionCap Y A B D C S p q a = sumCap Y A B D C S p q a
  public_inverse : ∀ k, (publicUnionHomologyIso Y A B hA hB k).inv ≫
    HomologicalComplex.homologyMap (SSetPair.chainComplexMap (publicUnionComparison Y A B) coeff) k = 𝟙 _
  comparison : ∀ p q (a : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
    (ha : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ a=0),
    HomologicalComplex.homologyMap (SSetPair.chainComplexMap (publicUnionComparison Y A B) coeff) (p+q) ≫
      publicHomologyCap Y A B D C S p a ha hA hB q = smallHomologyCap Y A B D C S p a ha q
  cochains : ∀ p q (a b : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
    (ha : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ a=0)
    (hb : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ b=0),
    CochainEquivalent ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff) p a b →
    publicHomologyCap Y A B D C S p a ha hA hB q = publicHomologyCap Y A B D C S p b hb hA hB q
  chains : ∀ p q (a : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
    (ha : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ a=0)
    {T : ModuleCat.{0} ℚ} (x y : T ⟶ (awQChains Y).X (p+q))
    (hx : (x ≫ degreeπ (fullUnionPair Y A B) (p+q)) ≫ ((fullUnionPair Y A B).chainComplex coeff).d (p+q) (p+q-1)=0)
    (hy : (y ≫ degreeπ (fullUnionPair Y A B) (p+q)) ≫ ((fullUnionPair Y A B).chainComplex coeff).d (p+q) (p+q-1)=0)
    (w : T ⟶ (awQChains Y).X (p+q+1))
    (v : T ⟶ ((unionSmallDenominator Y A B).toSSet.chainComplex coeff).X (p+q)),
    x = y + w ≫ (awQChains Y).d (p+q+1) (p+q) + v ≫ (SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f (p+q) →
    cycleClass ((fullUnionPair Y A B).chainComplex coeff) (p+q) (x ≫ degreeπ (fullUnionPair Y A B) (p+q)) hx ≫ publicHomologyCap Y A B D C S p a ha hA hB q =
    cycleClass ((fullUnionPair Y A B).chainComplex coeff) (p+q) (y ≫ degreeπ (fullUnionPair Y A B) (p+q)) hy ≫ publicHomologyCap Y A B D C S p a ha hA hB q
  full_chains : ∀ p q (a : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
    (ha : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ a=0)
    {T : ModuleCat.{0} ℚ} (x y : T ⟶ (awQChains Y).X (p+q))
    (hx : (x ≫ degreeπ (fullUnionPair Y A B) (p+q)) ≫ ((fullUnionPair Y A B).chainComplex coeff).d (p+q) (p+q-1)=0)
    (hy : (y ≫ degreeπ (fullUnionPair Y A B) (p+q)) ≫ ((fullUnionPair Y A B).chainComplex coeff).d (p+q) (p+q-1)=0)
    (w : T ⟶ (awQChains Y).X (p+q+1))
    (v : T ⟶ ((fullUnionPair Y A B).left.chainComplex coeff).X (p+q)),
    x = y + w ≫ (awQChains Y).d (p+q+1) (p+q) + v ≫ fullDenominatorInclusion Y A B (p+q) →
    cycleClass ((fullUnionPair Y A B).chainComplex coeff) (p+q) (x ≫ degreeπ (fullUnionPair Y A B) (p+q)) hx ≫ publicHomologyCap Y A B D C S p a ha hA hB q =
    cycleClass ((fullUnionPair Y A B).chainComplex coeff) (p+q) (y ≫ degreeπ (fullUnionPair Y A B) (p+q)) hy ≫ publicHomologyCap Y A B D C S p a ha hA hB q

theorem unionCapCertificate (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Y : TopCat.{0}) (A B : Set Y) (hA : IsOpen A) (hB : IsOpen B) :
    UnionCapCertificate D C S Y A B hA hB where
  denominator := denominator_range_eq_sum Y A B
  quotient_cap := sumCap_actual_readback Y A B D C S
  public_inverse := public_inverse_then_comparison Y A B hA hB
  comparison := fun p q a ha => publicHomologyCap_comparison Y A B D C S p a ha hA hB q
  cochains := publicHomologyCap_cochain_representatives Y A B D C S hA hB
  chains := publicHomologyCap_chain_representatives Y A B D C S hA hB
  full_chains := publicHomologyCap_full_chain_representatives Y A B D C S hA hB

/-- Naturality is a theorem for actual maps of the two subsets, not supplied cap equations. -/
def NaturalCapLaw (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) : Prop :=
  ∀ {Y Z : TopCat.{0}} {A B : Set Y} {A' B' : Set Z}
    (f : Y ⟶ Z) (hA : MapsTo f A A') (hB : MapsTo f B B')
    (oA : IsOpen A) (oB : IsOpen B) (oA' : IsOpen A') (oB' : IsOpen B')
    (p q : ℕ) (a : ((TopPair.toSSetPair.obj (subsetPair Z A')).chainComplex coeff).X p ⟶ coeff)
    (ha : ((TopPair.toSSetPair.obj (subsetPair Z A')).chainComplex coeff).d (p+1) p ≫ a=0),
    HomologicalComplex.homologyMap (SSetPair.chainComplexMap (unionFullMap f hA hB) coeff) (p+q) ≫
      publicHomologyCap Z A' B' D C S p a ha oA' oB' q =
    publicHomologyCap Y A B D C S p ((subsetChainsMap f hA).f p ≫ a) (pullback_closed f hA p a ha) oA oB q ≫
      HomologicalComplex.homologyMap (subsetChainsMap f hB) q

theorem naturalCapLaw (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) : NaturalCapLaw D C S :=
  fun f hA hB oA oB oA' oB' p q a ha => publicHomologyCap_natural f hA hB D C S p a ha oA oB oA' oB' q
#print axioms unionCapCertificate
#print axioms naturalCapLaw
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

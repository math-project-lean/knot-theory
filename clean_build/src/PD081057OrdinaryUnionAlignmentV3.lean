import PD081057UnionRowMapV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap

def actualAmbientSmallUnionHomologyIso (Y : TopCat.{0}) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    (actualOrdinarySmallRow Y U V).X₃.homology n ≅
      (awQChains (actualUnionTop Y U V)).homology n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso
    (actualUnionSmallChainIso Y U V)).trans
      (actualOrdinarySmallIso (actualUnionTop Y U V) (actualUnionLeft Y U V)
        (actualUnionRight Y U V) (hU.preimage continuous_subtype_val)
        (hV.preimage continuous_subtype_val) (actual_union_cover Y U V) n)

theorem actual_union_row_boundary_natural (Y : TopCat.{0}) (U V : Set Y) (q : ℕ) :
    (actual_ordinary_small_exact Y U V).δ (q+1) q (by simp) ≫
      HomologicalComplex.homologyMap (qPush (actualUnionIntersectionIso Y U V).inv) q =
    HomologicalComplex.homologyMap (actualUnionSmallChainIso Y U V).hom (q+1) ≫
      (actual_ordinary_small_exact (actualUnionTop Y U V) (actualUnionLeft Y U V)
        (actualUnionRight Y U V)).δ (q+1) q (by simp) := by
  exact HomologicalComplex.HomologySequence.δ_naturality (actualUnionRowMap Y U V)
    (actual_ordinary_small_exact Y U V)
    (actual_ordinary_small_exact (actualUnionTop Y U V) (actualUnionLeft Y U V)
      (actualUnionRight Y U V)) (q+1) q (by simp)

/-- Exact comparison with the previously fixed ordinary H(U∪V)→H(U∩V)
boundary. This does not replace that boundary by ambient H(Y). -/
theorem actual_ordinary_union_alignment (Y : TopCat.{0}) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    (actualAmbientSmallUnionHomologyIso Y U V hU hV (q+1)).hom ≫
      actualOpenOrdinaryBoundary Y U V hU hV q =
        (actual_ordinary_small_exact Y U V).δ (q+1) q (by simp) := by
  have hid : HomologicalComplex.homologyMap (qPush (actualUnionIntersectionIso Y U V).inv) q ≫
      HomologicalComplex.homologyMap (qPush (actualUnionIntersectionIso Y U V).hom) q = 𝟙 _ :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) q).mapIso
      (actualUnionQFunctor.mapIso (TopCat.toSSet.mapIso (actualUnionIntersectionIso Y U V)))).inv_hom_id
  have hn := actual_union_row_boundary_natural Y U V q
  unfold actualAmbientSmallUnionHomologyIso actualOpenOrdinaryBoundary actualOrdinaryBoundary
  simp only [Iso.trans_hom,Functor.mapIso_hom,Category.assoc,Iso.hom_inv_id_assoc]
  change HomologicalComplex.homologyMap (actualUnionSmallChainIso Y U V).hom (q+1) ≫
    (actual_ordinary_small_exact (actualUnionTop Y U V) (actualUnionLeft Y U V)
      (actualUnionRight Y U V)).δ (q+1) q (by simp) ≫
    HomologicalComplex.homologyMap (qPush (actualUnionIntersectionIso Y U V).hom) q = _
  rw [←Category.assoc,←hn,Category.assoc,hid]
  exact Category.comp_id _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

import PD031024CapNaturalityV2
import PD031024ShortNaturalityV3
import PD031024HomologyCapV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable {Y Z : TopCat.{0}} {A B : Set Y} {A' B' : Set Z}
variable (f : Y ⟶ Z) (hA : MapsTo f A A') (hB : MapsTo f B B')
variable (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
variable (p : ℕ) (a : ((TopPair.toSSetPair.obj (subsetPair Z A')).chainComplex coeff).X p ⟶ coeff)
variable (ha : ((TopPair.toSSetPair.obj (subsetPair Z A')).chainComplex coeff).d (p+1) p ≫ a = 0)

include ha

theorem pullback_closed :
    ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ ((subsetChainsMap f hA).f p ≫ a) = 0 := by
  rw [← Category.assoc,← (subsetChainsMap f hA).comm (p+1) p,Category.assoc,ha,comp_zero]

theorem smallHomologyCap_natural (q : ℕ) :
    HomologicalComplex.homologyMap (SSetPair.chainComplexMap (unionSmallMap f hA hB) coeff) (p+q) ≫
      smallHomologyCap Z A' B' D C S p a ha q =
    smallHomologyCap Y A B D C S p ((subsetChainsMap f hA).f p ≫ a) (pullback_closed f hA p a ha) q ≫
      HomologicalComplex.homologyMap (subsetChainsMap f hB) q := by
  let K := (unionSmallPair Y A B).chainComplex coeff
  let K' := (unionSmallPair Z A' B').chainComplex coeff
  let T := (TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff
  let T' := (TopPair.toSSetPair.obj (subsetPair Z B')).chainComplex coeff
  let L := fun q => unionCap Y A B D C S p q ((subsetChainsMap f hA).f p ≫ a)
  let L' := fun q => unionCap Z A' B' D C S p q a
  have hL := fun q => unionCap_boundary Y A B D C S p q ((subsetChainsMap f hA).f p ≫ a) (pullback_closed f hA p a ha)
  have hL' := fun q => unionCap_boundary Z A' B' D C S p q a ha
  cases q with
  | zero =>
    change HomologicalComplex.homologyMap _ p ≫ gradedZeroHomologyMap K' T' p L' hL' =
      gradedZeroHomologyMap K T p L hL ≫ HomologicalComplex.homologyMap _ 0
    unfold gradedZeroHomologyMap
    simp only [Category.assoc]
    apply shortHomology_natural
    exact unionCap_natural f hA hB D C S p 0 a
  | succ q =>
    change HomologicalComplex.homologyMap _ (p+(q+1)) ≫ gradedPositiveHomologyMap K' T' p L' hL' q =
      gradedPositiveHomologyMap K T p L hL q ≫ HomologicalComplex.homologyMap _ (q+1)
    unfold gradedPositiveHomologyMap
    simp only [Category.assoc]
    apply shortHomology_natural
    exact unionCap_natural f hA hB D C S p (q+1) a

/-- Actual map-of-pairs projection formula on the public union-relative homology. -/
theorem publicHomologyCap_natural (oA : IsOpen A) (oB : IsOpen B)
    (oA' : IsOpen A') (oB' : IsOpen B') (q : ℕ) :
    HomologicalComplex.homologyMap (SSetPair.chainComplexMap (unionFullMap f hA hB) coeff) (p+q) ≫
      publicHomologyCap Z A' B' D C S p a ha oA' oB' q =
    publicHomologyCap Y A B D C S p ((subsetChainsMap f hA).f p ≫ a) (pullback_closed f hA p a ha) oA oB q ≫
      HomologicalComplex.homologyMap (subsetChainsMap f hB) q := by
  unfold publicHomologyCap
  rw [← Category.assoc,public_inverse_natural f hA hB oA oB oA' oB',Category.assoc,
    smallHomologyCap_natural f hA hB D C S p a ha,← Category.assoc]
#print axioms publicHomologyCap_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024

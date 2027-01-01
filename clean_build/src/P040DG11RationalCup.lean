import P040DG11CrossCapBasis
import DG07CapCupReadback

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap DG07 SC20Actual SC22 SC24 TE03.PureAW

theorem rationalCochain_ext_values (X : TopCat.{0}) (k : ℕ)
    {a b : qCochain (TopCat.toSSet.obj X) k}
    (h : ∀ s, qValue _ k a s = qValue _ k b s) : a = b := by
  apply shuffleOriginalChainHom_ext_units X k
  intro s
  apply ULift.ext
  exact h s

theorem rationalValueCochain_injective (X : TopCat.{0}) (k : ℕ) :
    Function.Injective (rationalValueCochain X k) := by
  intro a b h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ULift.ext
  have hz := ConcreteCategory.congr_hom h z
  change ((a.hom z).down : ℂ) = ((b.hom z).down : ℂ) at hz
  exact_mod_cast hz

/-- The rational AW cup is precisely evaluation after the original cap. -/
def rationalCup (X : TopCat.{0}) (p q : ℕ)
    (a : qCochain (TopCat.toSSet.obj X) p) (b : qCochain (TopCat.toSSet.obj X) q) :
    qCochain (TopCat.toSSet.obj X) (p+q) := rationalAWChains X p q a ≫ b

theorem rationalCup_value (X : TopCat.{0}) (p q : ℕ)
    (a : qCochain (TopCat.toSSet.obj X) p) (b : qCochain (TopCat.toSSet.obj X) q)
    (s : originalSimplex X (p+q)) :
    qValue _ (p+q) (rationalCup X p q a b) s =
      qValue _ p a (selectedSimplex X s (DG01.awFront p q)) *
        qValue _ q b (selectedSimplex X s (DG01.awBack p q)) := by
  change rationalCoefficientValue (b.hom ((rationalAWChains X p q a).hom (originalUnit X s))) = _
  rw [rationalAW_unit,map_smul,map_smul]
  rfl

theorem rationalCup_cast (X : TopCat.{0}) (p q : ℕ)
    (a : qCochain (TopCat.toSSet.obj X) p) (b : qCochain (TopCat.toSSet.obj X) q) :
    rationalValueCochain X (p+q) (rationalCup X p q a b) =
      awCup (TopCat.toSSet.obj X) p q (rationalValueCochain X p a) (rationalValueCochain X q b) :=
  rationalAW_complexCup X p q a (rationalValueCochain X q b)

theorem rationalCup_closed (X : TopCat.{0}) (p q : Fin 5)
    (a : qCochain (TopCat.toSSet.obj X) p.val) (b : qCochain (TopCat.toSSet.obj X) q.val)
    (ha : (awQChains X).d (p.val+1) p.val ≫ a = 0)
    (hb : (awQChains X).d (q.val+1) q.val ≫ b = 0) :
    (awQChains X).d (p.val+q.val+1) (p.val+q.val) ≫ rationalCup X p.val q.val a b = 0 := by
  apply rationalValueCochain_injective X (p.val+q.val+1)
  change ((awQChains X).d (p.val+q.val+1) (p.val+q.val) ≫ rationalCup X p.val q.val a b) ≫
    PD12.originalRationalValueCast = (0 : _ ⟶ coeff) ≫ PD12.originalRationalValueCast
  rw [zero_comp,Category.assoc]
  change (awQChains X).d (p.val+q.val+1) (p.val+q.val) ≫
      rationalValueCochain X (p.val+q.val) (rationalCup X p.val q.val a b) = 0
  rw [rationalCup_cast]
  exact finiteCup_closed _ p q _ _ (rationalValueCochain_closed X p.val a ha)
    (rationalValueCochain_closed X q.val b hb)

def rationalPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (a : qCochain (TopCat.toSSet.obj Y) k) : qCochain (TopCat.toSSet.obj X) k :=
  (originalChainPush f).f k ≫ a

theorem rationalPullback_value {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (a : qCochain (TopCat.toSSet.obj Y) k) (s : originalSimplex X k) :
    qValue _ k (rationalPullback f k a) s = qValue _ k a (mapOriginalSimplex f s) := by
  change rationalCoefficientValue (a.hom ((originalChainPush f).f k (originalUnit X s))) = _
  rw [originalChainPush_unit]
  rfl

theorem rationalPullback_closed {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (a : qCochain (TopCat.toSSet.obj Y) k) (ha : (awQChains Y).d (k+1) k ≫ a = 0) :
    (awQChains X).d (k+1) k ≫ rationalPullback f k a = 0 := by
  unfold rationalPullback
  rw [←Category.assoc,←(originalChainPush f).comm (k+1) k,Category.assoc,ha,comp_zero]

theorem rationalCross22_cup (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2) :
    rationalCross22 X Y a b = rationalCup (actualProduct X Y) 2 2
      (rationalPullback (actualProductFst X Y) 2 a)
      (rationalPullback (actualProductSnd X Y) 2 b) := by
  apply rationalCochain_ext_values _ 4
  intro s
  rw [rationalCross22_value,rationalCup_value (actualProduct X Y) 2 2,
    rationalPullback_value,rationalPullback_value,
    mapOriginalSimplex_select,mapOriginalSimplex_select]

theorem rationalCross22_closed (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : (awQChains X).d 3 2 ≫ a = 0) (hb : (awQChains Y).d 3 2 ≫ b = 0) :
    (awQChains (actualProduct X Y)).d 5 4 ≫ rationalCross22 X Y a b = 0 := by
  rw [rationalCross22_cup]
  exact rationalCup_closed _ 2 2 _ _ (rationalPullback_closed _ 2 a ha)
    (rationalPullback_closed _ 2 b hb)

#print axioms rationalCross22_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11

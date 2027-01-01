import P040DG11RationalCup
import P040DG11NormalizedClass

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW

theorem rationalCup_sub_left (X : TopCat.{0}) (p q : ℕ)
    (a a' : qCochain (TopCat.toSSet.obj X) p) (b : qCochain (TopCat.toSSet.obj X) q) :
    rationalCup X p q (a-a') b = rationalCup X p q a b - rationalCup X p q a' b := by
  unfold rationalCup
  rw [aw_sub,Preadditive.sub_comp]

theorem rationalCup_sub_right (X : TopCat.{0}) (p q : ℕ)
    (a : qCochain (TopCat.toSSet.obj X) p) (b b' : qCochain (TopCat.toSSet.obj X) q) :
    rationalCup X p q a (b-b') = rationalCup X p q a b - rationalCup X p q a b' := by
  unfold rationalCup
  rw [Preadditive.comp_sub]

theorem rationalCup_coboundary_left (X : TopCat.{0})
    (u : qCochain (TopCat.toSSet.obj X) 1) (b : qCochain (TopCat.toSSet.obj X) 2)
    (hb : (awQChains X).d 3 2 ≫ b = 0) :
    (awQChains X).d 4 3 ≫ rationalCup X 1 2 u b =
      rationalCup X 2 2 ((awQChains X).d 2 1 ≫ u) b := by
  unfold rationalCup
  rw [←Category.assoc,awLeibniz12,Preadditive.sub_comp,Category.assoc,hb,comp_zero,sub_zero]

theorem rationalCup_coboundary_right (X : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (v : qCochain (TopCat.toSSet.obj X) 1)
    (ha : (awQChains X).d 3 2 ≫ a = 0) :
    (awQChains X).d 4 3 ≫ rationalCup X 2 1 a v =
      rationalCup X 2 2 a ((awQChains X).d 2 1 ≫ v) := by
  unfold rationalCup
  rw [←Category.assoc,awLeibniz21,ha]
  simp only [rationalAWChains_zero,zero_add,Category.assoc]

/-- The exact cochain primitive for changing both degree-two inputs.
This identity is in the original rational cochain complex. -/
theorem rationalCup_change22 (X : TopCat.{0})
    (a a' b b' : qCochain (TopCat.toSSet.obj X) 2)
    (u v : qCochain (TopCat.toSSet.obj X) 1)
    (ha' : (awQChains X).d 3 2 ≫ a' = 0) (hb : (awQChains X).d 3 2 ≫ b = 0)
    (hu : (awQChains X).d 2 1 ≫ u = a-a')
    (hv : (awQChains X).d 2 1 ≫ v = b-b') :
    (awQChains X).d 4 3 ≫ (rationalCup X 1 2 u b + rationalCup X 2 1 a' v) =
      rationalCup X 2 2 a b - rationalCup X 2 2 a' b' := by
  rw [Preadditive.comp_add,rationalCup_coboundary_left X u b hb,
    rationalCup_coboundary_right X a' v ha',hu,hv,rationalCup_sub_left,rationalCup_sub_right]
  abel

theorem rationalPullback_normalized_difference {X Y : TopCat.{0}} (f : X ⟶ Y)
    (a : qCochain (TopCat.toSSet.obj Y) 2) :
    (awQChains X).d 2 1 ≫ rationalPullback f 1 (normalizationPrimitive (TopCat.toSSet.obj Y) a) =
      rationalPullback f 2 a - rationalPullback f 2 (normalizedTwo (TopCat.toSSet.obj Y) a) := by
  unfold rationalPullback normalizedTwo
  rw [←Category.assoc,←(originalChainPush f).comm 2 1,Category.assoc,Preadditive.comp_sub]
  abel

def crossNormalizationPrimitive (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2) :
    qCochain (TopCat.toSSet.obj (actualProduct X Y)) 3 :=
  rationalCup (actualProduct X Y) 1 2
    (rationalPullback (actualProductFst X Y) 1 (normalizationPrimitive _ a))
    (rationalPullback (actualProductSnd X Y) 2 b) +
  rationalCup (actualProduct X Y) 2 1
    (rationalPullback (actualProductFst X Y) 2 (normalizedTwo _ a))
    (rationalPullback (actualProductSnd X Y) 1 (normalizationPrimitive _ b))

/-- Actual external products of the original and explicitly normalized
cocycles differ by this displayed coboundary, with the same ordered factors. -/
theorem rationalCross22_normalization_gauge (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : (awQChains X).d 3 2 ≫ a = 0) (hb : (awQChains Y).d 3 2 ≫ b = 0) :
    (awQChains (actualProduct X Y)).d 4 3 ≫ crossNormalizationPrimitive X Y a b =
      rationalCross22 X Y a b - rationalCross22 X Y (normalizedTwo _ a) (normalizedTwo _ b) := by
  rw [rationalCross22_cup,rationalCross22_cup]
  exact rationalCup_change22 _ _ _ _ _ _ _
    (rationalPullback_closed _ 2 _ (normalizedTwo_closed _ a ha))
    (rationalPullback_closed _ 2 b hb)
    (rationalPullback_normalized_difference _ a) (rationalPullback_normalized_difference _ b)

#print axioms rationalCross22_normalization_gauge
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11

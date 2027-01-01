import DG07CapCupReadback
import DG07RelativeCrossSupport
import P040DG11Kronecker

/-! The actual AW cross/cup on every pair of homogeneous degrees adding
to two, and its ordinary homotopy and Kronecker evaluation laws. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaCup
open DG01 DG01.RationalCap DG07 SC20Actual SC22 SC24

theorem degreeTwoSum (p : Fin 3) : p.val + (2-p.val) = 2 := by omega

def degreeTwoCup (S : SSet.{0}) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val)) : Cochain S 2 :=
  (degreeTwoSum p) ▸ awCup S p.val (2-p.val) a b

def degreeTwoCross (Y : TopCat.{0}) (p : Fin 3)
    (a : Cochain (TopCat.toSSet.obj Y) p.val)
    (b : Cochain (TopCat.toSSet.obj Y) (2-p.val)) :
    Cochain (TopCat.toSSet.obj (TopCat.of (Y × Y))) 2 :=
  (degreeTwoSum p) ▸ cochainPullback (ordinaryProductSimplices Y) (p.val+(2-p.val))
    (actualCrossCup (TopCat.toSSet.obj Y) p.val (2-p.val) a b)

theorem degreeTwoCup_closed (S : SSet.{0}) (p : Fin 3)
    (a : Cochain S p.val) (b : Cochain S (2-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (2-p.val) b = 0) :
    cochainD S 2 (degreeTwoCup S p a b) = 0 := by
  fin_cases p
  · exact finiteCup_closed S 0 2 a b ha hb
  · exact finiteCup_closed S 1 1 a b ha hb
  · exact finiteCup_closed S 2 0 a b ha hb

theorem actualCrossCup_closed_small (S : SSet.{0}) (p q : Fin 5)
    (a : Cochain S p.val) (b : Cochain S q.val)
    (ha : cochainD S p.val a = 0) (hb : cochainD S q.val b = 0) :
    cochainD (productSSet S) (p.val+q.val) (actualCrossCup S p.val q.val a b) = 0 :=
  finiteCup_closed (productSSet S) p q _ _
    (cochainPullback_closed _ _ a ha) (cochainPullback_closed _ _ b hb)

theorem degreeTwoCross_closed (Y : TopCat.{0}) (p : Fin 3)
    (a : Cochain (TopCat.toSSet.obj Y) p.val)
    (b : Cochain (TopCat.toSSet.obj Y) (2-p.val))
    (ha : cochainD _ p.val a = 0) (hb : cochainD _ (2-p.val) b = 0) :
    cochainD _ 2 (degreeTwoCross Y p a b) = 0 := by
  fin_cases p
  · exact cochainPullback_closed _ 2 _ (actualCrossCup_closed_small _ 0 2 a b ha hb)
  · exact cochainPullback_closed _ 2 _ (actualCrossCup_closed_small _ 1 1 a b ha hb)
  · exact cochainPullback_closed _ 2 _ (actualCrossCup_closed_small _ 2 0 a b ha hb)

def pairMap {X Y : TopCat.{0}} (f g : X ⟶ Y) : X ⟶ TopCat.of (Y × Y) :=
  TopCat.ofHom (f.hom.prodMk g.hom)

theorem cross_pair_pullback {X Y : TopCat.{0}} (f g : X ⟶ Y) (p q : ℕ)
    (a : Cochain (TopCat.toSSet.obj Y) p) (b : Cochain (TopCat.toSSet.obj Y) q) :
    cochainPullback (TopCat.toSSet.map (pairMap f g)) (p+q)
      (cochainPullback (ordinaryProductSimplices Y) (p+q)
        (actualCrossCup (TopCat.toSSet.obj Y) p q a b)) =
      awCup (TopCat.toSSet.obj X) p q
        (cochainPullback (TopCat.toSSet.map f) p a)
        (cochainPullback (TopCat.toSSet.map g) q b) := by
  apply SC28ComplexPairing.cochain_ext_simplex _ (p+q)
  intro s
  rw [simplexValue_pullback,simplexValue_pullback]
  change simplexValue (productSSet (TopCat.toSSet.obj Y)) (p+q) _
    ((TopCat.toSSet.map f).app _ s,(TopCat.toSSet.map g).app _ s) = _
  refine (actualCrossCup_simplex (TopCat.toSSet.obj Y) p q a b
    ((TopCat.toSSet.map f).app _ s) ((TopCat.toSSet.map g).app _ s)).trans ?_
  rw [awCup_simplex,simplexValue_pullback,simplexValue_pullback,front_natural,back_natural]

theorem degreeTwoCross_pair_pullback {X Y : TopCat.{0}} (f g : X ⟶ Y) (p : Fin 3)
    (a : Cochain (TopCat.toSSet.obj Y) p.val)
    (b : Cochain (TopCat.toSSet.obj Y) (2-p.val)) :
    cochainPullback (TopCat.toSSet.map (pairMap f g)) 2 (degreeTwoCross Y p a b) =
      degreeTwoCup (TopCat.toSSet.obj X) p
        (cochainPullback (TopCat.toSSet.map f) p.val a)
        (cochainPullback (TopCat.toSSet.map g) (2-p.val) b) := by
  fin_cases p
  · exact cross_pair_pullback f g 0 2 a b
  · exact cross_pair_pullback f g 1 1 a b
  · exact cross_pair_pullback f g 2 0 a b

theorem degreeTwoCup_natural {S T : SSet.{0}} (f : S ⟶ T) (p : Fin 3)
    (a : Cochain T p.val) (b : Cochain T (2-p.val)) :
    cochainPullback f 2 (degreeTwoCup T p a b) =
      degreeTwoCup S p (cochainPullback f p.val a) (cochainPullback f (2-p.val) b) := by
  fin_cases p
  · exact awCup_natural f 0 2 a b
  · exact awCup_natural f 1 1 a b
  · exact awCup_natural f 2 0 a b

theorem closedTwo_homotopy_on_cycle {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (b : Cochain (TopCat.toSSet.obj Y) 2)
    (hb : cochainD _ 2 b = 0) (z : (awQChains X).X 2)
    (hz : ((awQChains X).d 2 1).hom z = 0) :
    (cochainPullback (TopCat.toSSet.map f) 2 b).hom z =
      (cochainPullback (TopCat.toSSet.map g) 2 b).hom z := by
  have h := congrArg (fun v : Cochain (TopCat.toSSet.obj X) 2 => v.hom z)
    (closedPullbacks_homotopy H b hb)
  change _ - _ = ((H.singularChainComplexFunctorObjMap rationalCoeff).hom 1 2 ≫ b).hom
    (((awQChains X).d 2 1).hom z) at h
  rw [hz,map_zero] at h
  exact sub_eq_zero.mp h

/-- Product homotopy handles all three degree pairs, including degree zero. -/
theorem degreeTwoCupPullbacks_homotopy_on_cycle {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (p : Fin 3)
    (a : Cochain (TopCat.toSSet.obj Y) p.val)
    (b : Cochain (TopCat.toSSet.obj Y) (2-p.val))
    (ha : cochainD _ p.val a = 0) (hb : cochainD _ (2-p.val) b = 0)
    (z : (awQChains X).X 2) (hz : ((awQChains X).d 2 1).hom z = 0) :
    (degreeTwoCup (TopCat.toSSet.obj X) p
      (cochainPullback (TopCat.toSSet.map f) p.val a)
      (cochainPullback (TopCat.toSSet.map f) (2-p.val) b)).hom z =
    (degreeTwoCup (TopCat.toSSet.obj X) p
      (cochainPullback (TopCat.toSSet.map f) p.val a)
      (cochainPullback (TopCat.toSSet.map g) (2-p.val) b)).hom z := by
  let HH : TopCat.Homotopy (pairMap f f) (pairMap f g) :=
    (TopCat.Homotopy.refl f).prodMk H
  have h := closedTwo_homotopy_on_cycle HH (degreeTwoCross Y p a b)
    (degreeTwoCross_closed Y p a b ha hb) z hz
  rw [degreeTwoCross_pair_pullback,degreeTwoCross_pair_pullback] at h
  exact h

#print axioms degreeTwoCup_closed
#print axioms degreeTwoCross_pair_pullback
#print axioms degreeTwoCupPullbacks_homotopy_on_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaCup

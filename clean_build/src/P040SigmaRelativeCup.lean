import SC28ComplexPairingCupNaturality
import SC28ComplexPairingCupTransport
import P040SigmaThomGauge
import P040DG11Kronecker

/-! Original rational Thom cochains with the original complex AW cup:
literal pair naturality and degree-one gauge invariance on actual cycles. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaCup
open DG01 DG01.RationalCap DG07 SC20Actual SC22 SC24 SC28ComplexPairing

def relativeRationalCup (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (b : Cochain (TopCat.toSSet.obj P.right) 2) :
    RelativeCochain (TopPair.toSSetPair.obj P) 4 :=
  relativeAWCup (TopPair.toSSetPair.obj P) 2 2 (a ≫ PD12.originalRationalValueCast) b

theorem relativeRationalCup_closed (P : TopPair.{0}) (a : (relQ P).X 2 ⟶ coeff)
    (ha : (relQ P).d 3 2 ≫ a = 0)
    (b : Cochain (TopCat.toSSet.obj P.right) 2)
    (hb : cochainD _ 2 b = 0) :
    (relQ P).d 5 4 ≫ relativeRationalCup P a b = 0 := by
  apply finiteRelativeCup_closed (TopPair.toSSetPair.obj P) 2 2 _ b _ hb
  change (relQ P).d 3 2 ≫ a ≫ PD12.originalRationalValueCast = 0
  rw [←Category.assoc,ha,zero_comp]

theorem relativeRationalCup_pullback {P Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (relQ Q).X 2 ⟶ coeff) (b : Cochain (TopCat.toSSet.obj Q.right) 2) :
    (pairChainMap f).f 4 ≫ relativeRationalCup Q a b =
      relativeRationalCup P ((pairChainMap f).f 2 ≫ a)
        (cochainPullback (TopCat.toSSet.map (TopPair.Hom.fst f)) 2 b) := by
  have h := relativeCup_pullback
    (P:=TopPair.toSSetPair.obj P) (Q:=TopPair.toSSetPair.obj Q)
    (TopCat.toSSet.map (TopPair.Hom.fst f)) (pairChainMap f)
    (fun k => (pairπ_natural_f f k).symm) 2 2 (a ≫ PD12.originalRationalValueCast) b
  exact h

theorem relativeRationalCup_gauge (P : TopPair.{0})
    (a a' : (relQ P).X 2 ⟶ coeff) (β : (relQ P).X 1 ⟶ coeff)
    (same : a = a' + (relQ P).d 2 1 ≫ β)
    (b : Cochain (TopCat.toSSet.obj P.right) 2) (hb : cochainD _ 2 b = 0)
    (z : (relQ P).X 4) (hz : ((relQ P).d 4 3).hom z = 0) :
    (relativeRationalCup P a b).hom z = (relativeRationalCup P a' b).hom z := by
  have h : a ≫ PD12.originalRationalValueCast - a' ≫ PD12.originalRationalValueCast =
      (relQ P).d 2 1 ≫ β ≫ PD12.originalRationalValueCast := by
    rw [same,add_comp,Category.assoc,add_sub_cancel_left]
  have he := relativeCup_exact_left (TopPair.toSSetPair.obj P)
    (β ≫ PD12.originalRationalValueCast) b hb z hz
  rw [←h,relativeCup_sub_left] at he
  exact sub_eq_zero.mp he

theorem relativeRationalCup_forget_closed (P : TopPair.{0})
    (a : (relQ P).X 2 ⟶ coeff) (ha : (relQ P).d 3 2 ≫ a = 0)
    (b : Cochain (TopCat.toSSet.obj P.right) 2) (hb : cochainD _ 2 b = 0) :
    (awQChains P.right).d 5 4 ≫
      relativeForget (TopPair.toSSetPair.obj P) 4 (relativeRationalCup P a b) = 0 := by
  erw [←relativeForget_boundary (TopPair.toSSetPair.obj P) 4,
    relativeRationalCup_closed P a ha b hb]
  rfl

#print axioms relativeRationalCup_pullback
#print axioms relativeRationalCup_gauge
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040SigmaCup

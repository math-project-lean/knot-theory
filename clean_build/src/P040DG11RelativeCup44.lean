import P040DG11CrossNormalizationGauge
import P040DG11KroneckerClass
import P040DG06CapClosed

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap P040DG03 P040DG06 PD02Reentry1012

/-- The literal rational relative AW cup, descended through the original
pair quotient in its first factor. -/
def relativeRationalCup (P : TopPair.{0}) (p q : ℕ)
    (a : (relQ P).X p ⟶ coeff) (b : (awQChains P.right).X q ⟶ coeff) :
    (relQ P).X (p+q) ⟶ coeff :=
  relativeCap SC20.actual PD01Data.actual P p q a ≫ b

theorem relativeRationalCup_readback (P : TopPair.{0}) (p q : ℕ)
    (a : (relQ P).X p ⟶ coeff) (b : (awQChains P.right).X q ⟶ coeff) :
    pairπ P (p+q) ≫ relativeRationalCup P p q a b =
      rationalCup P.right p q (pairπ P p ≫ a) b := by
  unfold relativeRationalCup rationalCup
  rw [←Category.assoc,relativeCap_readback,PD01Data.actual.cap_eq]

theorem relativeRationalCup44_closed (P : TopPair.{0})
    (a : (dualQ P).X 4) (ha : ((dualQ P).d 4 5).hom a = 0)
    (b : (awQChains P.right).X 4 ⟶ coeff)
    (hb : (awQChains P.right).d 5 4 ≫ b = 0) :
    (relQ P).d 9 8 ≫ relativeRationalCup P 4 4 a b = 0 := by
  apply (cancel_epi (pairπ P 9)).mp
  rw [comp_zero,←Category.assoc]
  rw [((TopPair.toSSetPair.obj P).chainComplexπ coeff).comm 9 8]
  change (awQChains P.right).d 9 8 ≫ pairπ P 8 ≫ relativeRationalCup P 4 4 a b = 0
  erw [relativeRationalCup_readback P 4 4 a b]
  exact rationalCup_closed P.right 4 4 _ _ (relativeCocycle4_ambient P a ha) hb

theorem rationalCup_coboundary_left34 (X : TopCat.{0})
    (u : (awQChains X).X 3 ⟶ coeff) (b : (awQChains X).X 4 ⟶ coeff)
    (hb : (awQChains X).d 5 4 ≫ b = 0) :
    (awQChains X).d 8 7 ≫ rationalCup X 3 4 u b =
      rationalCup X 4 4 ((awQChains X).d 4 3 ≫ u) b := by
  have h := PD02Data.actual.boundary X 3 4 u
  simp only [PD01Data.actual.cap_eq] at h
  norm_num [chainCast] at h
  have he := congrArg (fun f => f ≫ b) h
  simp only [Category.assoc,hb,comp_zero,Preadditive.neg_comp,
    Preadditive.sub_comp] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem relativeRationalCup_coboundary_left34 (P : TopPair.{0})
    (u : (relQ P).X 3 ⟶ coeff) (b : (awQChains P.right).X 4 ⟶ coeff)
    (hb : (awQChains P.right).d 5 4 ≫ b = 0) :
    (relQ P).d 8 7 ≫ relativeRationalCup P 3 4 u b =
      relativeRationalCup P 4 4 ((relQ P).d 4 3 ≫ u) b := by
  apply (cancel_epi (pairπ P 8)).mp
  rw [←Category.assoc,((TopPair.toSSetPair.obj P).chainComplexπ coeff).comm 8 7]
  change (awQChains P.right).d 8 7 ≫ pairπ P 7 ≫ relativeRationalCup P 3 4 u b =
    pairπ P 8 ≫ relativeRationalCup P 4 4 ((relQ P).d 4 3 ≫ u) b
  erw [relativeRationalCup_readback P 3 4 u b,
    relativeRationalCup_readback P 4 4 ((relQ P).d 4 3 ≫ u) b]
  have hπ : pairπ P 4 ≫ (relQ P).d 4 3 = (awQChains P.right).d 4 3 ≫ pairπ P 3 :=
    ((TopPair.toSSetPair.obj P).chainComplexπ coeff).comm 4 3
  rw [←Category.assoc,hπ,Category.assoc]
  exact rationalCup_coboundary_left34 P.right (pairπ P 3 ≫ u) b hb

theorem relativeRationalCup_sub_left (P : TopPair.{0}) (p q : ℕ)
    (a a' : (relQ P).X p ⟶ coeff) (b : (awQChains P.right).X q ⟶ coeff) :
    relativeRationalCup P p q (a-a') b =
      relativeRationalCup P p q a b - relativeRationalCup P p q a' b := by
  apply (cancel_epi (pairπ P (p+q))).mp
  rw [Preadditive.comp_sub,relativeRationalCup_readback,relativeRationalCup_readback,
    relativeRationalCup_readback,Preadditive.comp_sub,rationalCup_sub_left]

theorem relativeRationalCup44_gauge (P : TopPair.{0})
    (a a' : (relQ P).X 4 ⟶ coeff) (u : (relQ P).X 3 ⟶ coeff)
    (same : a = a' + (relQ P).d 4 3 ≫ u)
    (b : (awQChains P.right).X 4 ⟶ coeff)
    (hb : (awQChains P.right).d 5 4 ≫ b = 0)
    (z : (relQ P).X 8) (hz : ((relQ P).d 8 7).hom z = 0) :
    (relativeRationalCup P 4 4 a b).hom z =
      (relativeRationalCup P 4 4 a' b).hom z := by
  have h := ConcreteCategory.congr_hom
    (relativeRationalCup_coboundary_left34 P u b hb) z
  have hd : (relQ P).d 4 3 ≫ u = a-a' := by rw [same]; abel
  rw [hd,relativeRationalCup_sub_left] at h
  change (relativeRationalCup P 3 4 u b).hom (((relQ P).d 8 7).hom z) =
    (relativeRationalCup P 4 4 a b).hom z -
      (relativeRationalCup P 4 4 a' b).hom z at h
  rw [hz,map_zero] at h
  exact sub_eq_zero.mp h.symm

theorem relativeRationalCup44_cohomologous (P : TopPair.{0})
    (a a' : (dualQ P).X 4)
    (ha : ((dualQ P).d 4 5).hom a = 0) (ha' : ((dualQ P).d 4 5).hom a' = 0)
    (same : cohomologyClass4 P a ha = cohomologyClass4 P a' ha')
    (b : (awQChains P.right).X 4 ⟶ coeff)
    (hb : (awQChains P.right).d 5 4 ≫ b = 0)
    (z : (relQ P).X 8) (hz : ((relQ P).d 8 7).hom z = 0) :
    (relativeRationalCup P 4 4 a b).hom z =
      (relativeRationalCup P 4 4 a' b).hom z := by
  obtain ⟨u,hu⟩ := (cohomologyClass4_eq_iff P a a' ha ha').mp same
  exact relativeRationalCup44_gauge P a a' u hu b hb z hz

theorem rationalCup_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (a : (awQChains Y).X p ⟶ coeff) (b : (awQChains Y).X q ⟶ coeff) :
    (qPush f).f (p+q) ≫ rationalCup Y p q a b =
      rationalCup X p q ((qPush f).f p ≫ a) ((qPush f).f q ≫ b) := by
  unfold rationalCup
  rw [←Category.assoc,rationalAWChains_natural,Category.assoc]

theorem relativeRationalCup_natural {P Q : TopPair.{0}} (f : P ⟶ Q) (p q : ℕ)
    (a : (relQ Q).X p ⟶ coeff) (b : (awQChains Q.right).X q ⟶ coeff) :
    (pairChainMap f).f (p+q) ≫ relativeRationalCup Q p q a b =
      relativeRationalCup P p q ((pairChainMap f).f p ≫ a)
        ((qPush (TopPair.Hom.fst f)).f q ≫ b) := by
  apply (cancel_epi (pairπ P (p+q))).mp
  rw [←Category.assoc,←pairπ_natural_f,Category.assoc,relativeRationalCup_readback,
    relativeRationalCup_readback,rationalCup_natural]
  rw [←Category.assoc,pairπ_natural_f,Category.assoc]

def relativeCup44Evaluation (P : TopPair.{0})
    (a : (dualQ P).X 4) (ha : ((dualQ P).d 4 5).hom a = 0)
    (b : (awQChains P.right).X 4 ⟶ coeff)
    (hb : (awQChains P.right).d 5 4 ≫ b = 0) : (relQ P).homology 8 ⟶ coeff :=
  cocycleEvaluation 8 (relativeRationalCup P 4 4 a b) (relativeRationalCup44_closed P a ha b hb)

theorem relativeCup44Evaluation_readback (P : TopPair.{0})
    (a : (dualQ P).X 4) (ha : ((dualQ P).d 4 5).hom a = 0)
    (b : (awQChains P.right).X 4 ⟶ coeff)
    (hb : (awQChains P.right).d 5 4 ≫ b = 0)
    (z : (relQ P).cycles 8) (c : (awQChains P.right).X 8)
    (read : (pairπ P 8).hom c = ((relQ P).iCycles 8).hom z) :
    (relativeCup44Evaluation P a ha b hb).hom (((relQ P).homologyπ 8).hom z) =
      b.hom ((rationalAWChains P.right 4 4 (pairπ P 4 ≫ a)).hom c) := by
  unfold relativeCup44Evaluation
  rw [cocycleEvaluation_π,←read]
  exact ConcreteCategory.congr_hom (relativeRationalCup_readback P 4 4 a b) c

#print axioms relativeRationalCup44_cohomologous
#print axioms relativeRationalCup_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11

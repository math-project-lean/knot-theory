import P040DG11QuotientShuffleHomology
import P040DG11RelativeNaturality

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW PD03Reentry1024

theorem full_closed_of_small (Z : TopCat.{0}) (U V D : Set Z) (incl : U ∪ V ⊆ D)
    (n : ℕ) (c : (awQChains Z).X (n+1))
    (hc : (((unionSmallPair Z U V).chainComplex coeff).d (n+1) n).hom
      ((((unionSmallPair Z U V).chainComplexπ coeff).f (n+1)).hom c) = 0) :
    (((qSubsetPair D).chainComplex coeff).d (n+1) n).hom (((qSubsetπ D).f (n+1)).hom c) = 0 := by
  let K := smallToSubsetChain Z U V D incl
  have hp := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f (n+1)) (smallToSubsetChain_π Z U V D incl)) c
  have hn := ConcreteCategory.congr_hom (K.comm (n+1) n)
    ((((unionSmallPair Z U V).chainComplexπ coeff).f (n+1)).hom c)
  change (((qSubsetPair D).chainComplex coeff).d (n+1) n).hom ((K.f (n+1)).hom _) =
    (K.f n).hom ((((unionSmallPair Z U V).chainComplex coeff).d (n+1) n).hom _) at hn
  exact (congrArg (((qSubsetPair D).chainComplex coeff).d (n+1) n).hom hp.symm).trans
    (hn.trans ((congrArg (K.f n).hom hc).trans (map_zero _)))

def firstPointOff (X Y : TopCat.{0}) (p : X) : Set (actualProduct X Y) := {z | z.1 ≠ p}
def secondPointOff (X Y : TopCat.{0}) (q : Y) : Set (actualProduct X Y) := {z | z.2 ≠ q}

theorem pointOff_union (X Y : TopCat.{0}) (p : X) (q : Y) :
    firstPointOff X Y p ∪ secondPointOff X Y q = ({(p,q)}ᶜ : Set (actualProduct X Y)) := by
  classical
  ext z
  simp [firstPointOff,secondPointOff,Prod.ext_iff] <;> tauto

theorem pointShuffle_closed22 (X Y : TopCat.{0}) (p : X) (q : Y)
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : (((qSubsetPair ({p}ᶜ : Set X)).chainComplex coeff).d 2 1).hom
      (((qSubsetπ ({p}ᶜ : Set X)).f 2).hom c) = 0)
    (hd : (((qSubsetPair ({q}ᶜ : Set Y)).chainComplex coeff).d 2 1).hom
      (((qSubsetπ ({q}ᶜ : Set Y)).f 2).hom d) = 0) :
    (((qSubsetPair ({(p,q)}ᶜ : Set (actualProduct X Y))).chainComplex coeff).d 4 3).hom
      (((qSubsetπ ({(p,q)}ᶜ : Set (actualProduct X Y))).f 4).hom
        (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d))) = 0 := by
  apply full_closed_of_small (actualProduct X Y) (firstPointOff X Y p) (secondPointOff X Y q)
    ({(p,q)}ᶜ) (pointOff_union X Y p q).subset 3
  have h := shuffle_small_cycle_22 X Y (actualProduct X Y) ({p}ᶜ) ({q}ᶜ)
    (firstPointOff X Y p) (secondPointOff X Y q) (𝟙 _)
    (fun a _ => a.property) (fun _ b => b.property) c d hc hd
  simpa [originalChainPush] using h

def pointShuffleClass22 (X Y : TopCat.{0}) (p : X) (q : Y)
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : (((qSubsetPair ({p}ᶜ : Set X)).chainComplex coeff).d 2 1).hom
      (((qSubsetπ ({p}ᶜ : Set X)).f 2).hom c) = 0)
    (hd : (((qSubsetPair ({q}ᶜ : Set Y)).chainComplex coeff).d 2 1).hom
      (((qSubsetπ ({q}ᶜ : Set Y)).f 2).hom d) = 0) : PD05.supportH 4 ({(p,q)} : Set (actualProduct X Y)) :=
  quotientCycleClass (actualProduct X Y) ({(p,q)}ᶜ) 3
    (actualShuffleBidegree X Y 2 2 (c ⊗ₜ[ℚ] d)) (pointShuffle_closed22 X Y p q c d hc hd)

theorem pointShuffleClass22_congr (X Y : TopCat.{0}) (p : X) (q : Y)
    (c c' : (awQChains X).X 2) (d d' : (awQChains Y).X 2)
    (hc : (((qSubsetPair ({p}ᶜ : Set X)).chainComplex coeff).d 2 1).hom (((qSubsetπ ({p}ᶜ : Set X)).f 2).hom c) = 0)
    (hc' : (((qSubsetPair ({p}ᶜ : Set X)).chainComplex coeff).d 2 1).hom (((qSubsetπ ({p}ᶜ : Set X)).f 2).hom c') = 0)
    (hd : (((qSubsetPair ({q}ᶜ : Set Y)).chainComplex coeff).d 2 1).hom (((qSubsetπ ({q}ᶜ : Set Y)).f 2).hom d) = 0)
    (hd' : (((qSubsetPair ({q}ᶜ : Set Y)).chainComplex coeff).d 2 1).hom (((qSubsetπ ({q}ᶜ : Set Y)).f 2).hom d') = 0)
    (sameL : quotientCycleClass X ({p}ᶜ) 1 c hc = quotientCycleClass X ({p}ᶜ) 1 c' hc')
    (sameR : quotientCycleClass Y ({q}ᶜ) 1 d hd = quotientCycleClass Y ({q}ᶜ) 1 d' hd') :
    pointShuffleClass22 X Y p q c d hc hd = pointShuffleClass22 X Y p q c' d' hc' hd' := by
  have hout := pointShuffle_closed22 X Y p q c d hc hd
  have hout' := pointShuffle_closed22 X Y p q c' d' hc' hd'
  have hid : ∀ t : (awQChains (actualProduct X Y)).X 4,
      ((originalChainPush (𝟙 (actualProduct X Y))).f 4).hom t = t := by
    intro t
    simp [originalChainPush]
  have h := quotientShuffle_same22 X Y (actualProduct X Y) ({p}ᶜ) ({q}ᶜ)
    (firstPointOff X Y p) (secondPointOff X Y q) ({(p,q)}ᶜ)
    (pointOff_union X Y p q).subset (𝟙 _)
    (fun a _ => a.property) (fun _ b => b.property) c c' d d' hc hc' hd hd' sameL sameR
    (by simpa only [hid] using hout) (by simpa only [hid] using hout')
  simpa only [hid,pointShuffleClass22] using h

theorem pointShuffle_closed44 (X Y : TopCat.{0}) (p : X) (q : Y)
    (c : (awQChains X).X 4) (d : (awQChains Y).X 4)
    (hc : (((qSubsetPair ({p}ᶜ : Set X)).chainComplex coeff).d 4 3).hom
      (((qSubsetπ ({p}ᶜ : Set X)).f 4).hom c) = 0)
    (hd : (((qSubsetPair ({q}ᶜ : Set Y)).chainComplex coeff).d 4 3).hom
      (((qSubsetπ ({q}ᶜ : Set Y)).f 4).hom d) = 0) :
    (((qSubsetPair ({(p,q)}ᶜ : Set (actualProduct X Y))).chainComplex coeff).d 8 7).hom
      (((qSubsetπ ({(p,q)}ᶜ : Set (actualProduct X Y))).f 8).hom
        (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d))) = 0 := by
  apply full_closed_of_small (actualProduct X Y) (firstPointOff X Y p) (secondPointOff X Y q)
    ({(p,q)}ᶜ) (pointOff_union X Y p q).subset 7
  have h := shuffle_small_cycle_44 X Y (actualProduct X Y) ({p}ᶜ) ({q}ᶜ)
    (firstPointOff X Y p) (secondPointOff X Y q) (𝟙 _)
    (fun a _ => a.property) (fun _ b => b.property) c d hc hd
  simpa [originalChainPush] using h

def pointShuffleClass44 (X Y : TopCat.{0}) (p : X) (q : Y)
    (c : (awQChains X).X 4) (d : (awQChains Y).X 4)
    (hc : (((qSubsetPair ({p}ᶜ : Set X)).chainComplex coeff).d 4 3).hom
      (((qSubsetπ ({p}ᶜ : Set X)).f 4).hom c) = 0)
    (hd : (((qSubsetPair ({q}ᶜ : Set Y)).chainComplex coeff).d 4 3).hom
      (((qSubsetπ ({q}ᶜ : Set Y)).f 4).hom d) = 0) : PD05.supportH 8 ({(p,q)} : Set (actualProduct X Y)) :=
  quotientCycleClass (actualProduct X Y) ({(p,q)}ᶜ) 7
    (actualShuffleBidegree X Y 4 4 (c ⊗ₜ[ℚ] d)) (pointShuffle_closed44 X Y p q c d hc hd)

theorem pointShuffleClass44_congr (X Y : TopCat.{0}) (p : X) (q : Y)
    (c c' : (awQChains X).X 4) (d d' : (awQChains Y).X 4)
    (hc : (((qSubsetPair ({p}ᶜ : Set X)).chainComplex coeff).d 4 3).hom (((qSubsetπ ({p}ᶜ : Set X)).f 4).hom c) = 0)
    (hc' : (((qSubsetPair ({p}ᶜ : Set X)).chainComplex coeff).d 4 3).hom (((qSubsetπ ({p}ᶜ : Set X)).f 4).hom c') = 0)
    (hd : (((qSubsetPair ({q}ᶜ : Set Y)).chainComplex coeff).d 4 3).hom (((qSubsetπ ({q}ᶜ : Set Y)).f 4).hom d) = 0)
    (hd' : (((qSubsetPair ({q}ᶜ : Set Y)).chainComplex coeff).d 4 3).hom (((qSubsetπ ({q}ᶜ : Set Y)).f 4).hom d') = 0)
    (sameL : quotientCycleClass X ({p}ᶜ) 3 c hc = quotientCycleClass X ({p}ᶜ) 3 c' hc')
    (sameR : quotientCycleClass Y ({q}ᶜ) 3 d hd = quotientCycleClass Y ({q}ᶜ) 3 d' hd') :
    pointShuffleClass44 X Y p q c d hc hd = pointShuffleClass44 X Y p q c' d' hc' hd' := by
  have hout := pointShuffle_closed44 X Y p q c d hc hd
  have hout' := pointShuffle_closed44 X Y p q c' d' hc' hd'
  have hid : ∀ t : (awQChains (actualProduct X Y)).X 8,
      ((originalChainPush (𝟙 (actualProduct X Y))).f 8).hom t = t := by
    intro t
    simp [originalChainPush]
  have h := quotientShuffle_same44 X Y (actualProduct X Y) ({p}ᶜ) ({q}ᶜ)
    (firstPointOff X Y p) (secondPointOff X Y q) ({(p,q)}ᶜ)
    (pointOff_union X Y p q).subset (𝟙 _)
    (fun a _ => a.property) (fun _ b => b.property) c c' d d' hc hc' hd hd' sameL sameR
    (by simpa only [hid] using hout) (by simpa only [hid] using hout')
  simpa only [hid,pointShuffleClass44] using h

#print axioms pointShuffleClass44_congr
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11

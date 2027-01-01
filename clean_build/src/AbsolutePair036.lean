import ZeroPatch036
import ScaledDerivative036
import NormalCover036
import PostedDerivative
import OutgoingWindow
import InversePath036
import TestRegion036
import SubtypeRoots036
import OutsideRule
import RetainedLift
import CapGapOutside
import SourceMatch
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open PD05 PD06 P040Sigma

variable {X W : TopCat.{0}}

def fullP (f : C(X,W)) (B : Set W) :
    supportPair (univ : Set X) ⟶ supportPair B :=
  TopPair.ofSubsetMap (TopCat.ofHom f) (fun x hx => (hx (mem_univ x)).elim)

def atTwo (f : C(X,W)) (B : Set W) (T : (supportPair B).singularCohomology coeff ℚ coeff 2)
    (c : (awQChains X).homology 2) : ℚ :=
  (((supportPair B).singularKronecker (R:=coeff) (M:=coeff) ℚ 2 T).hom
    ((absoluteRestriction W 2 B).hom
      ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom f)) 2).hom c))).down

theorem atTwo_pair (f : C(X,W)) (B : Set W) (T : (supportPair B).singularCohomology coeff ℚ coeff 2)
    (c : (awQChains X).homology 2) :
    atTwo f B T c = (((supportPair (univ : Set X)).singularKronecker
      (R:=coeff) (M:=coeff) ℚ 2
      ((TopPair.singularCohomologyMap (fullP f B) 2).hom T)).hom
        ((absoluteRestriction X 2 (univ : Set X)).hom c)).down := by
  unfold atTwo
  have hm : MapsTo f (univ : Set X)ᶜ Bᶜ := fun x hx => (hx (mem_univ x)).elim
  rw [← absoluteRestriction_support_natural X W _ B f hm 2 c,
    TopPair.singularKronecker_naturality]
  rfl

theorem atTwo_homotopy (f g : C(X,W)) (B : Set W)
    (T : (supportPair B).singularCohomology coeff ℚ coeff 2)
    (c : (awQChains X).homology 2) (h : f.Homotopic g) :
    atTwo f B T c = atTwo g B T c := by
  obtain ⟨H⟩ := h
  have hH : TopPair.Homotopy (fullP f B) (fullP g B) :=
    TopPair.ofSubsetHomotopy (X:=X) (Y:=W) (B:=(univ : Set X)ᶜ) (B':=Bᶜ)
      (g₀:=TopCat.ofHom f) (g₁:=TopCat.ofHom g) H
      (fun t x hx => (hx (mem_univ x)).elim)
  rw [atTwo_pair,atTwo_pair,TopPair.singularKronecker_naturality,
    TopPair.singularKronecker_naturality,hH.congr_singularHomologyMap coeff 2]

theorem atTwo_agree {V : TopCat.{0}} (f : C(X,W)) (g : C(X,V)) (B : Set W) (C' : Set V)
    (S : (supportPair B).singularCohomology coeff ℚ coeff 2)
    (T : (supportPair C').singularCohomology coeff ℚ coeff 2)
    (c : (awQChains X).homology 2) (R : TopPair.{0})
    (j : supportPair (univ : Set X) ⟶ R) (k : R ⟶ supportPair B) (l : R ⟶ supportPair C')
    (hj : fullP f B = j ≫ k) (hl : fullP g C' = j ≫ l)
    (ht : (TopPair.singularCohomologyMap k 2).hom S =
       (TopPair.singularCohomologyMap l 2).hom T) :
    atTwo f B S c = atTwo g C' T c := by
  rw [atTwo_pair,atTwo_pair,hj,hl,TopPair.singularCohomologyMap_comp,
    TopPair.singularCohomologyMap_comp,ModuleCat.comp_apply,ModuleCat.comp_apply,ht]
#print axioms fullP
#print axioms atTwo
#print axioms atTwo_pair
#print axioms atTwo_homotopy
#print axioms atTwo_agree
end Knot036.Two
end

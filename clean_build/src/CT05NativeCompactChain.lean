import CT05CompactCutPair
import CT05ActualSmallCochainInverse
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set CategoryTheory CategoryTheory.Limits Opposite
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05NativeCompactChain
open CT05ActualOpenRelativeSmall CT05ActualSmallCochainInverse CT05CompactCutPair

structure PairEquiv {P Q : TopPair.{0}} (f : P ⟶ Q) where
  inv : Q ⟶ P
  homotopyHomInv : TopPair.Homotopy (f ≫ inv) (𝟙 P)
  homotopyInvHom : TopPair.Homotopy (inv ≫ f) (𝟙 Q)

section Topological
variable {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    {j : C(X,Y)} {r : C(Y,X)}
    (hj : MapsTo j A B) (hr : MapsTo r B A)

private def mkPairEquiv {H : C(unitInterval × Y,Y)} {J : C(unitInterval × X,X)}
    (h0 : ∀ p, H (0,p) = p) (h1 : ∀ p, H (1,p) = j (r p))
    (hmem : ∀ u, MapsTo (fun p => H (u,p)) B B)
    (j0 : ∀ p, J (0,p) = p) (j1 : ∀ p, J (1,p) = r (j p))
    (jmem : ∀ u, MapsTo (fun p => J (u,p)) A A) :
    PairEquiv (TopPair.ofSubsetMap (TopCat.ofHom j) hj) := by
  let j' := TopCat.ofHom j
  let r' := TopCat.ofHom r
  let hJ : (TopCat.Hom.hom (𝟙 X)).Homotopy (j' ≫ r').hom := ⟨J,j0,j1⟩
  let hH : (TopCat.Hom.hom (𝟙 Y)).Homotopy (r' ≫ j').hom := ⟨H,h0,h1⟩
  refine ⟨TopPair.ofSubsetMap r' hr, ?_, ?_⟩
  · have h := (TopPair.ofSubsetHomotopy hJ jmem).symm
    rw [TopPair.ofSubsetMap_comp j' r' hj hr (hr.comp hj), TopPair.ofSubsetMap_id] at h
    exact h
  · have h := (TopPair.ofSubsetHomotopy hH hmem).symm
    rw [TopPair.ofSubsetMap_comp r' j' hr hj (hj.comp hr), TopPair.ofSubsetMap_id] at h
    exact h
end Topological

private abbrev chainF := (TopPair.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj Z

def PairEquiv.chain {P Q : TopPair.{0}} {f : P ⟶ Q} (e : PairEquiv f) :
    HomotopyEquiv (P.singularChainComplex Z) (Q.singularChainComplex Z) := by
  refine ⟨chainF.map f,chainF.map e.inv,?_,?_⟩
  · have h := e.homotopyHomInv.singularChainComplexMap Z
    change Homotopy (chainF.map (f ≫ e.inv)) (chainF.map (𝟙 P)) at h
    rw [chainF.map_comp, chainF.map_id] at h
    exact h
  · have h := e.homotopyInvHom.singularChainComplexMap Z
    change Homotopy (chainF.map (e.inv ≫ f)) (chainF.map (𝟙 Q)) at h
    rw [chainF.map_comp, chainF.map_id] at h
    exact h

open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing GP031045V2 CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Clock" => capAttachmentTimeOpen x d
abbrev retainedTop := TopCat.of ↥(ambientRetainedOpen x d G)
abbrev capPullback : Set (retainedTop x d G) := {p | p.val ∈ ambientCapsOpen x d G}

def actualCT05CompactPairInclusion (t : Clock) :
    TopPair.ofSubset (X := TopCat.of (CT05Cut x d t)) (cutSeam x d G t) ⟶
      TopPair.interPair (X := TopCat.of (ActualTwoCapAttachment x d G))
        (ambientRetainedOpen x d G) (ambientCapsOpen x d G) :=
  TopPair.ofSubsetMap (TopCat.ofHom (ct01CurrentRetainedOpenCoreInclusion x d G t))
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
       (actualCT05SameClockCompactCutPair x d G t)))).1

def actualCT05CompactTopPairEquiv (t : Clock) :
    PairEquiv (actualCT05CompactPairInclusion x d G t) := by
  let ex := actualCT05SameClockCompactCutPair x d G t
  let r := Classical.choose ex
  let eh := Classical.choose_spec ex
  let H := Classical.choose eh
  let ej := Classical.choose_spec eh
  let J := Classical.choose ej
  have hx := Classical.choose_spec ej
  exact mkPairEquiv (X := TopCat.of (CT05Cut x d t)) (Y := retainedTop x d G)
    (A := cutSeam x d G t) (B := capPullback x d G)
    (j := ct01CurrentRetainedOpenCoreInclusion x d G t) (r := r)
    hx.1 hx.2.1 (H := H) (J := J)
    hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
    hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1
    (by
      intro u w hw
      change J (u,w) ∈ cutSeam x d G t
      have hfix : J (u,w) = w := hx.2.2.2.2.2.2.2 u w hw
      rw [hfix]
      exact hw)

def actualCT05CompactRelativeChainEquiv (t : Clock) :=
  (actualCT05CompactTopPairEquiv x d G t).chain

def actualCT05CompactRelativeCochainEquiv (t : Clock) :=
  integralCochainDualHomotopyEquiv (actualCT05CompactRelativeChainEquiv x d G t)

theorem actualCT05CompactCochainForward (t : Clock) :
    (actualCT05CompactRelativeCochainEquiv x d G t).hom =
      IntegralCochainsOf.map (TopPair.singularChainComplexMap
        (actualCT05CompactPairInclusion x d G t) Z).op := rfl

#print axioms actualCT05CompactTopPairEquiv
#print axioms actualCT05CompactCochainForward
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05NativeCompactChain

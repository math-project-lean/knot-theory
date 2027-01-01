import CT06NativeCapHomology
import CT06OriginalAbsoluteForgetSquare
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology Opposite
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalCapNaturality
open DifferentialGeometry.Topology
open CT06OriginalFrontCap24 CT06RelativeCap24Cycle CT06NativeCapHomology CT05Packet
open CT06LiteralGlobalPaddingHomotopy CT06OriginalAbsoluteForgetSquare

variable (k : Type) [CommRing k]
variable {P Q : TopPair.{0}}
private abbrev m (f : P ⟶ Q) := TopPair.singularChainComplexMap f (coef k)
private abbrev mf (f : P ⟶ Q) :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) (coef k)

def capRestr (f : P ⟶ Q) : Hco k Q ⟶ Hco k P :=
  HomologicalComplex.homologyMap ((nativeCochains k).map (m k f).op) 2
def topPush (f : P ⟶ Q) : Htop k P ⟶ Htop k Q :=
  HomologicalComplex.homologyMap (m k f) 4
def absPush (f : P ⟶ Q) : Habs k P ⟶ Habs k Q :=
  HomologicalComplex.homologyMap (mf k f) 2

private abbrev coSCMap (f : P ⟶ Q) :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℕ) 2).map
    ((nativeCochains k).map (m k f).op)
private abbrev topSCMap (f : P ⟶ Q) :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.down ℕ) 4).map (m k f)
private abbrev absSCMap (f : P ⟶ Q) :=
  (HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.down ℕ) 2).map (mf k f)

theorem samePair_cap_natural (f : P ⟶ Q) (a : Hco k Q) (z : Htop k P) :
    (absPush k f).hom (capOnHomology k P ((capRestr k f).hom a) z) =
      capOnHomology k Q a ((topPush k f).hom z) := by
  obtain ⟨ar,rfl⟩ := moduleHomologyClass_surjective (SCco k Q) a
  obtain ⟨zr,rfl⟩ := moduleHomologyClass_surjective (SCtop k P) z
  let aP := moduleCycleMap (coSCMap k f) ar
  let zQ := moduleCycleMap (topSCMap k f) zr
  have ha : (capRestr k f).hom (moduleHomologyClass (SCco k Q) ar) =
      moduleHomologyClass (SCco k P) aP := moduleHomologyClass_map (coSCMap k f) ar
  have hz : (topPush k f).hom (moduleHomologyClass (SCtop k P) zr) =
      moduleHomologyClass (SCtop k Q) zQ := moduleHomologyClass_map (topSCMap k f) zr
  rw [ha,hz,capOnHomology_ofReps,capOnHomology_ofReps]
  have ha2 : (absPush k f).hom (moduleHomologyClass (SCabs k P) (capRep k P aP zr)) =
      moduleHomologyClass (SCabs k Q) (moduleCycleMap (absSCMap k f) (capRep k P aP zr)) :=
    moduleHomologyClass_map (absSCMap k f) (capRep k P aP zr)
  rw [ha2]
  apply congrArg (moduleHomologyClass (SCabs k Q))
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (relativeCap24_natural k P f (cochainRep k Q ar)) (topRep k P zr)

open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
abbrev Wp := originalWPair x d
abbrev Xp := originalXCapsPair x d G
abbrev actualF (K : CT01Data x d G) := (actualCT05Data x d G K).relativeExcision

def literalPush : Habs k (Wp x d) ⟶ Habs k (Xp x d G) :=
  HomologicalComplex.homologyMap
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (literalOriginalWToX x d G))) (coef k)) 2

theorem nativeAbsPush_is_literal (K : CT01Data x d G) :
    absPush k (actualF x d G K) = literalPush k x d G := by
  unfold absPush literalPush
  change HomologicalComplex.homologyMap (mf k ((actualCT05Data x d G K).relativeExcision)) 2 = _
  have H : TopCat.Homotopy (TopCat.ofHom (literalOriginalWToX x d G))
      (TopCat.ofHom (paddedOriginalWToX x d G K.clock)) :=
    actual_CT06_same_CT01_clock_absolute_homotopy x d G K
  have h := (H.toSSet.chainComplexMap (coef k)).homologyMap_eq 2
  exact (congrArg (fun f => HomologicalComplex.homologyMap
      (SSet.chainComplexMap (TopCat.toSSet.map f) (coef k)) 2)
      (canonicalCT05_absolute_fst x d G K)).trans h.symm

universe u
/-- CT04 needs to supply the positive top-class comparison on these exact
relative H4 modules; the receiver does not assume or construct that sign. -/
theorem actual_CT06_Raw_cap_literal_natural (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (a : Hco k (Xp x d S.completion)) (zW : Htop k (Wp x d)) (zX : Htop k (Xp x d S.completion))
    (hTop : let K := actual_CT01Data x d S.completion
      (topPush k (actualF x d S.completion K)).hom zW = zX) :
    let K := actual_CT01Data x d S.completion
    (literalPush k x d S.completion).hom
      (capOnHomology k (Wp x d) ((capRestr k (actualF x d S.completion K)).hom a) zW) =
    capOnHomology k (Xp x d S.completion) a zX := by
  let K := actual_CT01Data x d S.completion
  have h := samePair_cap_natural k (actualF x d S.completion K) a zW
  rw [nativeAbsPush_is_literal, show (topPush k (actualF x d S.completion K)).hom zW = zX from hTop] at h
  exact h

#print axioms samePair_cap_natural
#print axioms actual_CT06_Raw_cap_literal_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalCapNaturality

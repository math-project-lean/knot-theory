import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT05
import CT05ActualRawCanonicalConsumer
import CT06LiteralGlobalPaddingHomotopy
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology Opposite
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalAbsoluteForgetSquare
open CT05Packet CT05ActualOpenRelativeSmall CT05ActualSmallCochainInverse
open CT05OriginalWPairIso CT05OriginalWPositiveSeam CT05NativeCompactChain
open CT06LiteralGlobalPaddingHomotopy
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
open KnotHolonomy.Dots.Development.ImmersedCobordism
attribute [local instance] quotientTopology

private abbrev chains := ChainComplex (ModuleCat.{0} ℤ) ℕ
private abbrev cod := (CategoryTheory.linearYoneda ℤ (ModuleCat.{0} ℤ)).obj Z
private abbrev degreeTwo := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2
private abbrev absMap {P Q : TopCat.{0}} (f : P ⟶ Q) :=
  SSet.chainComplexMap (TopCat.toSSet.map f) Z
private abbrev H2C (A : chains) := degreeTwo.obj (IntegralCochainsOf.obj (op A))
private def dualH2 {A B : chains} (f : A ⟶ B) : H2C B ⟶ H2C A :=
  degreeTwo.map (IntegralCochainsOf.map f.op)

private theorem dualH2_comp {A B C : chains} (f : A ⟶ B) (g : B ⟶ C) :
    dualH2 (f ≫ g) = dualH2 g ≫ dualH2 f := by
  unfold dualH2
  rw [op_comp,IntegralCochainsOf.map_comp,degreeTwo.map_comp]

def forgetTwo (P : TopPair.{0}) := dualH2 (P.singularChainComplexπ Z)

private theorem native_square {P Q : TopPair.{0}} (f : P ⟶ Q) :
    dualH2 (TopPair.singularChainComplexMap f Z) ≫ forgetTwo P =
      forgetTwo Q ≫ dualH2 (absMap (TopPair.Hom.fst f)) := by
  unfold forgetTwo
  rw [← dualH2_comp,← dualH2_comp]
  exact congrArg (fun k => dualH2 k) (TopPair.singularChainComplexπ_pair_naturality f Z).symm

private theorem dualH2_homotopy {A B : chains} {f g : A ⟶ B}
    (H : Homotopy f g) : dualH2 f = dualH2 g := by
  have h : Homotopy (IntegralCochainsOf.map f.op) (IntegralCochainsOf.map g.op) :=
    cod.mapHomotopy H.op
  exact h.homologyMap_eq 2

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

theorem canonicalCT05_absolute_fst (K : CT01Data x d G) :
    TopPair.Hom.fst ((actualCT05Data x d G K).relativeExcision) =
      TopCat.ofHom (paddedOriginalWToX x d G K.clock) := by
  change TopPair.Hom.fst (CT05Packet.actualWToXCapsPair x d G K) = _
  unfold CT05Packet.actualWToXCapsPair
  rw [originalWPositiveSeamPairIso_hom]
  rfl

def literalRestrictionTwo := dualH2 (absMap (TopCat.ofHom (literalOriginalWToX x d G)))

theorem actual_CT06_W_absolute_forget_square (K : CT01Data x d G) :
    degreeTwo.map ((actualCT05Data x d G K).e.hom) ≫ forgetTwo (originalWPair x d) =
      forgetTwo (originalXCapsPair x d G) ≫ literalRestrictionTwo x d G := by
  let D := actualCT05Data x d G K
  have h := native_square D.relativeExcision
  rw [canonicalCT05_absolute_fst x d G K] at h
  have H := actual_CT06_same_CT01_clock_absolute_homotopy x d G K
  have hC : TopCat.Homotopy (TopCat.ofHom (literalOriginalWToX x d G))
      (TopCat.ofHom (paddedOriginalWToX x d G K.clock)) := H
  have hh : dualH2 (absMap (TopCat.ofHom (literalOriginalWToX x d G))) =
      dualH2 (absMap (TopCat.ofHom (paddedOriginalWToX x d G K.clock))) :=
    dualH2_homotopy (hC.toSSet.chainComplexMap Z)
  rw [← hh] at h
  rw [D.e_pullback]
  exact h

universe u
theorem actual_CT06_Raw_extension_forget_square (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    actual_CT05_Raw_CT06_extension x d n S ≫ forgetTwo (originalXCapsPair x d S.completion) ≫
      literalRestrictionTwo x d S.completion = forgetTwo (originalWPair x d) := by
  let K := actual_CT01Data x d S.completion
  have h := actual_CT06_W_absolute_forget_square x d S.completion K
  have hr : degreeTwo.map ((actualCT05Data x d S.completion K).e.hom) =
      actual_CT05_Raw_degree_two_restriction x d n S :=
    actual_CT05_Raw_degree_two_iso_forward x d n S
  rw [hr] at h
  rw [← h,← Category.assoc,(actual_CT05_Raw_CT06_extension_inverse x d n S).1,Category.id_comp]

#print axioms canonicalCT05_absolute_fst
#print axioms actual_CT06_Raw_extension_forget_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalAbsoluteForgetSquare

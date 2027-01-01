import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT05
import Mathlib.Algebra.Homology.QuasiIso
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology Opposite
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open CT05Packet CT05ActualOpenRelativeSmall CT05ActualSmallCochainInverse
open CT05OriginalWPairIso CT05NativeCompactChain
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology

private abbrev degreeTwo := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2
private abbrev pairCohomologyTwo (P : TopPair.{0}) :=
  degreeTwo.obj (IntegralCochainsOf.obj (op (P.singularChainComplex Z)))

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)

def actual_CT05_Raw_degree_two_restriction :
    pairCohomologyTwo (originalXCapsPair x d S.completion) ⟶
      pairCohomologyTwo (originalWPair x d) :=
  let K := actual_CT01Data x d S.completion
  degreeTwo.map (IntegralCochainsOf.map (TopPair.singularChainComplexMap
    ((originalWPositiveSeamPairIso x d S.completion K.clock).hom ≫
      actualCT05CompactPairInclusion x d S.completion K.clock ≫
      TopPair.excisionMap (X := TopCat.of (ActualTwoCapAttachment x d S.completion))
        (ambientRetainedOpen x d S.completion) (ambientCapsOpen x d S.completion)) Z).op)

def actual_CT05_Raw_degree_two_iso :
    pairCohomologyTwo (originalXCapsPair x d S.completion) ≅
      pairCohomologyTwo (originalWPair x d) := by
  let K := actual_CT01Data x d S.completion
  let D := actualCT05Data x d S.completion K
  refine ⟨degreeTwo.map D.e.hom,degreeTwo.map D.e.inv,?_,?_⟩
  · rw [← degreeTwo.map_comp,← degreeTwo.map_id]
    exact D.e.homotopyHomInvId.homologyMap_eq 2
  · rw [← degreeTwo.map_comp,← degreeTwo.map_id]
    exact D.e.homotopyInvHomId.homologyMap_eq 2

theorem actual_CT05_Raw_degree_two_iso_forward :
    (actual_CT05_Raw_degree_two_iso x d n S).hom = actual_CT05_Raw_degree_two_restriction x d n S := by
  let K := actual_CT01Data x d S.completion
  exact congrArg (fun f => degreeTwo.map f) (actualCT05Data_literal_excision x d S.completion K)

def actual_CT05_Raw_CT06_extension :
    pairCohomologyTwo (originalWPair x d) ⟶
      pairCohomologyTwo (originalXCapsPair x d S.completion) :=
  (actual_CT05_Raw_degree_two_iso x d n S).inv

theorem actual_CT05_Raw_CT06_extension_inverse :
    actual_CT05_Raw_CT06_extension x d n S ≫ actual_CT05_Raw_degree_two_restriction x d n S = 𝟙 _ ∧
    actual_CT05_Raw_degree_two_restriction x d n S ≫ actual_CT05_Raw_CT06_extension x d n S = 𝟙 _ := by
  rw [← actual_CT05_Raw_degree_two_iso_forward]
  exact ⟨(actual_CT05_Raw_degree_two_iso x d n S).inv_hom_id,
    (actual_CT05_Raw_degree_two_iso x d n S).hom_inv_id⟩

#print axioms actual_CT05_Raw_degree_two_iso_forward
#print axioms actual_CT05_Raw_CT06_extension_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306

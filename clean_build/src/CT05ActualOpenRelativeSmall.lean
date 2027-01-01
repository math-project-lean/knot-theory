import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT01
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05ActualOpenRelativeSmall
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing
open GP031045V2 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "XX" => ActualTwoCapAttachment x d G
local notation "Ret" => ambientRetainedOpen x d G
local notation "Caps" => ambientCapsOpen x d G

abbrev Z := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- The two sets are the actual open sides of the one canonical CT01 cover. -/
def actualCT05Cover : Bool → Set XX
  | false => Ret
  | true => Caps

theorem actualCT05Cover_spec (K : CT01Data x d G) :
    (∀ b, IsOpen (actualCT05Cover x d G b)) ∧
    (⋃ b, actualCT05Cover x d G b) = univ := by
  obtain ⟨hr,hc,hcov⟩ := K.ambient.1
  refine ⟨fun b => by cases b <;> assumption,?_⟩
  apply eq_univ_of_forall
  intro p
  have hp : p ∈ Ret ∪ Caps := hcov.symm ▸ mem_univ p
  rcases hp with h|h
  · exact mem_iUnion.mpr ⟨false,h⟩
  · exact mem_iUnion.mpr ⟨true,h⟩

/-- Actual integral small chains for canonical CT01; this supplies a chain
homotopy inverse and both chain homotopies, not only a quasi-isomorphism. -/
def actualCT05SmallChainHomotopyEquiv (K : CT01Data x d G) :=
  TauCeti.smallSingularChainHomotopyEquiv Z (X := TopCat.of XX)
    (actualCT05Cover x d G) (actualCT05Cover_spec x d G K).1 (actualCT05Cover_spec x d G K).2

theorem actualCT05SmallChainHomotopyEquiv_literal_hom (K : CT01Data x d G) :
    (actualCT05SmallChainHomotopyEquiv x d G K).hom =
      SSet.chainComplexMap ((TopCat.of XX).smallSingularSubcomplex (actualCT05Cover x d G)).ι Z :=
  TauCeti.smallSingularChainHomotopyEquiv_hom Z (X := TopCat.of XX) (actualCT05Cover x d G)
    (actualCT05Cover_spec x d G K).1 (actualCT05Cover_spec x d G K).2

/-- Keep the exact pair and coefficient visible while abstracting ambient
typeclass elaboration before specializing to the physical quotient. -/
def OpenPairIntegralExcision (A0 : TopCat.{0}) (U V : Set A0) (n : ℕ) : Prop :=
  IsIso (TopPair.singularHomologyMap (TopPair.excisionMap (X := A0) U V) Z n)

private theorem openPairExcision_of_open (A0 : TopCat.{0}) (U V : Set A0)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    OpenPairIntegralExcision A0 U V n :=
  TopPair.isIso_singularHomologyMap_excisionMap Z (X := A0) U V
    (by simpa only [hU.interior_eq,hV.interior_eq] using hUV) n

/-- Literal retained-open/overlap → (X,cap-open) integral excision. -/
theorem actualCT05_open_pair_integral_homology_excision (K : CT01Data x d G) (n : ℕ) :
    OpenPairIntegralExcision (TopCat.of XX) Ret Caps n := by
  obtain ⟨hr,hc,hcov⟩ := K.ambient.1
  exact openPairExcision_of_open (TopCat.of XX) Ret Caps hr hc hcov n

#print axioms actualCT05SmallChainHomotopyEquiv_literal_hom
#print axioms actualCT05_open_pair_integral_homology_excision
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05ActualOpenRelativeSmall

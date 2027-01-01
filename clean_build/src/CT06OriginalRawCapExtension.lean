import CT06OriginalCapNaturality
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalRawCapExtension
open DifferentialGeometry.Topology
open CT06NativeCapHomology CT06OriginalCapNaturality CT05Packet

private theorem apply_cap_extension {P Q : TopPair.{0}} (f : P ⟶ Q)
    (e : Hco ℤ P ⟶ Hco ℤ Q) (i : Habs ℤ P ⟶ Habs ℤ Q)
    (hE : e ≫ capRestr ℤ f = 𝟙 _) (hI : absPush ℤ f = i)
    (a : Hco ℤ P) (zW : Htop ℤ P) (zX : Htop ℤ Q)
    (hTop : (topPush ℤ f).hom zW = zX) :
    i.hom (capOnHomology ℤ P a zW) = capOnHomology ℤ Q (e.hom a) zX := by
  have ea : (capRestr ℤ f).hom (e.hom a) = a := ConcreteCategory.congr_hom hE a
  simpa only [hI, ea, hTop] using samePair_cap_natural ℤ f (e.hom a) zW

open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
attribute [local instance] quotientTopology


universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)

abbrev originalRawCapPairMap := actualF x d S.completion (actual_CT01Data x d S.completion)

theorem actual_CT06_capRestr_is_canonical_degree_two :
    capRestr ℤ (originalRawCapPairMap x d n S) = actual_CT05_Raw_degree_two_restriction x d n S := by
  rfl

theorem actual_CT06_Raw_cap_literal_extension
    (aW : Hco ℤ (Wp x d)) (zW : Htop ℤ (Wp x d)) (zX : Htop ℤ (Xp x d S.completion))
    (hTop : (topPush ℤ (originalRawCapPairMap x d n S)).hom zW = zX) :
    (literalPush ℤ x d S.completion).hom (capOnHomology ℤ (Wp x d) aW zW) =
      capOnHomology ℤ (Xp x d S.completion)
        ((actual_CT05_Raw_CT06_extension x d n S).hom aW) zX := by
  have hE : actual_CT05_Raw_CT06_extension x d n S ≫
      capRestr ℤ (originalRawCapPairMap x d n S) = 𝟙 _ :=
    (congrArg (fun g => actual_CT05_Raw_CT06_extension x d n S ≫ g)
      (actual_CT06_capRestr_is_canonical_degree_two x d n S)).trans
      (actual_CT05_Raw_CT06_extension_inverse x d n S).1
  exact apply_cap_extension (originalRawCapPairMap x d n S)
    (actual_CT05_Raw_CT06_extension x d n S) (literalPush ℤ x d S.completion)
    hE (nativeAbsPush_is_literal ℤ x d S.completion (actual_CT01Data x d S.completion)) aW zW zX hTop

#print axioms actual_CT06_capRestr_is_canonical_degree_two
#print axioms actual_CT06_Raw_cap_literal_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalRawCapExtension

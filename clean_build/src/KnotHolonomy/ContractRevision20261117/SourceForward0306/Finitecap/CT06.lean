import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT04
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD02

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Topology Function CategoryTheory AlgebraicTopology DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GP031044Record GP031045V2 GP031050 CT01CurrentActualAmbientOpenCover
open CT06NativeCapHomology CT06OriginalCapNaturality CT06OriginalRawCapExtension
open CT06LiteralGlobalPaddingHomotopy CT06IntersectionPreservation CT06ActualIsomorphisms
open CT04ActualOriginalXGP02CertifiedPositive CT04ActualOriginalXGP02Positive
open CT04ActualOriginalXNamedTop CT05Packet
open CT06OriginalAbsoluteForgetSquare CT06NativeEvaluation CT06AbsoluteEvaluation
attribute [local instance] quotientTopology

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)

/-- The original positive class, fixed by the verified P016/CT04 packet. -/
def CT06OriginalPositiveClass : HabsoluteFour (Xp x d S.completion) :=
  Finitecap.CT04.namedOriginalX x d n S

/-- The literal positive GP02 point marks on the same actual closed X. -/
def CT06OriginalPositiveOrientation : Prop :=
  letI := actualAmbientTopology x d S.completion
  letI := actualTwoCapAttachment_t2Space x d S.completion
  ∀ p : ActualTwoCapAttachment x d S.completion,
    integralAbsoluteToRelative 4 ({p} : Set (ActualTwoCapAttachment x d S.completion))ᶜ
      (CT06OriginalPositiveClass x d n S) =
        actualOriginalGP02PhysicalNativeMark x d S.completion p

namespace CT06Packet
/- These definitions retain the literal field propositions. Separating them
keeps elaboration and generated structure projections within the unchanged
heartbeat limit, without altering any map, coefficient, hypothesis or law. -/

def Positive : Prop :=
  ∀ (T : TopologyData d.disk), T.Conditions →
    CT06OriginalPositiveOrientation x d n S

def TopComparison : Prop :=
  ∀ (T : TopologyData d.disk) (hT : T.Conditions),
    (topPush ℤ (originalRawCapPairMap x d n S)).hom
        (originalRelativeFundamentalClass x d T hT.1) =
      (rho_X (Xp x d S.completion)).hom (CT06OriginalPositiveClass x d n S)

def ExtensionExact (extension : Hco ℤ (Wp x d) ⟶ Hco ℤ (Xp x d S.completion)) : Prop :=
  extension = actual_CT05_Raw_CT06_extension x d n S

def RestrictionExact (restriction : Hco ℤ (Xp x d S.completion) ⟶ Hco ℤ (Wp x d)) : Prop :=
  restriction = actual_CT05_Raw_degree_two_restriction x d n S

def ExtensionRestriction (extension : Hco ℤ (Wp x d) ⟶ Hco ℤ (Xp x d S.completion))
    (restriction : Hco ℤ (Xp x d S.completion) ⟶ Hco ℤ (Wp x d)) : Prop :=
  extension ≫ restriction = 𝟙 (Hco ℤ (Wp x d))

def RestrictionExtension (extension : Hco ℤ (Wp x d) ⟶ Hco ℤ (Xp x d S.completion))
    (restriction : Hco ℤ (Xp x d S.completion) ⟶ Hco ℤ (Wp x d)) : Prop :=
  restriction ≫ extension = 𝟙 (Hco ℤ (Xp x d S.completion))

def InclusionIsoHom (inclusionIso : Habs ℤ (Wp x d) ≅ Habs ℤ (Xp x d S.completion)) : Prop :=
  inclusionIso.hom = literalPush ℤ x d S.completion

def CapNaturality (extension : Hco ℤ (Wp x d) ⟶ Hco ℤ (Xp x d S.completion)) : Prop :=
  ∀ (T : TopologyData d.disk) (hT : T.Conditions)
      (a : Hco ℤ (Wp x d)),
    D_X (Xp x d S.completion) (CT06OriginalPositiveClass x d n S) (extension.hom a) =
      (literalPush ℤ x d S.completion).hom (D_W x d T hT.1 a)

def ForgetSquare (extension : Hco ℤ (Wp x d) ⟶ Hco ℤ (Xp x d S.completion)) : Prop :=
  extension ≫ forgetTwo (Xp x d S.completion) ≫
    literalRestrictionTwo x d S.completion = forgetTwo (Wp x d)

def DXBijective : Prop :=
  ∀ (T : TopologyData d.disk), T.Conditions →
    Function.Bijective (D_X (Xp x d S.completion) (CT06OriginalPositiveClass x d n S))

def PairingPreservation (dX_bijective : DXBijective x d n S) : Prop :=
  ∀ (T : TopologyData d.disk) (hT : T.Conditions)
      (h k : integralSingularHomology 2 (GlobalBlowup d.disk)),
    Q_X (Xp x d S.completion) (CT06OriginalPositiveClass x d n S)
        (dX_bijective T hT)
        ((literalPush ℤ x d S.completion).hom h)
        ((literalPush ℤ x d S.completion).hom k) = T.pairing h k

end CT06Packet

/-- The material original CT06 provider. Every original T and its full Conditions
is retained. The top class, cap, coefficients and literal W-to-X map are fixed;
none of their desired conclusions is an input to this structure's constructor. -/
structure CT06Data where
  positive : CT06Packet.Positive x d n S
  top_comparison : CT06Packet.TopComparison x d n S
  extension : Hco ℤ (Wp x d) ⟶ Hco ℤ (Xp x d S.completion)
  extension_exact : CT06Packet.ExtensionExact x d n S extension
  restriction : Hco ℤ (Xp x d S.completion) ⟶ Hco ℤ (Wp x d)
  restriction_exact : CT06Packet.RestrictionExact x d n S restriction
  extension_restriction : CT06Packet.ExtensionRestriction x d n S extension restriction
  restriction_extension : CT06Packet.RestrictionExtension x d n S extension restriction
  inclusionIso : Habs ℤ (Wp x d) ≅ Habs ℤ (Xp x d S.completion)
  inclusionIso_hom : CT06Packet.InclusionIsoHom x d n S inclusionIso
  cap_naturality : CT06Packet.CapNaturality x d n S extension
  forget_square : CT06Packet.ForgetSquare x d n S extension
  dX_bijective : CT06Packet.DXBijective x d n S
  pairing_preservation : CT06Packet.PairingPreservation x d n S dX_bijective

/-- Full original provider from Raw, reusing CP005, actual CT05, the actual
Mayer-Vietoris isomorphism, and the verified positive CT04 packet. -/
def actual_CT06Data_fromRaw : CT06Data x d n S := by
  letI := actual_CT06_literalPush_isIso x d n S
  exact {
    positive := fun T hT =>
      actual_CT04_original_lift_certified_GP02_positive x d S.completion
        (actual_CT01Data x d S.completion) T hT.1
    top_comparison := fun T hT =>
      Finitecap.CT04.actual_CT06_CP005_top_from_frozen_CT04_packet x d n S T hT
    extension := actual_CT05_Raw_CT06_extension x d n S
    extension_exact := rfl
    restriction := actual_CT05_Raw_degree_two_restriction x d n S
    restriction_exact := rfl
    extension_restriction := (actual_CT05_Raw_CT06_extension_inverse x d n S).1
    restriction_extension := (actual_CT05_Raw_CT06_extension_inverse x d n S).2
    inclusionIso := asIso (literalPush ℤ x d S.completion)
    inclusionIso_hom := rfl
    cap_naturality := fun T hT a =>
      actual_CT06_D_X_extension x d n S T hT.1 (CT06OriginalPositiveClass x d n S)
        (Finitecap.CT04.actual_CT06_CP005_top_from_frozen_CT04_packet x d n S T hT) a
    forget_square := actual_CT06_forget_extension x d n S
    dX_bijective := fun T hT =>
      actual_CT06_D_X_bijective x d n S T hT (CT06OriginalPositiveClass x d n S)
        (Finitecap.CT04.actual_CT06_CP005_top_from_frozen_CT04_packet x d n S T hT)
    pairing_preservation := fun T hT h k =>
      actual_CT06_Raw_pairing_preservation x d n S T hT (CT06OriginalPositiveClass x d n S)
        (Finitecap.CT04.actual_CT06_CP005_top_from_frozen_CT04_packet x d n S T hT) h k
  }

namespace CT06Data
variable {x d n S} (D : CT06Data x d n S)

/-- The inverse of the actual integral W-to-X map in the provider. -/
def inclusionInverse : Habs ℤ (Xp x d S.completion) ⟶ Habs ℤ (Wp x d) :=
  D.inclusionIso.inv

theorem inclusion_left_inverse :
    literalPush ℤ x d S.completion ≫ D.inclusionInverse = 𝟙 (Habs ℤ (Wp x d)) := by
  rw [← D.inclusionIso_hom]
  exact D.inclusionIso.hom_inv_id

theorem inclusion_right_inverse :
    D.inclusionInverse ≫ literalPush ℤ x d S.completion =
      𝟙 (Habs ℤ (Xp x d S.completion)) := by
  rw [← D.inclusionIso_hom]
  exact D.inclusionIso.inv_hom_id

/-- This is the same cap inverse used by the intrinsic Q_X definition. -/
def capEquiv (T : TopologyData d.disk) (hT : T.Conditions) :
    Hco ℤ (Xp x d S.completion) ≃ Habs ℤ (Xp x d S.completion) :=
  Equiv.ofBijective (D_X (Xp x d S.completion) (CT06OriginalPositiveClass x d n S))
    (D.dX_bijective T hT)

def capInverse (T : TopologyData d.disk) (hT : T.Conditions) :
    Habs ℤ (Xp x d S.completion) → Hco ℤ (Xp x d S.completion) :=
  (D.capEquiv T hT).symm

theorem capInverse_left (T : TopologyData d.disk) (hT : T.Conditions)
    (a : Hco ℤ (Xp x d S.completion)) :
    D.capInverse T hT (D_X (Xp x d S.completion) (CT06OriginalPositiveClass x d n S) a) = a :=
  (D.capEquiv T hT).symm_apply_apply a

theorem capInverse_right (T : TopologyData d.disk) (hT : T.Conditions)
    (h : Habs ℤ (Xp x d S.completion)) :
    D_X (Xp x d S.completion) (CT06OriginalPositiveClass x d n S) (D.capInverse T hT h) = h :=
  (D.capEquiv T hT).apply_symm_apply h

/-- Original cap-inverse, forget-support, absolute-evaluation form on X.
No reference to T.pairing occurs in this definition. -/
def form (T : TopologyData d.disk) (hT : T.Conditions) :
    Habs ℤ (Xp x d S.completion) → Habs ℤ (Xp x d S.completion) → ℤ :=
  Q_X (Xp x d S.completion) (CT06OriginalPositiveClass x d n S) (D.dX_bijective T hT)

theorem form_intrinsic (T : TopologyData d.disk) (hT : T.Conditions)
    (h k : Habs ℤ (Xp x d S.completion)) :
    D.form T hT h k = CT06AbsoluteEvaluation.absoluteEvaluate (Xp x d S.completion)
      ((forgetTwo (Xp x d S.completion)).hom (D.capInverse T hT h)) k := rfl

theorem capInverse_independent (T U : TopologyData d.disk)
    (hT : T.Conditions) (hU : U.Conditions) : D.capInverse T hT = D.capInverse U hU := rfl

theorem form_independent (T U : TopologyData d.disk)
    (hT : T.Conditions) (hU : U.Conditions) : D.form T hT = D.form U hU := rfl

/-- The provider's material isomorphism preserves the original pairing. -/
theorem inclusionIso_isometry (T : TopologyData d.disk) (hT : T.Conditions)
    (h k : integralSingularHomology 2 (GlobalBlowup d.disk)) :
    D.form T hT (D.inclusionIso.hom.hom h) (D.inclusionIso.hom.hom k) = T.pairing h k := by
  rw [D.inclusionIso_hom]
  exact D.pairing_preservation T hT h k

/-- Equivalent full-X inverse readback, using the actual inverse, not a
replacement definition of the intersection form. -/
theorem form_via_inclusion_inverse (T : TopologyData d.disk) (hT : T.Conditions)
    (h k : Habs ℤ (Xp x d S.completion)) :
    D.form T hT h k = T.pairing (D.inclusionInverse.hom h) (D.inclusionInverse.hom k) := by
  have hh := ConcreteCategory.congr_hom D.inclusion_right_inverse h
  have hk := ConcreteCategory.congr_hom D.inclusion_right_inverse k
  have hp := D.pairing_preservation T hT (D.inclusionInverse.hom h) (D.inclusionInverse.hom k)
  change (literalPush ℤ x d S.completion).hom (D.inclusionInverse.hom h) = h at hh
  change (literalPush ℤ x d S.completion).hom (D.inclusionInverse.hom k) = k at hk
  rw [hh,hk] at hp
  exact hp
end CT06Data

#print axioms actual_CT06Data_fromRaw
#print axioms CT06Data.inclusion_left_inverse
#print axioms CT06Data.inclusion_right_inverse
#print axioms CT06Data.capInverse_left
#print axioms CT06Data.capInverse_right
#print axioms CT06Data.form_intrinsic
#print axioms CT06Data.inclusionIso_isometry
#print axioms CT06Data.form_via_inclusion_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306

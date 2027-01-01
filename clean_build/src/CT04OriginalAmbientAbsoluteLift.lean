import CT04ActualXSamePointH4Injectivity
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalAmbientAbsoluteLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph
open _root_.Topology









open _root_.Topology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph
open CT05CompactCutPair CT05OriginalWPairIso CT05ActualOpenRelativeSmall CT05NativeCompactChain CT05Packet
open CT04OriginalPointExcision CT04ActualCapAbsoluteDetection CT04CanonicalCapRelativeH4Excision
open CT04ActualOriginalWRegularPointInjection CT04ActualOriginalWAllPointInjection CT04NativeRelativePairBridge
open CT04ActualInteriorPunctureAvoidance

open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open CT04ActualXSamePointH4Injectivity

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "V" => ambientCapsOpen x d G
local notation "J" => AmbientBoundary d.disk

/-- Actual H3 of the two cap opens gives surjectivity of the literal
integral absolute-to-relative map, by the native pair exact sequence. -/
theorem actual_CT04_absolute_into_actual_caps_surjective :
    let := actualAmbientTopology x d G
    Surjective (integralAbsoluteToRelative 4 V) := by
  let := actualAmbientTopology x d G
  change Surjective (integralAbsoluteToRelative 4 V)
  let S := integralRelativeChainSequence V
  let H := integralRelativeChainSequence_shortExact V
  have hz : IsZero (integralSingularHomology 3 ↥V) :=
    actual_CT01_ambient_caps_positive_integral_zero x d G 3 (by decide)
  have e : Epi (HomologicalComplex.homologyMap S.g 4) :=
    (H.homology_exact₃ 4 3 rfl).epi_f (hz.eq_of_tgt _ _)
  exact (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyMap S.g 4)).mp e

def actual_CT04_absolute_to_actual_caps_equiv :
    let := actualAmbientTopology x d G
    integralSingularHomology 4 X ≃ₗ[ℤ] integralRelativeHomology 4 V := by
  let := actualAmbientTopology x d G
  exact LinearEquiv.ofBijective (integralAbsoluteToRelative 4 V)
    ⟨actual_CT04_absolute_into_actual_caps_injective x d G,
     actual_CT04_absolute_into_actual_caps_surjective x d G⟩

theorem actual_CT04_absolute_to_actual_caps_equiv_readback :
    let := actualAmbientTopology x d G
    (actual_CT04_absolute_to_actual_caps_equiv x d G).toLinearMap =
      integralAbsoluteToRelative 4 V := rfl

theorem actual_CT04_literal_pad_maps_boundary (K : CT01Data x d G) :
    let := actualAmbientTopology x d G
    MapsTo (actualCT04CanonicalPaddedPointMap x d G K) (J : Set W) V := by
  let := actualAmbientTopology x d G
  change MapsTo (actualCT04CanonicalPaddedPointMap x d G K) (J : Set W) V
  intro z hz
  let F := (actualCT05Data x d G K).relativeExcision
  let v : ↥V := TopPair.Hom.snd F ⟨z,hz⟩
  have e : v.val = actualCT04CanonicalPaddedPointMap x d G K z :=
    TopPair.Hom.w_apply F ⟨z,hz⟩
  exact e ▸ v.property

/-- The native original boundary class, pushed via the literal canonical
CT05 pair, without choosing a signed ambient chain or retained local point. -/
def actual_CT04_original_padded_relative_class (K : CT01Data x d G) :
    let := actualAmbientTopology x d G
    integralRelativeHomology 4 V := by
  let := actualAmbientTopology x d G
  exact integralRelativeHomologyMap 4 (actualCT04CanonicalPaddedPointMap x d G K)
    (actual_CT04_literal_pad_maps_boundary x d G K)
    (actualOriginalAmbientRelativeFourClass d.disk)

theorem actual_CT04_literal_pad_pair_readback (K : CT01Data x d G) :
    TopPair.ofSubsetMap (TopCat.ofHom (actualCT04CanonicalPaddedPointMap x d G K))
      (actual_CT04_literal_pad_maps_boundary x d G K) =
        (actualCT05Data x d G K).relativeExcision := by
  apply TopPair.hom_ext_of_fst
  rfl

/-- Independent, canonical absolute lift of the original native W class.
No claim that an independently specified global positive [X] agrees with it. -/
def actual_CT04_original_ambient_absolute_lift (K : CT01Data x d G) :
    let := actualAmbientTopology x d G
    integralSingularHomology 4 X := by
  let := actualAmbientTopology x d G
  exact (actual_CT04_absolute_to_actual_caps_equiv x d G).symm
    (actual_CT04_original_padded_relative_class x d G K)

theorem actual_CT04_original_ambient_absolute_lift_unique (K : CT01Data x d G) :
    let := actualAmbientTopology x d G
    integralAbsoluteToRelative 4 V (actual_CT04_original_ambient_absolute_lift x d G K) =
      actual_CT04_original_padded_relative_class x d G K ∧
    ∀ z : integralSingularHomology 4 X,
      integralAbsoluteToRelative 4 V z = actual_CT04_original_padded_relative_class x d G K →
        z = actual_CT04_original_ambient_absolute_lift x d G K := by
  let := actualAmbientTopology x d G
  have eq : integralAbsoluteToRelative 4 V (actual_CT04_original_ambient_absolute_lift x d G K) =
      actual_CT04_original_padded_relative_class x d G K :=
    (actual_CT04_absolute_to_actual_caps_equiv x d G).apply_symm_apply _
  exact ⟨eq,fun z hz => actual_CT04_absolute_into_actual_caps_injective x d G (hz.trans eq.symm)⟩

#print axioms actual_CT04_absolute_into_actual_caps_surjective
#print axioms actual_CT04_absolute_to_actual_caps_equiv_readback
#print axioms actual_CT04_literal_pad_pair_readback
#print axioms actual_CT04_original_ambient_absolute_lift_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04OriginalAmbientAbsoluteLift

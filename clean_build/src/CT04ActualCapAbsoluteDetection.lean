import CT04OriginalPointExcision
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualCapAbsoluteDetection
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

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "J" => AmbientBoundary d.disk
local notation "Piece" => capAttachmentOriginalPiece x d G


open CT04ActualInteriorPunctureAvoidance
local notation "V" => ambientCapsOpen x d G

/-- The exact native original X absolute H4 already injects into the actual
cap-complement quotient H4(X,V), since the same two actual caps have H4=0. -/
theorem actual_CT04_absolute_into_actual_caps_injective :
    let := actualAmbientTopology x d G
    Injective (integralAbsoluteToRelative 4 V) := by
  let := actualAmbientTopology x d G
  change Injective (integralAbsoluteToRelative 4 V)
  let p := integralAbsoluteToRelative 4 V
  let f := integralSingularHomologyMap 4 (singularSubspaceInclusion V)
  have hz : IsZero (integralSingularHomology 4 ↥V) :=
    actual_CT01_ambient_caps_positive_integral_zero x d G 4 (by decide)
  have zero : ModuleCat.ofHom f = 0 := hz.eq_of_src _ _
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm ?_ bot_le
  intro v hv
  change p v = 0 at hv
  obtain ⟨u,hu⟩ := (integralRelative_exact_absolute 4 V v).mp hv
  change f u = v at hu
  have fu : f u = 0 := ConcreteCategory.congr_hom zero u
  exact (Submodule.mem_bot ℤ).2 (hu.symm.trans fu)

/-- Native factorization of the EXACT same actual X point restriction at
jW(q) through the actual cap quotient. No choice of a relative class is
made in this geometric square. -/
theorem actual_CT04_caps_to_puncture_factors (q : W)
    (hq : q ∉ (J : Set W)) :
    let := actualAmbientTopology x d G
    let jW := actualCT09WInX x d G
    ∃ h : MapsTo (ContinuousMap.id X) V ({jW q}:Set X)ᶜ,
      integralAbsoluteToRelative 4 ({jW q}:Set X)ᶜ =
        (integralRelativeHomologyMap 4 (ContinuousMap.id X) h).comp
          (integralAbsoluteToRelative 4 V) := by
  let := actualAmbientTopology x d G
  let jW := actualCT09WInX x d G
  dsimp only
  have hv : jW q ∉ V := actual_CT04_caps_avoid_literal_interior_core x d G q hq
  have h : MapsTo (ContinuousMap.id X) V ({jW q}:Set X)ᶜ := by
    intro z hz e
    change z = jW q at e
    exact hv (e ▸ hz)
  refine ⟨h,?_⟩
  have e := integralAbsoluteToRelative_natural 4 (ContinuousMap.id X) h
  rw [integralSingularHomologyMap_id, LinearMap.comp_id] at e
  exact e

#print axioms actual_CT04_absolute_into_actual_caps_injective
#print axioms actual_CT04_caps_to_puncture_factors
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualCapAbsoluteDetection

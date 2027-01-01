import CT04ActualXSamePointH4Injectivity
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualXRationalSamePointUniqueness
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

open CT04ActualXSamePointH4Injectivity CT04ActualSamePointAbsoluteCalibration
open CT01OriginalCT08LiteralRationalUniqueness

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "J" => AmbientBoundary d.disk

/-- Same true absolute-to-point detector, over the literal historical
rational absolute and support homology recipient, via actual coefficient
naturality and denominator clearing. -/
theorem actual_CT04_X_same_point_rational_H4_injective (K : CT01Data x d G)
    (q : W) (hq : q ∉ (J:Set W)) :
    let := actualAmbientTopology x d G
    Injective (absoluteRestriction 4 ({actualCT09WInX x d G q}:Set X)).hom := by
  let := actualAmbientTopology x d G
  exact rationalAbsoluteRestriction_injective_of_integral 4 _
    (actual_CT04_X_same_point_H4_injective x d G K q hq)

/-- The supplied exact same closed chain, not a reselected representative,
defines the unique rational absolute class having its original signed
point-chain mark. Use the actual shared CT04 primal chain directly.
This theorem does not presume a unit calibration for that signed mark. -/
theorem actual_CT04_X_unique_rational_of_literal_closed_chain
    (K : CT01Data x d G) (q : W) (hq : q ∉ (J:Set W)) :
    let := actualAmbientTopology x d G
    let p := actualCT09WInX x d G q
    let A : Set X := ({p}:Set X)ᶜ
    ∀ (Z m : (chains X).X 4) (hZ : (chains X).d 4 3 Z = 0),
      HomologousModulo 4 A Z m →
      ∃ u : LinearMap.ker ((integralRelativeChains A).sc 4).g.hom,
        u.val = ((integralRelativeChainSequence A).g.f 4).hom m ∧
        let μ := (integerToRationalRelativeH A 4).hom
          (moduleHomologyClass ((integralRelativeChains A).sc 4) u)
        (absoluteRestriction 4 {p}).hom
            ((integerToRationalAbsoluteH X 4).hom (actualClosedFourClass Z hZ)) = μ ∧
          ∃! w : AbsoluteH X 4, (absoluteRestriction 4 {p}).hom w = μ := by
  let := actualAmbientTopology x d G
  let p := actualCT09WInX x d G q
  let A : Set X := ({p}:Set X)ᶜ
  dsimp only
  intro Z m hZ hm
  obtain ⟨u,hu,read⟩ := literal_four_relative_readback A Z m hZ hm
  let w := (integerToRationalAbsoluteH X 4).hom (actualClosedFourClass Z hZ)
  let μ := (integerToRationalRelativeH A 4).hom
    (moduleHomologyClass ((integralRelativeChains A).sc 4) u)
  have readQ : (absoluteRestriction 4 {p}).hom w = μ :=
    (integerToRationalAbsoluteH_restrict 4 {p} (actualClosedFourClass Z hZ)).trans
      (congrArg (integerToRationalRelativeH A 4).hom read)
  exact ⟨u,hu,readQ,literal_rational_four_unique_of_point_injective p μ
    (actual_CT04_X_same_point_rational_H4_injective x d G K q hq) w readQ⟩

#print axioms actual_CT04_X_same_point_rational_H4_injective
#print axioms actual_CT04_X_unique_rational_of_literal_closed_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualXRationalSamePointUniqueness

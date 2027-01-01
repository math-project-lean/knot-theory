import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT06
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT08
import CT09SelectedNamedAbsoluteClass

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P027CT09Boundary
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

open CT09ActualPrismAbsoluteChain CT01OriginalCT08SelectedClockReceiver
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open CT09SelectedNamedAbsoluteClass
open CT06IntersectionPreservation CT06OriginalCapNaturality CT06NativeCapHomology
open CT06LiteralGlobalPaddingHomotopy CT06ActualIsomorphisms
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "G" => S.completion
local notation "XX" => ActualTwoCapAttachment x d G
local notation "YS" => OriginalSigma x d G

/-- The archived signed CT09 input and canonical CT06 use the identical
original W-to-X map, on the same actual ambient topology. -/
theorem actual_CT09_CT06_literal_inclusion :
    letI := actualAmbientTopology x d G
    actualCT09WInX x d G = literalOriginalWToX x d G := by
  rfl

/-- P027's CT09 provider boundary: the genuine selected CT08 signed cap class
is pushed through the original integral inclusion, and the new canonical
CT06 field evaluates its self-pairing. This is a call to the supplied CT06
output; it does not construct or claim the whole downstream CT09Data. -/
theorem actual_CT09_selected_surface_canonical_CT06_self_pairing
    (T : EndpointIndexContracts.TopologyData d.disk) (hT : T.Conditions) :
    letI := actualAmbientTopology x d G
    ∃ (w : AbsoluteH YS 2) (Z : (chains YS).X 2) (hZ : (chains YS).d 2 1 Z = 0),
      (integerToRationalAbsoluteH YS 2).hom
          (classOfActualClosedTwoChain x d G Z hZ) = w ∧
      integralSingularHomologyMap 2 (actualCT09SigmaInX x d G)
          (classOfActualClosedTwoChain x d G Z hZ) =
        integralSingularHomologyMap 2 (literalOriginalWToX x d G) T.surface ∧
      ((rationalHomology 2).map
          (qPush (TopCat.ofHom (actualCT09SigmaInX x d G)))).hom w =
        (integerToRationalAbsoluteH XX 2).hom
          (integralSingularHomologyMap 2 (literalOriginalWToX x d G) T.surface) ∧
      (actual_CT06Data_fromRaw x d n S).form T hT
          (integralSingularHomologyMap 2 (actualCT09SigmaInX x d G)
            (classOfActualClosedTwoChain x d G Z hZ))
          (integralSingularHomologyMap 2 (actualCT09SigmaInX x d G)
            (classOfActualClosedTwoChain x d G Z hZ)) =
        T.pairing T.surface T.surface := by
  letI := actualAmbientTopology x d G
  let K := actual_CT01Data x d G
  let Q := actual_CT08Data_fromRaw x d n S
  obtain ⟨_,_,w,_,_,_,F⟩ := Q.positiveCappings
  obtain ⟨Z,hZ,hr,hi,hq⟩ :=
    CT09SelectedNamedAbsoluteClass.actual_CT09_selected_CT08_actual_absolute_class
      x d G T hT.2.2.2 hT.2.1 K.clock w F
  rw [actual_CT09_CT06_literal_inclusion x d n S] at hi hq
  refine ⟨w,Z,hZ,hr,hi,hq,?_⟩
  rw [hi]
  exact (actual_CT06Data_fromRaw x d n S).pairing_preservation
    T hT T.surface T.surface

#print axioms actual_CT09_CT06_literal_inclusion
#print axioms actual_CT09_selected_surface_canonical_CT06_self_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P027CT09Boundary

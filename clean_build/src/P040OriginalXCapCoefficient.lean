import P040CT06CapClassCoefficient
import P040OriginalXPositiveCoefficient
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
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
open CT01ActualOutgoingAbsCoordinate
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

open DG01 DG01.RationalCap
variable (C : CT06Data x d n S) (D : CT09Data x d n S C)

lemma originalIntegralSurfaceDual_cap (T : TopologyData d.disk) (hT : T.Conditions) :
    D_X (Xp x d G) (CT06OriginalPositiveClass x d n S)
      (NE02.ct09SurfaceDual x d n S C D T hT) =
        NE02.ct09SigmaClass x d n S C D T hT := by
  change C.capEquiv T hT ((C.capEquiv T hT).symm _) = _
  exact (C.capEquiv T hT).apply_symm_apply _

/-- Exact original CT09 surface dual, original positive X, and original
surface class, now represented by the literal rational AW cap. -/
theorem originalRationalSurfaceDual_cap_representatives
    (T : TopologyData d.disk) (hT : T.Conditions) :
    ∃ (aQ : ((qDual (TopCat.of XX)).sc 2).g.hom.ker)
      (zQ : ((awQChains (TopCat.of XX)).sc 4).g.hom.ker)
      (bQ : ((awQChains (TopCat.of XX)).sc 2).g.hom.ker),
      moduleHomologyClass ((qDual (TopCat.of XX)).sc 2) aQ =
        originalRationalSurfaceDual x d n S C D T hT ∧
      moduleHomologyClass ((awQChains (TopCat.of XX)).sc 4) zQ =
        originalRationalPositiveClass x d n S ∧
      bQ.val = (rationalAWChains (TopCat.of XX) 2 2 aQ.val).hom zQ.val ∧
      moduleHomologyClass ((awQChains (TopCat.of XX)).sc 2) bQ =
        originalRationalSigmaClass x d n S C D T hT := by
  obtain ⟨aQ,zQ,bQ,ha,hz,hb,hbc⟩ := ct06_cap_coefficient_representatives
    (Xp x d G) (CT06OriginalPositiveClass x d n S)
      (NE02.ct09SurfaceDual x d n S C D T hT)
  refine ⟨aQ,zQ,bQ,ha,hz,hb,?_⟩
  exact hbc.trans (congrArg (homologyCoefficientMap (TopCat.of XX) 2).hom
    (originalIntegralSurfaceDual_cap x d n S C D T hT))

#print axioms originalIntegralSurfaceDual_cap
#print axioms originalRationalSurfaceDual_cap_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX

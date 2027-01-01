import P040ClosedXReceiver
import P040CT06RationalEvaluation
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

def originalRationalSigmaClass (T : TopologyData d.disk) (hT : T.Conditions) :
    (awQChains (TopCat.of XX)).homology 2 :=
  (homologyCoefficientMap (TopCat.of XX) 2).hom
    (NE02.ct09SigmaClass x d n S C D T hT)

def originalRationalSurfaceDual (T : TopologyData d.disk) (hT : T.Conditions) :
    (qDual (TopCat.of XX)).homology 2 :=
  ct06RationalForgottenClass (Xp x d G) (NE02.ct09SurfaceDual x d n S C D T hT)

def originalRationalSurfaceEvaluation (T : TopologyData d.disk) (hT : T.Conditions) :
    (awQChains (TopCat.of XX)).homology 2 →ₗ[ℚ] ℚ :=
  ct06RationalEvaluation (Xp x d G) (NE02.ct09SurfaceDual x d n S C D T hT)

theorem originalRationalSelfIntersection (T : TopologyData d.disk) (hT : T.Conditions) :
    originalRationalSurfaceEvaluation x d n S C D T hT
      (originalRationalSigmaClass x d n S C D T hT) =
        (NE02.ct09SelfIntersection x d n S C D T hT : ℚ) := by
  exact ct06AbsoluteEvaluation_coefficient (Xp x d G)
    ((CT06OriginalAbsoluteForgetSquare.forgetTwo (Xp x d G)).hom
      (NE02.ct09SurfaceDual x d n S C D T hT))
    (NE02.ct09SigmaClass x d n S C D T hT)

theorem originalGraph_rational_class (T : TopologyData d.disk) (hT : T.Conditions)
    (g : C(YS,XX)) (H : (actualCT09SigmaInX x d G).Homotopy g) :
    (HomologicalComplex.homologyMap (qPush (TopCat.ofHom g)) 2).hom
      ((homologyCoefficientMap (TopCat.of YS) 2).hom (D.integralSurface T hT)) =
        originalRationalSigmaClass x d n S C D T hT := by
  have he := ConcreteCategory.congr_hom (PD06.ct08_actual_absolute_ZQ_natural g 2)
    (D.integralSurface T hT)
  change (homologyCoefficientMap (TopCat.of XX) 2).hom
    (integralSingularHomologyMap 2 g (D.integralSurface T hT)) = _ at he
  rw [P040ClosedX.originalGraph_integral_class x d n S C D T hT g H] at he
  exact he.symm

theorem originalGraph_rational_evaluation (T : TopologyData d.disk) (hT : T.Conditions)
    (g : C(YS,XX)) (H : (actualCT09SigmaInX x d G).Homotopy g) :
    originalRationalSurfaceEvaluation x d n S C D T hT
      ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom g)) 2).hom
        ((homologyCoefficientMap (TopCat.of YS) 2).hom (D.integralSurface T hT))) =
          (NE02.ct09SelfIntersection x d n S C D T hT : ℚ) := by
  rw [originalGraph_rational_class x d n S C D T hT g H,
    originalRationalSelfIntersection]

theorem originalGraph_rational_original_pairing (T : TopologyData d.disk) (hT : T.Conditions)
    (g : C(YS,XX)) (H : (actualCT09SigmaInX x d G).Homotopy g) :
    originalRationalSurfaceEvaluation x d n S C D T hT
      ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom g)) 2).hom
        ((homologyCoefficientMap (TopCat.of YS) 2).hom (D.integralSurface T hT))) =
          (T.pairing T.surface T.surface : ℚ) := by
  rw [originalGraph_rational_evaluation x d n S C D T hT g H,
    NE02.ct09SelfIntersection_original]

#print axioms originalRationalSurfaceDual
#print axioms originalRationalSelfIntersection
#print axioms originalGraph_rational_class
#print axioms originalGraph_rational_original_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX

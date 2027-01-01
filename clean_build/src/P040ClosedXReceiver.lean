import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE02
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ClosedX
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

/-- Material cap isomorphism for the same original integral closed X;
the proof of bijectivity is the verified CT06 provider, never a new premise. -/
def originalClosedXCapIso (T : TopologyData d.disk) (hT : T.Conditions) :
    Hco ℤ (Xp x d G) ≃ Habs ℤ (Xp x d G) :=
  (actual_CT06Data_fromRaw x d n S).capEquiv T hT

theorem originalClosedXCapIso_apply (T : TopologyData d.disk) (hT : T.Conditions)
    (a : Hco ℤ (Xp x d G)) :
    originalClosedXCapIso x d n S T hT a =
      D_X (Xp x d G) (CT06OriginalPositiveClass x d n S) a := rfl

variable (C : CT06Data x d n S) (D : CT09Data x d n S C)

/-- Apply a geometric scaling homotopy to the original integral CT09
surface. The map and the original class retain their exact X and Sigma. -/
theorem originalGraph_integral_class (T : TopologyData d.disk) (hT : T.Conditions)
    (g : C(YS, XX)) (H : (actualCT09SigmaInX x d G).Homotopy g) :
    integralSingularHomologyMap 2 g (D.integralSurface T hT) =
      NE02.ct09SigmaClass x d n S C D T hT := by
  exact (congrArg (fun f => f (D.integralSurface T hT))
    (integralSingularHomologyMap_homotopic 2 ⟨H⟩)).symm

/-- The same integral cap-inverse/forget/evaluation before any local
signed-count argument. No equality of a count is assumed here. -/
theorem originalGraph_integral_evaluation (T : TopologyData d.disk) (hT : T.Conditions)
    (g : C(YS, XX)) (H : (actualCT09SigmaInX x d G).Homotopy g) :
    CT06AbsoluteEvaluation.absoluteEvaluate (Xp x d G)
        ((CT06OriginalAbsoluteForgetSquare.forgetTwo (Xp x d G)).hom
          (NE02.ct09SurfaceDual x d n S C D T hT))
        (integralSingularHomologyMap 2 g (D.integralSurface T hT)) =
      NE02.ct09SelfIntersection x d n S C D T hT := by
  rw [originalGraph_integral_class x d n S C D T hT g H]
  rfl

theorem originalGraph_original_pairing (T : TopologyData d.disk) (hT : T.Conditions)
    (g : C(YS, XX)) (H : (actualCT09SigmaInX x d G).Homotopy g) :
    CT06AbsoluteEvaluation.absoluteEvaluate (Xp x d G)
        ((CT06OriginalAbsoluteForgetSquare.forgetTwo (Xp x d G)).hom
          (NE02.ct09SurfaceDual x d n S C D T hT))
        (integralSingularHomologyMap 2 g (D.integralSurface T hT)) =
      T.pairing T.surface T.surface := by
  rw [originalGraph_integral_evaluation x d n S C D T hT g H,
    NE02.ct09SelfIntersection_original]

#print axioms originalClosedXCapIso
#print axioms originalClosedXCapIso_apply
#print axioms originalGraph_integral_class
#print axioms originalGraph_integral_evaluation
#print axioms originalGraph_original_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ClosedX


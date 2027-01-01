import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT09
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02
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


variable (C : CT06Data x d n S) (D : CT09Data x d n S C)

/-- The actual integral surface class at the original NE02 self-intersection
port. The same signed CT08 class is included into the same closed X. -/
def ct09SigmaClass (T : TopologyData d.disk) (hT : T.Conditions) : Habs ℤ (Xp x d G) := by
  letI := actualAmbientTopology x d G
  exact integralSingularHomologyMap 2 (actualCT09SigmaInX x d G) (D.integralSurface T hT)

/-- The actual compactly-supported dual from the fixed positive [X]. This is
the literal cap inverse needed by the original diagonal/Kronecker receiver. -/
def ct09SurfaceDual (T : TopologyData d.disk) (hT : T.Conditions) : Hco ℤ (Xp x d G) :=
  C.capInverse T hT (ct09SigmaClass x d n S C D T hT)

/-- The intrinsic signed self-intersection evaluated at the same class.
It is not defined from T.pairing or from a separately supplied integer. -/
def ct09SelfIntersection (T : TopologyData d.disk) (hT : T.Conditions) : ℤ :=
  CT06AbsoluteEvaluation.absoluteEvaluate (Xp x d G)
    ((CT06OriginalAbsoluteForgetSquare.forgetTwo (Xp x d G)).hom (ct09SurfaceDual x d n S C D T hT))
    (ct09SigmaClass x d n S C D T hT)

theorem ct09SigmaClass_original (T : TopologyData d.disk) (hT : T.Conditions) :
    ct09SigmaClass x d n S C D T hT = (literalPush ℤ x d G).hom T.surface :=
  D.integralSurface_image T hT

theorem ct09SurfaceDual_cap (T : TopologyData d.disk) (hT : T.Conditions) :
    D_X (Xp x d G) (CT06OriginalPositiveClass x d n S)
      (ct09SurfaceDual x d n S C D T hT) = ct09SigmaClass x d n S C D T hT :=
  C.capInverse_right T hT (ct09SigmaClass x d n S C D T hT)

/-- Actual CT09 application in the original NE02 typed module: the original
cap-inverse/forget-support/Kronecker value on [Sigma] is the same T self-pair.
The full normal-tube/zero-count construction remains P055's owned output. -/
theorem ct09SelfIntersection_original (T : TopologyData d.disk) (hT : T.Conditions) :
    ct09SelfIntersection x d n S C D T hT = T.pairing T.surface T.surface := by
  calc
    ct09SelfIntersection x d n S C D T hT =
        C.form T hT (ct09SigmaClass x d n S C D T hT) (ct09SigmaClass x d n S C D T hT) :=
      (C.form_intrinsic T hT (ct09SigmaClass x d n S C D T hT)
        (ct09SigmaClass x d n S C D T hT)).symm
    _ = T.pairing T.surface T.surface := D.integralSurface_self_pairing T hT

/-- Exact canonical CT09→NE02 call, with no new homology, pairing, Euler,
normal-section or signed-count premise. -/
theorem actual_CT09_receiver (T : TopologyData d.disk) (hT : T.Conditions) :
    let C := actual_CT06Data_fromRaw x d n S
    let D := actual_CT09Data_fromRaw x d n S
    ct09SigmaClass x d n S C D T hT = (literalPush ℤ x d G).hom T.surface ∧
    D_X (Xp x d G) (CT06OriginalPositiveClass x d n S)
      (ct09SurfaceDual x d n S C D T hT) = ct09SigmaClass x d n S C D T hT ∧
    ct09SelfIntersection x d n S C D T hT = T.pairing T.surface T.surface := by
  let C := actual_CT06Data_fromRaw x d n S
  let D := actual_CT09Data_fromRaw x d n S
  exact ⟨ct09SigmaClass_original x d n S C D T hT,
    ct09SurfaceDual_cap x d n S C D T hT,ct09SelfIntersection_original x d n S C D T hT⟩

#print axioms ct09SigmaClass_original
#print axioms ct09SurfaceDual_cap
#print axioms ct09SelfIntersection_original
#print axioms actual_CT09_receiver
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02

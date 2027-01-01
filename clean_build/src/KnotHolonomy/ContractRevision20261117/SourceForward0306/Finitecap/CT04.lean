import CT04FrozenWitnessExport
import CT06IntersectionPreservation
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT04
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





open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open CT04PhysicalCubeCarrierTransport CT04ActualPhysicalFrozenCube
open CT04OriginalPointExcision CT04ActualXSamePointH4Injectivity CT04ActualSamePointAbsoluteCalibration
open CT04ActualOriginalWRegularPointInjection CT04ActualOriginalWAllPointInjection
open CT04OriginalCubeNativePrimitive CT04SharedLocalAndRelativePrimal
open CT05Packet CT06NativeCapHomology CT06OriginalCapNaturality CT06OriginalFrontCap24
open KnotHolonomy.Unknotting.KnotType


open CT04ActualPhysicalSamePrimal CT04OriginalAmbientAbsoluteLift CT04NativeRelativePairBridge
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology

open CT04ActualOriginalXGP02CertifiedPositive CT04ActualOriginalXGP02Positive
open CT04OriginalXComponentAnchor CT04ActualOriginalXNamedTop
open CT06OriginalRawCapExtension CT06IntersectionPreservation
open CT06RelativeCap24Cycle CT06OriginalRelativeCapBridge
open GP031044Record

/-- Entire original CT04 witnessed producer (no open topology-data assumption added). -/
theorem actual_CT04Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Geometry d.disk) : CT04FrozenWitnessExport.CT04Data x d G :=
  CT04FrozenWitnessExport.actual_CT04Data x d G

/-- The original replacement of a fill with exactly the same boundary. -/
abbrev actual_CT04_replace_same_boundary_fill :=
  CT04FrozenWitnessExport.actual_CT04_replace_same_boundary_fill

section SameSignedRepresentative
private def closedRep (P : TopPair.{0}) (Z : (abs ℤ P).X 4)
    (hZ : (abs ℤ P).d 4 3 Z = 0) : LinearMap.ker ((abs ℤ P).sc 4).g.hom :=
  ⟨Z, by
    change (abs ℤ P).d 4 ((ComplexShape.down ℕ).next 4) Z = 0
    rw [ChainComplex.next_nat_succ 3]
    exact hZ⟩

def sameSignedAbsoluteClass (P : TopPair.{0}) (Z : (abs ℤ P).X 4)
    (hZ : (abs ℤ P).d 4 3 Z = 0) : HabsoluteFour P :=
  moduleHomologyClass ((abs ℤ P).sc 4) (closedRep P Z hZ)

theorem sameSignedAbsoluteClass_rho (P : TopPair.{0}) (Z : (abs ℤ P).X 4)
    (hZ : (abs ℤ P).d 4 3 Z = 0) (u : TopRep ℤ P)
    (hu : u.val = (P.singularChainComplexπ (coef ℤ)).f 4 Z) :
    (rho_X P).hom (sameSignedAbsoluteClass P Z hZ) =
      moduleHomologyClass (SCtop ℤ P) u := by
  let π := P.singularChainComplexπ (coef ℤ)
  let f := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 4).map π
  have h := moduleHomologyClass_map f (closedRep P Z hZ)
  change (rho_X P).hom (sameSignedAbsoluteClass P Z hZ) =
    moduleHomologyClass (SCtop ℤ P) (moduleCycleMap f (closedRep P Z hZ)) at h
  refine h.trans (congrArg (moduleHomologyClass (SCtop ℤ P)) ?_)
  exact Subtype.ext hu.symm

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

/-- Consume the literal Z,w,u of CT04's same-primal signed cube result.
There is no comparison to an independently chosen chain or to positive [X]. -/
theorem actual_CT06_CP005_same_signed_cycle_comparison
    (T : TopologyData d.disk) (hz : AmbientFundamentalCycle d.disk T.ambientCycle)
    (Z : (abs ℤ (Xp x d S.completion)).X 4)
    (hZ : (abs ℤ (Xp x d S.completion)).d 4 3 Z = 0)
    (w : TopRep ℤ (Wp x d)) (u : TopRep ℤ (Xp x d S.completion))
    (hw : w.val = ((Wp x d).singularChainComplexπ (coef ℤ)).f 4 T.ambientCycle)
    (hu : u.val = ((Xp x d S.completion).singularChainComplexπ (coef ℤ)).f 4 Z)
    (hTop : (topPush ℤ (originalRawCapPairMap x d n S)).hom
      (moduleHomologyClass (SCtop ℤ (Wp x d)) w) =
        moduleHomologyClass (SCtop ℤ (Xp x d S.completion)) u) :
    CT04FundamentalClassComparison x d n S T hz (sameSignedAbsoluteClass (Xp x d S.completion) Z hZ) := by
  have hw' : moduleHomologyClass (SCtop ℤ (Wp x d)) w =
      originalRelativeFundamentalClass x d T hz := by
    change moduleHomologyClass (SCtop ℤ (Wp x d)) w =
      moduleHomologyClass (SCtop ℤ (Wp x d))
        (sourceTopRep (GlobalBlowup d.disk) (AmbientBoundary d.disk) T.ambientCycle hz.1)
    exact congrArg (moduleHomologyClass (SCtop ℤ (Wp x d))) (Subtype.ext hw)
  have hu' := sameSignedAbsoluteClass_rho (Xp x d S.completion) Z hZ u hu
  rw [hw', ← hu'] at hTop
  exact hTop

end SameSignedRepresentative

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT04

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT04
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





open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open CT04PhysicalCubeCarrierTransport CT04ActualPhysicalFrozenCube
open CT04OriginalPointExcision CT04ActualXSamePointH4Injectivity CT04ActualSamePointAbsoluteCalibration
open CT04ActualOriginalWRegularPointInjection CT04ActualOriginalWAllPointInjection
open CT04OriginalCubeNativePrimitive CT04SharedLocalAndRelativePrimal
open CT05Packet CT06NativeCapHomology CT06OriginalCapNaturality CT06OriginalFrontCap24
open KnotHolonomy.Unknotting.KnotType


open CT04ActualPhysicalSamePrimal CT04OriginalAmbientAbsoluteLift CT04NativeRelativePairBridge
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology

open CT04ActualOriginalXGP02CertifiedPositive CT04ActualOriginalXGP02Positive
open CT04OriginalXComponentAnchor CT04ActualOriginalXNamedTop
open CT06OriginalRawCapExtension CT06IntersectionPreservation
open CT06RelativeCap24Cycle CT06OriginalRelativeCapBridge
open GP031044Record

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "GG" => S.completion
local notation "WW" => GlobalBlowup d.disk
local notation "XX" => ActualTwoCapAttachment x d GG
local notation "KK" => actual_CT01Data x d GG

abbrev namedOriginalX :=
  actual_CT04_original_ambient_absolute_lift x d GG KK

theorem actual_CT06_CP005_top_from_frozen_CT04_packet
    (T : EndpointIndexContracts.TopologyData d.disk)
    (hT : T.Conditions) :
    (topPush ℤ (originalRawCapPairMap x d n S)).hom
        (originalRelativeFundamentalClass x d T hT.1) =
      (rho_X (Xp x d S.completion)).hom (namedOriginalX x d n S) := by
  obtain ⟨_,_,_,_,Z,hZ,w,u,_,_,_,_,_,hw,hu,hTop,hLift,_⟩ :=
    (CT04FrozenWitnessExport.actual_CT04Data x d GG).witnesses T hT
  have h := actual_CT06_CP005_same_signed_cycle_comparison x d n S T hT.1 Z hZ w u hw hu hTop
  change CT04FundamentalClassComparison x d n S T hT.1 (actualClosedFourClass Z hZ) at h
  exact (congrArg (CT04FundamentalClassComparison x d n S T hT.1) hLift).mp h

#print axioms actual_CT04Data
#print axioms actual_CT04_replace_same_boundary_fill
#print axioms actual_CT06_CP005_top_from_frozen_CT04_packet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT04

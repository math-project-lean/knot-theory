import CT04ActualFrozenReflectionTranslation

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualFrozenReflectionPointCompose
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

open CT04ActualOriginalXNamedTop
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261027.NativeActualSignedSheetCoreOrientation
open KnotHolonomy.ContractRevision20261029.ActualAmbientC2CoreOrientation

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "W" => GlobalBlowup d.disk
local notation "V4" => E4
open CT04ActualRetainedSmoothMarkWindows CT04CanonicalRetainedFrozenChart
open KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open Filter

local notation "Y" => Ambient d.disk

open CT04ActualFrozenCoreGerm CT04CanonicalActualReflectedCollar CT01IntegralPositiveNativeChartGerm
-- Intended append after strict CT04ActualFrozenCoreGerm and the canonical
-- local compatibility owner; this fragment is deliberately unexecuted.
open CT01IntegralPhysicalChartCompatibility

-- Unexecuted draft for the exact W-cube side. Append in the same namespace.
open CT04ActualGP02MarkPatchGlue CT04ActualGP02CenteredMarkCompatibility

-- Alternative after exact Euclidean normalization native receipt.
-- No expanded re-centered local chart intersection or proof-irrelevant cast.
open CT04ActualFrozenReflectionTranslation

theorem nativeChartPoint_correction_readback
    {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M V4) (q : M) (hq : q ∈ e.source) (r : Bool)
    (v : integralLocalHomology 4 q) :
    let f := e.trans (correctionHomeo r).toOpenPartialHomeomorph
    actualNativeChartAtPointEquiv f q ⟨hq,trivial⟩ v =
      integralRelativeHomologyMap 4 (actualCollarCorrectionLinearEquiv r : C(V4,V4))
        (linearPreservesPuncture (actualCollarCorrectionLinearEquiv r))
        (actualNativeChartAtPointEquiv e q hq v) := by
  let T := (correctionHomeo r).toOpenPartialHomeomorph
  let f := e.trans T
  let m := e q
  let A := actualCollarCorrectionLinearEquiv r
  let K : C(V4,V4) := A
  have ht : m ∈ T.source := trivial
  have hf : q ∈ f.source := ⟨hq,ht⟩
  let J := integralLocalHomologyOpenPartialHomeomorphIso 4 e q hq
  let D := integralLocalHomologyOpenPartialHomeomorphIso 4 T m ht
  let Q := integralLocalHomologyOpenPartialHomeomorphIso 4 f q hf
  let u := J.hom.hom v
  have eq : Q = J ≪≫ D := integralLocalHomologyOpenPartialHomeomorphIso_trans 4 e T q hq ht
  have eqv : Q.hom.hom v = D.hom.hom u := congrArg (fun jIso => jIso.hom.hom v) eq
  have hA : MapsTo K ({m}:Set V4)ᶜ ({K m}:Set V4)ᶜ :=
    fun _ ha he => ha (A.injective he)
  have dg : D.hom.hom = integralRelativeHomologyMap 4 K hA :=
    globalHomeo_localMap 4 (correctionHomeo r) m ht
  have first : actualNativeChartAtPointEquiv f q hf v =
      actualAmbientFourLocalNormalization (K m) (Q.hom.hom v) := rfl
  have base : actualNativeChartAtPointEquiv e q hq v =
      actualAmbientFourLocalNormalization m u := rfl
  have resolved : Q.hom.hom v = integralRelativeHomologyMap 4 K hA u :=
    eqv.trans (LinearMap.congr_fun dg u)
  have c := actualFrozenLinearCorrection_normalization r m u hA
  let N := integralRelativeHomologyMap 4 K (linearPreservesPuncture A)
  exact first.trans ((congrArg (actualAmbientFourLocalNormalization (K m)) resolved).trans
    (c.trans (congrArg N base.symm)))

#print axioms nativeChartPoint_correction_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualFrozenReflectionPointCompose

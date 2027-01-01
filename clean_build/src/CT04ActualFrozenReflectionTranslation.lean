import CT04ActualFrozenCoreGerm
import CT04ActualOriginalAmbientSmoothMarks

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualFrozenReflectionTranslation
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

local notation "J" => AmbientBoundary d.disk
local notation "Y" => Ambient d.disk

open CT04ActualFrozenCoreGerm CT04CanonicalActualReflectedCollar CT01IntegralPositiveNativeChartGerm
-- Intended append after strict CT04ActualFrozenCoreGerm and the canonical
-- local compatibility owner; this fragment is deliberately unexecuted.
open CT01IntegralPhysicalChartCompatibility

-- Unexecuted draft for the exact W-cube side. Append in the same namespace.
open CT04ActualGP02MarkPatchGlue CT04ActualGP02CenteredMarkCompatibility

/-- Literal Euclidean recentering commutes with the SAME fixed linear
physical orientation correction, on native integral relative chains. -/
theorem actualFrozenLinearCorrection_normalization
    (r : Bool) (p : V4) (u : integralLocalHomology 4 p)
    (hK : MapsTo (actualCollarCorrectionLinearEquiv r : C(V4,V4))
      ({p}:Set V4)ᶜ ({actualCollarCorrectionLinearEquiv r p}:Set V4)ᶜ) :
    actualAmbientFourLocalNormalization (actualCollarCorrectionLinearEquiv r p)
      (integralRelativeHomologyMap 4 (actualCollarCorrectionLinearEquiv r : C(V4,V4)) hK u) =
    integralRelativeHomologyMap 4 (actualCollarCorrectionLinearEquiv r : C(V4,V4))
      (linearPreservesPuncture (actualCollarCorrectionLinearEquiv r))
      (actualAmbientFourLocalNormalization p u) := by
  let A := actualCollarCorrectionLinearEquiv r
  let K : C(V4,V4) := A
  let T : V4 → C(V4,V4) := fun a => (Homeomorph.subRight a : V4 ≃ₜ V4)
  have hm (a : V4) : MapsTo (T a) ({a}:Set V4)ᶜ ({(0:V4)}:Set V4)ᶜ := by
    intro z hz h
    apply hz
    change z - a = 0 at h
    exact sub_eq_zero.mp h
  have h0 : MapsTo K ({(0:V4)}:Set V4)ᶜ ({(0:V4)}:Set V4)ᶜ :=
    linearPreservesPuncture A
  have commute : (T (K p)).comp K = K.comp (T p) := by
    apply ContinuousMap.ext
    intro z
    change A z - A p = A (z-p)
    exact (map_sub A z p).symm
  have same {f g : C(V4,V4)} (e : f = g)
      (hf : MapsTo f ({p}:Set V4)ᶜ ({(0:V4)}:Set V4)ᶜ)
      (hg : MapsTo g ({p}:Set V4)ᶜ ({(0:V4)}:Set V4)ᶜ) :
      integralRelativeHomologyMap 4 f hf u = integralRelativeHomologyMap 4 g hg u := by
    subst g
    rfl
  have L := DFunLike.congr_fun
    (integralRelativeHomologyMap_comp 4 K (T (K p)) hK (hm (K p))) u
  have R := DFunLike.congr_fun
    (integralRelativeHomologyMap_comp 4 (T p) K (hm p) h0) u
  change integralRelativeHomologyMap 4 (T (K p)) (hm (K p))
      (integralRelativeHomologyMap 4 K hK u) =
    integralRelativeHomologyMap 4 K h0 (integralRelativeHomologyMap 4 (T p) (hm p) u)
  exact L.symm.trans ((same commute _ _).trans R)

#print axioms actualFrozenLinearCorrection_normalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualFrozenReflectionTranslation

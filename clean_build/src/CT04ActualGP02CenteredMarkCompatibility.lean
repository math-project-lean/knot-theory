import CT04ActualGP02MarkPatchGlue
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 60000
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualGP02CenteredMarkCompatibility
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


open Metric
open CT04ActualGP02MarkPatchGlue
open CT01IntegralPhysicalChartCompatibility CT01IntegralPositiveNativeChartGerm

#check actualPointToNativeZeroEquiv_readback
#check physicalChartToZero_readback_nativeChartShift
#check castLocal_comp
section Germ
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]


private theorem nativeRecenter_map_congr {a : E4}
    {F G : C(E4,E4)} (h : F = G)
    (p : MapsTo F ({a}:Set E4)ᶜ ({(0:E4)}:Set E4)ᶜ)
    (q : MapsTo G ({a}:Set E4)ᶜ ({(0:E4)}:Set E4)ᶜ)
    (u : integralLocalHomology 4 a) :
    integralRelativeHomologyMap 4 F p u = integralRelativeHomologyMap 4 G q u := by
  subst G
  rfl

#check nativeRecenter_map_congr

private theorem actualNativeRecenter_shift (a : E4) (z : integralLocalHomology 4 a) :
    actualAmbientFourLocalNormalization a z = nativeChartShift 4 a 0 z := by
  let g := Homeomorph.subRight a
  have h : (g : C(E4,E4)) = ((Homeomorph.addRight ((0:E4)-a) : E4 ≃ₜ E4) : C(E4,E4)) := by
    apply ContinuousMap.ext
    intro y
    change y-a = y+(0-a)
    simp [sub_eq_add_neg]
  unfold nativeChartShift
  exact nativeRecenter_map_congr h _ _ z

#check actualNativeRecenter_shift

/-- These are the same coordinate readout: center first as an actual chart,
or take its local excision map and then the actual Euclidean translation. -/
theorem actualNativeChartAtPointEquiv_centered_readback
    (e : OpenPartialHomeomorph Y E4) (p : Y) (hp : p ∈ e.source)
    (v : integralLocalHomology 4 p) :
    actualNativeChartAtPointEquiv e p hp v = physicalChartToZero 4 e p hp v := by
  let H := integralLocalHomologyOpenPartialHomeomorphIso 4 e p hp
  have hv : (actualPointToNativeZeroEquiv (e p)).toLinearMap (H.hom.hom v) =
      actualAmbientFourLocalNormalization (e p) (H.hom.hom v) :=
    LinearMap.congr_fun (actualPointToNativeZeroEquiv_readback (e p)) (H.hom.hom v)
  have comp : actualNativeChartAtPointEquiv e p hp v =
      (actualPointToNativeZeroEquiv (e p)).toLinearMap (H.hom.hom v) := rfl
  exact comp.trans (hv.trans ((actualNativeRecenter_shift (e p) (H.hom.hom v)).trans
    (physicalChartToZero_readback_nativeChartShift 4 e p hp v).symm))

#check actualNativeChartAtPointEquiv_centered_readback

theorem actualMarkPatch_same_on_chart_coordinate_identity
    (e f : OpenPartialHomeomorph Y E4) (p : Y) (he : p ∈ e.source) (hf : p ∈ f.source)
    (u : integralLocalHomology 4 (0:E4))
    (h : actualNativeChartAtPointEquiv e p he = actualNativeChartAtPointEquiv f p hf) :
    (actualMarkPatchOfChart e u).mark p he = (actualMarkPatchOfChart f u).mark p hf := by
  change (actualNativeChartAtPointEquiv e p he).symm u =
    (actualNativeChartAtPointEquiv f p hf).symm u
  rw [h]
end Germ


#print axioms actualNativeChartAtPointEquiv_centered_readback
#print axioms actualMarkPatch_same_on_chart_coordinate_identity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualGP02CenteredMarkCompatibility

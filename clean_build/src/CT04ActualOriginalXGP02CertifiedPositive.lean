import CT04ActualOriginalXGP02Positive
import CT04ActualFrozenCoreMark
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalXGP02CertifiedPositive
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
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CT04ActualGP02MarkPatchGlue CT04ActualGP02CenteredMarkCompatibility
open CT04ActualExtendedRetainedMarkPatch CT04ActualOriginalAmbientSmoothMarks
open CT04ActualRetainedSmoothMarkWindows CT04ActualGP02CapPatches
open CT04CanonicalActualReflectedCollar CT04CanonicalActualCollarDet
open CT04ExactActualXChartPropagation CT01IntegralPhysicalChartCompatibility
open GP031042Band GP031043Outgoing GP031043OverlapV2 GP031044Record
local notation "I4" => 𝓘(ℝ,E4)


open CT04ActualRegisteredCapMarkJoin CT04ActualRetainedMarkCallsite
open CT04OriginalXComponentAnchor CT04OriginalAmbientAbsoluteLift CT04ActualOriginalXNamedTop
open CT04ActualPhysicalSamePrimal
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology

open CT04ActualOriginalXGP02Positive CT04ActualFrozenCoreGerm CT04ActualFrozenCoreMark

section Actual
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "XX" => ActualTwoCapAttachment x d G
local notation "WW" => GlobalBlowup d.disk
local notation "RR" => actualCollarCorrectionLinearEquiv true
private theorem rDet : (RR).toContinuousLinearMap.det = -1 :=
  actualCollarCorrectionLinearEquiv_det true

/-- Exact final retained readback from the independently proved signed
frozen chart germ. This closes the concrete W agreement premise, without
choosing a primitive based on the class being tested. -/
theorem actual_CT04_original_retained_GP02_mark_exact
    (q : WW) (hq : (𝓡∂ 4).IsInteriorPoint q) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    (actualOriginalExtendedRetainedMarkPatch x d G RR rDet).mark (actualCT09WInX x d G q)
      (actual_original_posted_W_in_projection_source x d G q) =
      actualRetainedPositivePointMark x d G q hq := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  let := G.ambientT2
  let e := frozenCoreOpenGerm x d q
  have eq : q ∈ e.source :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
  exact actual_W_mark_eq_extended_retained_mark_of_original_core x d G RR rDet q hq e eq
    (fun w _ => frozenCoreOpenGerm_apply x d q w)
    (actual_CT04_core_matches_smooth_mark x d G q hq)

/-- The original named absolute lift realizes the local positive integral
orientation all over the actual X, including the exact two registered caps. -/
theorem actual_CT04_original_lift_certified_GP02_positive
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    ∀ p : XX, integralAbsoluteToRelative 4 ({p}:Set XX)ᶜ
      (actual_CT04_original_ambient_absolute_lift x d G K) =
        actualOriginalGP02PhysicalNativeMark x d G p :=
  actual_CT04_original_lift_GP02_positive x d G (buildGP01 x d G) K D hz
    (actual_CT04_original_retained_GP02_mark_exact x d G)

theorem actual_CT04_original_GP02_certified_fundamental_unique
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    ∃! u : integralSingularHomology 4 XX,
      ∀ p : XX, integralAbsoluteToRelative 4 ({p}:Set XX)ᶜ u =
        actualOriginalGP02PhysicalNativeMark x d G p :=
  actual_CT04_original_GP02_fundamental_unique x d G (buildGP01 x d G) K D hz
    (actual_CT04_original_retained_GP02_mark_exact x d G)

/-- The same literal corrected closed chain realizes original padded
relative comparison and all positive local marks on original X. No
second chain is chosen for its sign. -/
theorem actual_CT04_original_same_primal_certified_GP02_positive
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    let WP := originalWPair x d
    let XP := originalXCapsPair x d G
    ∃ (Z : (chains XX).X 4) (hZ : (chains XX).d 4 3 Z = 0) (w : TopRep ℤ WP) (u : TopRep ℤ XP),
      w.val = (WP.singularChainComplexπ (coef ℤ)).f 4 D.ambientCycle ∧
      u.val = (XP.singularChainComplexπ (coef ℤ)).f 4 Z ∧
      (topPush ℤ (actualF x d G K)).hom (moduleHomologyClass (SCtop ℤ WP) w) =
        moduleHomologyClass (SCtop ℤ XP) u ∧
      actualClosedFourClass Z hZ = actual_CT04_original_ambient_absolute_lift x d G K ∧
      ∀ p : XX, integralAbsoluteToRelative 4 ({p}:Set XX)ᶜ (actualClosedFourClass Z hZ) =
        actualOriginalGP02PhysicalNativeMark x d G p :=
  actual_CT04_original_same_primal_globally_GP02_positive x d G K D hz
    (actual_CT04_original_retained_GP02_mark_exact x d G)


end Actual
#print axioms actual_CT04_original_retained_GP02_mark_exact
#print axioms actual_CT04_original_lift_certified_GP02_positive
#print axioms actual_CT04_original_GP02_certified_fundamental_unique
#print axioms actual_CT04_original_same_primal_certified_GP02_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalXGP02CertifiedPositive

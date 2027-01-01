import CT04ActualRegisteredCapMarkJoin
import CT04ActualRetainedMarkCallsite
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalXGP02Positive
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

section Actual
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "XX" => ActualTwoCapAttachment x d G
local notation "WW" => GlobalBlowup d.disk
local notation "RR" => actualCollarCorrectionLinearEquiv true

private theorem rDet : (RR).toContinuousLinearMap.det = -1 :=
  actualCollarCorrectionLinearEquiv_det true

def actualOriginalGP02PhysicalPatchFamily :
    let := actualTwoCapAttachment_t2Space x d G
    Fin 3 → ActualMarkPatch XX :=
  actualOriginalGP02ThreePatches x d G (actualOriginalExtendedRetainedMarkPatch x d G RR rDet)

theorem actualOriginalGP02PhysicalPatchFamily_cover :
    let := actualTwoCapAttachment_t2Space x d G
    ∀ p : XX, ∃ j, p ∈ (actualOriginalGP02PhysicalPatchFamily x d G j).region :=
  actualOriginalGP02ThreePatches_cover x d G _ (actualOriginalExtendedRetainedMarkPatch_region x d G RR rDet)

/-- The independently physical homological orientation section on the
original X, constructed exclusively from the actual corrected registered
cap charts, the cap-independent ambient positive orientation, and the
fixed native Euclidean ordered 4-cube. No Z or absolute homology class
occurs in this definition. -/
def actualOriginalGP02PhysicalNativeMark :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    ∀ p : XX, integralLocalHomology 4 p := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  exact gluedActualNativeMark (actualOriginalGP02PhysicalPatchFamily x d G)
    (actualOriginalGP02PhysicalPatchFamily_cover x d G)

theorem actualOriginalGP02PhysicalNativeMark_coherent (P : GP01Data x d G) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    ∀ p : XX, Nonempty (ActualIntegralMarkedChartNeighborhood
      (actualOriginalGP02PhysicalNativeMark x d G) p) := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  let B := actualOriginalGP02PhysicalPatchFamily x d G
  let cov := actualOriginalGP02PhysicalPatchFamily_cover x d G
  exact gluedActualNativeMark_coherent B cov
    (actual_CT04_original_GP02_open_piece_marks_compatible x d G P)

theorem actualOriginalGP02PhysicalPatchFamily_core_mem (q : WW) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    actualCT09WInX x d G q ∈ (actualOriginalGP02PhysicalPatchFamily x d G 0).region := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  change actualCT09WInX x d G q ∈ (actualOriginalExtendedRetainedMarkPatch x d G RR rDet).region
  exact actual_original_posted_W_in_projection_source x d G q

/-- Exact all-point positivity, with the W-core readback supplied by the
independent native signed chart equality. The actual lifted class on X
was defined before the independently physical mark family. -/
theorem actual_CT04_original_lift_GP02_positive
    (P : GP01Data x d G) (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle)
    (hCore : let := actualAmbientTopology x d G; let := actualTwoCapAttachment_t2Space x d G
      ∀ (q : WW) (hq : (𝓡∂ 4).IsInteriorPoint q),
      (actualOriginalExtendedRetainedMarkPatch x d G RR rDet).mark (actualCT09WInX x d G q)
        (actual_original_posted_W_in_projection_source x d G q) =
      actualRetainedPositivePointMark x d G q hq) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    ∀ p : XX, integralAbsoluteToRelative 4 ({p}:Set XX)ᶜ
      (actual_CT04_original_ambient_absolute_lift x d G K) =
        actualOriginalGP02PhysicalNativeMark x d G p := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  let B := actualOriginalGP02PhysicalPatchFamily x d G
  let cov := actualOriginalGP02PhysicalPatchFamily_cover x d G
  let m := gluedActualNativeMark B cov
  dsimp only
  intro p
  change integralAbsoluteToRelative 4 ({p}:Set XX)ᶜ
    (actual_CT04_original_ambient_absolute_lift x d G K) = m p
  have core : ∀ (q : WW) (hq : (𝓡∂ 4).IsInteriorPoint q)
      (hr : actualCT09WInX x d G q ∈ (B 0).region),
      (B 0).mark (actualCT09WInX x d G q) hr =
        actualRetainedPositivePointMark x d G q hq := by
    intro q hq hr
    exact hCore q hq
  exact actual_CT04_lift_matches_glued_original_GP02_marks x d G K D hz B cov
    (actual_CT04_original_GP02_open_piece_marks_compatible x d G P)
    core (actualOriginalGP02PhysicalPatchFamily_core_mem x d G) p

/-- The independently determined physical fundamental class is the unique
absolute class whose restrictions are the actual GP02 marked native
classes at every point. One point from the actual W component is chosen
internally, without adding a particular anchor to the contract. -/
theorem actual_CT04_original_GP02_fundamental_unique
    (P : GP01Data x d G) (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle)
    (hCore : let := actualAmbientTopology x d G; let := actualTwoCapAttachment_t2Space x d G
      ∀ (q : WW) (hq : (𝓡∂ 4).IsInteriorPoint q),
      (actualOriginalExtendedRetainedMarkPatch x d G RR rDet).mark (actualCT09WInX x d G q)
        (actual_original_posted_W_in_projection_source x d G q) =
      actualRetainedPositivePointMark x d G q hq) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    ∃! u : integralSingularHomology 4 XX,
      ∀ p : XX, integralAbsoluteToRelative 4 ({p}:Set XX)ᶜ u =
        actualOriginalGP02PhysicalNativeMark x d G p := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  let a := actual_CT04_original_ambient_absolute_lift x d G K
  have h := actual_CT04_original_lift_GP02_positive x d G P K D hz hCore
  refine ⟨a,h,?_⟩
  intro v hv
  obtain ⟨q,hq,_⟩ := actual_CT04_original_X_every_component_has_retained_interior x d G
    (rightInclusion (actualTwoCapOverlap x d G) (capAttachmentOriginalPoint x d G (capAttachmentAnchor x d)))
  have hq' : q ∉ (AmbientBoundary d.disk : Set WW) :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
  exact actual_CT04_X_same_point_H4_injective x d G K q hq'
    ((hv (actualCT09WInX x d G q)).trans (h (actualCT09WInX x d G q)).symm)


/-- The same literal corrected closed chain realizes original padded
relative comparison and all positive local marks on original X. No
second chain is chosen for its sign. -/
theorem actual_CT04_original_same_primal_globally_GP02_positive
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle)
    (hCore : let := actualAmbientTopology x d G; let := actualTwoCapAttachment_t2Space x d G
      ∀ (q : WW) (hq : (𝓡∂ 4).IsInteriorPoint q),
      (actualOriginalExtendedRetainedMarkPatch x d G RR rDet).mark (actualCT09WInX x d G q)
        (actual_original_posted_W_in_projection_source x d G q) =
      actualRetainedPositivePointMark x d G q hq) :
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
        actualOriginalGP02PhysicalNativeMark x d G p := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  obtain ⟨q,hq,_⟩ := actual_CT04_original_X_every_component_has_retained_interior x d G
    (rightInclusion (actualTwoCapOverlap x d G) (capAttachmentOriginalPoint x d G (capAttachmentAnchor x d)))
  obtain ⟨Z,hZ,w,u,hw,hu,hTop,hX,_⟩ := actual_CT04_same_primal_eq_independent_lift x d G K D hz q hq
  exact ⟨Z,hZ,w,u,hw,hu,hTop,hX,fun p =>
    (congrArg (integralAbsoluteToRelative 4 ({p}:Set XX)ᶜ) hX).trans
      (actual_CT04_original_lift_GP02_positive x d G (buildGP01 x d G) K D hz hCore p)⟩

end Actual

#print axioms actualOriginalGP02PhysicalNativeMark_coherent
#print axioms actual_CT04_original_lift_GP02_positive
#print axioms actual_CT04_original_GP02_fundamental_unique
#print axioms actual_CT04_original_same_primal_globally_GP02_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualOriginalXGP02Positive

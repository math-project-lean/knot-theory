import CT04OriginalXComponentAnchor
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualGP02MarkPatchGlue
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
open CT04ExactActualXChartPropagation CT04OriginalXComponentAnchor
open CT04OriginalAmbientAbsoluteLift CT04ActualPhysicalSamePrimal

section Patch
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

structure ActualMarkPatchNeighborhood (A : Set Y)
    (m : (p : Y) → p ∈ A → integralLocalHomology 4 p)
    (p : Y) (hp : p ∈ A) where
  chart : OpenPartialHomeomorph Y E4
  center : E4
  radius : ℝ
  ballInChart : closedBall center radius ⊆ chart.target
  small : Set Y
  small_open : IsOpen small
  p_small : p ∈ small
  small_in_ball : small ⊆ chart.symm '' closedBall center radius
  small_in_chart : small ⊆ chart.source
  small_in_patch : small ⊆ A
  same_readback (q : Y) (hq : q ∈ small) :
    actualMarkedChartFourCoordinate chart p (small_in_chart p_small) (m p hp) =
      actualMarkedChartFourCoordinate chart q (small_in_chart hq) (m q (small_in_patch hq))

/-- Independent local classes on a fixed actual open region: definitions
and local compatibility are entirely prior to any absolute class. -/
structure ActualMarkPatch (Y : Type) [TopologicalSpace Y] [T2Space Y] where
  region : Set Y
  region_open : IsOpen region
  mark : (p : Y) → p ∈ region → integralLocalHomology 4 p
  native_local_marks (p : Y) (hp : p ∈ region) :
    Nonempty (ActualMarkPatchNeighborhood region mark p hp)

variable {J : Type} (B : J → ActualMarkPatch Y)
variable (cover : ∀ p : Y, ∃ j, p ∈ (B j).region)

def gluedActualNativeMark (p : Y) : integralLocalHomology 4 p :=
  (B (Classical.choose (cover p))).mark p (Classical.choose_spec (cover p))

def ActualMarkPatchOverlapCompatible : Prop :=
  ∀ (i j : J) (p : Y) (hi : p ∈ (B i).region) (hj : p ∈ (B j).region),
    (B i).mark p hi = (B j).mark p hj

theorem gluedActualNativeMark_eq_of_mem (h : ActualMarkPatchOverlapCompatible B)
    (j : J) (p : Y) (hp : p ∈ (B j).region) :
    gluedActualNativeMark B cover p = (B j).mark p hp :=
  h _ j p _ hp

/-- Glue the original independent prescriptions at literally the same
point of the quotient. Proof choice in the cover does not affect any mark. -/
theorem gluedActualNativeMark_coherent (h : ActualMarkPatchOverlapCompatible B)
    (p : Y) :
    Nonempty (ActualIntegralMarkedChartNeighborhood (gluedActualNativeMark B cover) p) := by
  obtain ⟨j,hj⟩ := cover p
  obtain ⟨N⟩ := (B j).native_local_marks p hj
  refine ⟨⟨N.chart,N.center,N.radius,N.ballInChart,N.small,N.small_open,N.p_small,
    N.small_in_ball,N.small_in_chart,?_⟩⟩
  intro q hq
  rw [gluedActualNativeMark_eq_of_mem B cover h j p hj,
      gluedActualNativeMark_eq_of_mem B cover h j q (N.small_in_patch hq)]
  exact N.same_readback q hq

private def euclideanRecenter (p : E4) : E4 ≃ₜ E4 := Homeomorph.subRight p
private theorem euclideanRecenter_point (p : E4) : euclideanRecenter p p = 0 := sub_self p

private theorem euclideanRecenter_point_avoids (p : E4) :
    MapsTo (euclideanRecenter p) ({p}:Set E4)ᶜ ({(0:E4)}:Set E4)ᶜ := by
  intro z hz h
  exact hz ((euclideanRecenter p).injective (h.trans (euclideanRecenter_point p).symm))

private theorem euclideanRecenter_back_avoids (p : E4) :
    MapsTo (euclideanRecenter p).symm ({(0:E4)}:Set E4)ᶜ ({p}:Set E4)ᶜ := by
  intro z hz h
  apply hz
  have hm : (euclideanRecenter p).symm z = p := h
  rw [← (euclideanRecenter p).apply_symm_apply z,hm,euclideanRecenter_point p]
  rfl

/-- Actual local normalization is an isomorphism with an explicit inverse
translation. This does not choose or reorient the fixed native cube. -/
def actualPointToNativeZeroEquiv (p : E4) :
    integralLocalHomology 4 p ≃ₗ[ℤ] integralLocalHomology 4 (0:E4) :=
  (integralRelativeHomologyHomeomorphIso 4 (euclideanRecenter p)
    ({p}:Set E4)ᶜ ({(0:E4)}:Set E4)ᶜ (euclideanRecenter_point_avoids p)
    (euclideanRecenter_back_avoids p)).toLinearEquiv

theorem actualPointToNativeZeroEquiv_readback (p : E4) :
    (actualPointToNativeZeroEquiv p).toLinearMap = actualAmbientFourLocalNormalization p := rfl

def actualNativeChartAtPointEquiv (e : OpenPartialHomeomorph Y E4) (p : Y)
    (hp : p ∈ e.source) :
    integralLocalHomology 4 p ≃ₗ[ℤ] integralLocalHomology 4 (0:E4) :=
  (integralLocalHomologyOpenPartialHomeomorphIso 4 e p hp).toLinearEquiv.trans
    (actualPointToNativeZeroEquiv (e p))

/-- A fixed realized oriented coordinate chart supplies the marked
primitive class on its whole exact source. The fixed origin class is
supplied by the independently audited native signed-cube generator. -/
def actualMarkPatchOfChart (e : OpenPartialHomeomorph Y E4)
    (u : integralLocalHomology 4 (0:E4)) : ActualMarkPatch Y where
  region := e.source
  region_open := e.open_source
  mark p hp := (actualNativeChartAtPointEquiv e p hp).symm u
  native_local_marks p hp := by
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
    have half : 0 < r/2 := by linarith
    let S := e.source ∩ e ⁻¹' ball (e p) (r/2)
    have hS : IsOpen S := e.isOpen_inter_preimage isOpen_ball
    have pm : p ∈ S := ⟨hp,mem_ball_self half⟩
    have B : closedBall (e p) (r/2) ⊆ e.target :=
      (Metric.closedBall_subset_ball (by linarith)).trans hsub
    have sb : S ⊆ e.symm '' closedBall (e p) (r/2) := by
      intro q hq
      exact ⟨e q,ball_subset_closedBall hq.2,e.left_inv hq.1⟩
    refine ⟨⟨e,e p,r/2,B,S,hS,pm,sb,inter_subset_left,inter_subset_left,?_⟩⟩
    intro q hq
    change (actualNativeChartAtPointEquiv e p hp)
          ((actualNativeChartAtPointEquiv e p hp).symm u) =
        (actualNativeChartAtPointEquiv e q hq.1)
          ((actualNativeChartAtPointEquiv e q hq.1).symm u)
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
end Patch

section ActualX
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "XX" => ActualTwoCapAttachment x d G
local notation "WW" => GlobalBlowup d.disk

/-- Join the independent original GP02 mark prescriptions after their
literal registered overlap comparisons. No component or externally
chosen anchor remains. The conclusion is about the previously fixed
independent absolute class, not a new class derived from the patch data. -/
theorem actual_CT04_lift_matches_glued_original_GP02_marks
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    ∀ (B : Fin 3 → ActualMarkPatch XX)
      (cover : ∀ p : XX, ∃ j, p ∈ (B j).region),
      ActualMarkPatchOverlapCompatible B →
      (∀ (q : WW) (hq : (𝓡∂ 4).IsInteriorPoint q)
        (hqr : actualCT09WInX x d G q ∈ (B 0).region),
        (B 0).mark (actualCT09WInX x d G q) hqr =
          actualRetainedPositivePointMark x d G q hq) →
      (∀ q : WW, actualCT09WInX x d G q ∈ (B 0).region) →
      ∀ p : XX, integralAbsoluteToRelative 4 ({p}:Set XX)ᶜ
        (actual_CT04_original_ambient_absolute_lift x d G K) =
          gluedActualNativeMark B cover p := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  dsimp only
  intro B cov hc agree mem
  apply actual_CT04_lift_matches_all_original_X_marks x d G K D hz
    (gluedActualNativeMark B cov) (gluedActualNativeMark_coherent B cov hc)
  intro q hq
  exact (gluedActualNativeMark_eq_of_mem B cov hc 0 _ (mem q)).trans (agree q hq (mem q))
end ActualX

#print axioms gluedActualNativeMark_eq_of_mem
#print axioms gluedActualNativeMark_coherent
#print axioms actualPointToNativeZeroEquiv_readback
#print axioms actualMarkPatchOfChart
#print axioms actual_CT04_lift_matches_glued_original_GP02_marks
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualGP02MarkPatchGlue

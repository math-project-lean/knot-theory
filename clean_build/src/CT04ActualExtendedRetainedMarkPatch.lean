import CT04ActualOriginalAmbientSmoothMarkCoherence
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 90000
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualExtendedRetainedMarkPatch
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
open CT04ExactActualXChartPropagation CT04ActualGP02MarkPatchGlue
open CT04ActualOriginalAmbientSmoothMarks CT04ActualOriginalAmbientSmoothMarkCoherence
set_option linter.unusedSectionVars false

section Pull
variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] [T2Space Z]

/-- The same independent local class transported back through a physically
realized retained chart, independent of any absolute or capping class. -/
def pullNativePointMark (e : OpenPartialHomeomorph Y Z)
    (m : (z : Z) → integralLocalHomology 4 z) (p : Y) (hp : p ∈ e.source) :
    integralLocalHomology 4 p :=
  (integralLocalHomologyOpenPartialHomeomorphIso 4 e p hp).toLinearEquiv.symm (m (e p))

theorem pullNativePointMark_coordinate
    (e : OpenPartialHomeomorph Y Z) (f : OpenPartialHomeomorph Z E4)
    (m : (z : Z) → integralLocalHomology 4 z) (p : Y)
    (hp : p ∈ e.source) (hf : e p ∈ f.source) :
    actualMarkedChartFourCoordinate (e.trans f) p ⟨hp,hf⟩ (pullNativePointMark e m p hp) =
      actualMarkedChartFourCoordinate f (e p) hf (m (e p)) := by
  let E := integralLocalHomologyOpenPartialHomeomorphIso 4 e p hp
  let F := integralLocalHomologyOpenPartialHomeomorphIso 4 f (e p) hf
  let co := actualAmbientFourLocalNormalization (f (e p))
  let u := E.toLinearEquiv.symm (m (e p))
  have eq := integralLocalHomologyOpenPartialHomeomorphIso_trans 4 e f p hp hf
  change co ((integralLocalHomologyOpenPartialHomeomorphIso 4 (e.trans f) p
    ⟨hp,hf⟩).hom.hom u) = co (F.hom.hom (m (e p)))
  rw [eq]
  change co (F.hom.hom (E.toLinearEquiv u)) = _
  rw [LinearEquiv.apply_symm_apply]

/-- Pull an already realized native smooth marked family into the same
actual open piece; its chart coherence is inherited from the genuine
composed coordinate chart, not postulated for the gluing. -/
def actualMarkPatch_pullOpenChart (e : OpenPartialHomeomorph Y Z)
    (m : (z : Z) → integralLocalHomology 4 z)
    (hm : ∀ z, Nonempty (ActualIntegralMarkedChartNeighborhood m z)) :
    ActualMarkPatch Y where
  region := e.source
  region_open := e.open_source
  mark p hp := pullNativePointMark e m p hp
  native_local_marks p hp := by
    obtain ⟨N⟩ := hm (e p)
    let f := e.trans N.chart
    let U := e.source ∩ e ⁻¹' N.small
    have Uo : IsOpen U := e.isOpen_inter_preimage N.small_open
    have pe : p ∈ U := ⟨hp,N.p_small⟩
    have uf : U ⊆ f.source := fun _ h => ⟨h.1,N.small_in_chart h.2⟩
    obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp f.open_target (f p) (f.map_source (uf pe))
    have half : 0 < r/2 := by linarith
    let V := U ∩ (f.source ∩ f ⁻¹' ball (f p) (r/2))
    have Vo : IsOpen V := Uo.inter (f.isOpen_inter_preimage isOpen_ball)
    have pv : p ∈ V := ⟨pe,uf pe,mem_ball_self half⟩
    have B : closedBall (f p) (r/2) ⊆ f.target :=
      (Metric.closedBall_subset_ball (by linarith)).trans hin
    have sb : V ⊆ f.symm '' closedBall (f p) (r/2) := by
      intro q hq
      exact ⟨f q,ball_subset_closedBall hq.2.2,f.left_inv hq.2.1⟩
    refine ⟨⟨f,f p,r/2,B,V,Vo,pv,sb,(fun _ h => h.2.1),(fun _ h => h.1.1),?_⟩⟩
    intro q hq
    exact (pullNativePointMark_coordinate e N.chart m p hp
      (N.small_in_chart N.p_small)).trans
      ((N.actual_mark_readback (e q) hq.1.2).trans
        (pullNativePointMark_coordinate e N.chart m q hq.1.1
          (N.small_in_chart hq.1.2)).symm)
end Pull

section Actual
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "XX" => ActualTwoCapAttachment x d G
local notation "M" => capAttachmentOriginalPiece x d G
local notation "A" => Completion.Ambient d.disk
local notation "gg" => actualTwoCapOverlap x d G

private instance actualRetainedInhabited : Nonempty M :=
  ⟨capAttachmentOriginalPoint x d G (capAttachmentAnchor x d)⟩

/-- Original X retained open chart to the extended original ambient carrier
used in G, not to a differently completed surface. The right component is
exactly the actual quotient posting. -/
def actualOriginalRetainedProjectionOpenChart : OpenPartialHomeomorph XX A :=
  (((rightInclusion_isOpenEmbedding gg).toOpenPartialHomeomorph (rightInclusion gg)).symm.trans
    ((capAttachmentOriginalPiece x d G).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : M → A)))

theorem actualOriginalRetainedProjectionOpenChart_source :
    (actualOriginalRetainedProjectionOpenChart x d G).source = ambientRetainedOpen x d G := by
  rw [actualOriginalRetainedProjectionOpenChart,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ]
  rfl

theorem actualOriginalRetainedProjectionOpenChart_post (p : M) :
    actualOriginalRetainedProjectionOpenChart x d G (rightInclusion gg p) = p.val := by
  change (((rightInclusion_isOpenEmbedding gg).toOpenPartialHomeomorph (rightInclusion gg)).symm
    (rightInclusion gg p)).val = p.val
  rw [(rightInclusion_isOpenEmbedding gg).toOpenPartialHomeomorph_left_inv]

/-- The independent physical retained native H4 class comes from the
original G.ambientOrientation through the exact extended Ret posting. -/
def actualOriginalExtendedRetainedMarkPatch
    (R : E4 ≃L[ℝ] E4) (Rdet : R.toContinuousLinearMap.det = -1) :
    let := actualTwoCapAttachment_t2Space x d G
    ActualMarkPatch XX := by
  let := actualTwoCapAttachment_t2Space x d G
  let := G.ambientT2
  exact actualMarkPatch_pullOpenChart (actualOriginalRetainedProjectionOpenChart x d G)
    (actualOriginalAmbientIndependentSmoothMark x d G R)
    (actualOriginalAmbientIndependentSmoothMark_coherent x d G R Rdet)

theorem actualOriginalExtendedRetainedMarkPatch_region
    (R : E4 ≃L[ℝ] E4) (Rdet : R.toContinuousLinearMap.det = -1) :
    let := actualTwoCapAttachment_t2Space x d G
    (actualOriginalExtendedRetainedMarkPatch x d G R Rdet).region = ambientRetainedOpen x d G :=
  actualOriginalRetainedProjectionOpenChart_source x d G
end Actual

#print axioms pullNativePointMark_coordinate
#print axioms actualMarkPatch_pullOpenChart
#print axioms actualOriginalRetainedProjectionOpenChart_post
#print axioms actualOriginalExtendedRetainedMarkPatch_region
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualExtendedRetainedMarkPatch

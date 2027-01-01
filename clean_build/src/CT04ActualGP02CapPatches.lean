import CT04CanonicalActualSignedCollar
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualGP02CapPatches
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
open CT04ActualGP02MarkPatchGlue CT04CanonicalActualReflectedCollar
open CT04ActualPhysicalSamePrimal CT04OriginalAmbientAbsoluteLift

abbrev NativeCapUnitBall := ↥(ball (0:E4) 1)

private instance nativeCap_nonempty : Nonempty NativeCapUnitBall :=
  ⟨⟨0,mem_ball_self (by norm_num)⟩⟩

section Chart
variable {Y : Type} [TopologicalSpace Y]

/-- Actual cap posting, then the genuine Euclidean coordinate on its
global open image. No independently selected collar extension. -/
def actualUnitBallImageChart (f : NativeCapUnitBall → Y) (hf : IsOpenEmbedding f) :
    OpenPartialHomeomorph Y E4 :=
  ((hf.toOpenPartialHomeomorph f).symm.trans
    (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : NativeCapUnitBall → E4)))

theorem actualUnitBallImageChart_source (f : NativeCapUnitBall → Y) (hf : IsOpenEmbedding f) :
    (actualUnitBallImageChart f hf).source = range f := by
  rw [actualUnitBallImageChart,OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source,IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ]

theorem actualUnitBallImageChart_at_post (f : NativeCapUnitBall → Y) (hf : IsOpenEmbedding f)
    (p : NativeCapUnitBall) : actualUnitBallImageChart f hf (f p) = p.val := by
  change ((hf.toOpenPartialHomeomorph f).symm (f p)).val = p.val
  rw [hf.toOpenPartialHomeomorph_left_inv]
end Chart

section Actual
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "XX" => ActualTwoCapAttachment x d G
local notation "WW" => GlobalBlowup d.disk
local notation "gg" => actualTwoCapOverlap x d G

/-- true = original outgoing cap, false = original incoming cap. -/
def actualCapPosting (out : Bool) : NativeCapUnitBall → XX :=
  if out then (fun q => leftInclusion gg (Sum.inl q)) else (fun q => leftInclusion gg (Sum.inr q))

theorem actualCapPosting_open (out : Bool) : IsOpenEmbedding (actualCapPosting x d G out) := by
  cases out
  · exact (leftInclusion_isOpenEmbedding gg).comp IsOpenEmbedding.inr
  · exact (leftInclusion_isOpenEmbedding gg).comp IsOpenEmbedding.inl

def actualCapRawGlobalChart (out : Bool) : OpenPartialHomeomorph XX E4 :=
  actualUnitBallImageChart (actualCapPosting x d G out) (actualCapPosting_open x d G out)

variable (cal : Bool → E4 ≃L[ℝ] E4)

def actualCapCalibratedGlobalChart (out : Bool) : OpenPartialHomeomorph XX E4 :=
  (actualCapRawGlobalChart x d G out).trans (cal out).toHomeomorph.toOpenPartialHomeomorph

theorem actualCapCalibratedGlobalChart_source (out : Bool) :
    (actualCapCalibratedGlobalChart x d G cal out).source = range (actualCapPosting x d G out) := by
  rw [actualCapCalibratedGlobalChart,OpenPartialHomeomorph.trans_source]
  change (actualCapRawGlobalChart x d G out).source ∩ _ ⁻¹' univ = _
  rw [preimage_univ,inter_univ]
  exact actualUnitBallImageChart_source _ _

theorem actualCapCalibratedGlobalChart_at_post (out : Bool) (p : NativeCapUnitBall) :
    actualCapCalibratedGlobalChart x d G cal out (actualCapPosting x d G out p) =
      cal out p.val := by
  change cal out (actualCapRawGlobalChart x d G out (actualCapPosting x d G out p)) = _
  rw [actualCapRawGlobalChart,actualUnitBallImageChart_at_post]

/-- The exact recentering required by the checked reflected collar
transition, with the same registered cap posting. -/
theorem actualCapCalibratedGlobalChart_recenter (out : Bool) (a b : NativeCapUnitBall) :
    actualCapCalibratedGlobalChart x d G cal out (actualCapPosting x d G out b) -
      actualCapCalibratedGlobalChart x d G cal out (actualCapPosting x d G out a) =
    cal out (b.val-a.val) := by
  rw [actualCapCalibratedGlobalChart_at_post,actualCapCalibratedGlobalChart_at_post,map_sub]

/-- These are independent cap marks for supplied physical calibrations.
The outgoing reflection and incoming identity are checked separately.
The values are the fixed signed-cube generator under actual chart excision. -/
def actualGP02CapMarkPatch (out : Bool) :
    let := actualTwoCapAttachment_t2Space x d G
    ActualMarkPatch XX := by
  let := actualTwoCapAttachment_t2Space x d G
  exact actualMarkPatchOfChart (actualCapCalibratedGlobalChart x d G cal out)
    actualOriginalCubeFourLocalClass

theorem actualGP02CapMarkPatch_region (out : Bool) :
    let := actualTwoCapAttachment_t2Space x d G
    (actualGP02CapMarkPatch x d G cal out).region = range (actualCapPosting x d G out) :=
  actualCapCalibratedGlobalChart_source x d G cal out

theorem actualGP02CapPatches_disjoint :
    Disjoint (range (actualCapPosting x d G true)) (range (actualCapPosting x d G false)) := by
  apply Set.disjoint_left.mpr
  intro p ho hi
  obtain ⟨u,eu⟩ := ho
  obtain ⟨v,ev⟩ := hi
  have eq : leftInclusion gg (Sum.inl u) = leftInclusion gg (Sum.inr v) := eu.trans ev.symm
  have bad := (leftInclusion_isOpenEmbedding gg).injective eq
  cases bad

theorem actualGP02RetainedAndCaps_cover :
    ∀ p : XX, p ∈ ambientRetainedOpen x d G ∨
      p ∈ range (actualCapPosting x d G true) ∨ p ∈ range (actualCapPosting x d G false) := by
  intro p
  have hp : p ∈ ambientRetainedOpen x d G ∪ ambientCapsOpen x d G :=
    (actual_ambient_open_cover x d G).2.2.symm ▸ mem_univ p
  rcases hp with h|h
  · exact Or.inl h
  obtain ⟨b,rfl⟩ := h
  rcases b with b|b
  · exact Or.inr (Or.inl ⟨b,rfl⟩)
  · exact Or.inr (Or.inr ⟨b,rfl⟩)

theorem actual_GP02_core_in_retained (q : WW) :
    actualCT09WInX x d G q ∈ ambientRetainedOpen x d G :=
  (actual_CT01_retained_W_inclusion x d G q).property
end Actual


section FixedCalibratedActual
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "XX" => ActualTwoCapAttachment x d G
local notation "WW" => GlobalBlowup d.disk

/-- Native cap orientation is the original prescribed first-coordinate
reflection (outgoing) and identity (incoming), not an abstract sign. -/
def actualCanonicalGP02CapMarkPatch (out : Bool) :
    let := actualTwoCapAttachment_t2Space x d G
    ActualMarkPatch XX :=
  actualGP02CapMarkPatch x d G actualCollarCorrectionLinearEquiv out

theorem actualCanonicalGP02CapMarkPatch_region (out : Bool) :
    let := actualTwoCapAttachment_t2Space x d G
    (actualCanonicalGP02CapMarkPatch x d G out).region = range (actualCapPosting x d G out) :=
  actualGP02CapMarkPatch_region x d G actualCollarCorrectionLinearEquiv out

/-- Actual cap marks and retained patch use the actual fixed three-piece
cover, with no choice of exterior carrier or overlap point. -/
def actualOriginalGP02ThreePatches :
    let := actualTwoCapAttachment_t2Space x d G
    ActualMarkPatch XX → Fin 3 → ActualMarkPatch XX := fun R =>
  ![R,actualCanonicalGP02CapMarkPatch x d G true,actualCanonicalGP02CapMarkPatch x d G false]

theorem actualOriginalGP02ThreePatches_cover :
    let := actualTwoCapAttachment_t2Space x d G
    ∀ (R : ActualMarkPatch XX), R.region = ambientRetainedOpen x d G →
      ∀ p : XX, ∃ j, p ∈ (actualOriginalGP02ThreePatches x d G R j).region := by
  let := actualTwoCapAttachment_t2Space x d G
  dsimp only
  intro R he p
  rcases actualGP02RetainedAndCaps_cover x d G p with h|h|h
  · exact ⟨0,he.symm ▸ h⟩
  · exact ⟨1,(actualCanonicalGP02CapMarkPatch_region x d G true).symm ▸ h⟩
  · exact ⟨2,(actualCanonicalGP02CapMarkPatch_region x d G false).symm ▸ h⟩

/-- Only the two true registered cap overlaps are required: the two caps
are disjoint in the actual original quotient. -/
theorem actualOriginalGP02ThreePatches_compatible :
    let := actualTwoCapAttachment_t2Space x d G
    ∀ (R : ActualMarkPatch XX),
      (∀ (p : XX) (hr : p ∈ R.region)
        (ho : p ∈ (actualCanonicalGP02CapMarkPatch x d G true).region),
          R.mark p hr = (actualCanonicalGP02CapMarkPatch x d G true).mark p ho) →
      (∀ (p : XX) (hr : p ∈ R.region)
        (hi : p ∈ (actualCanonicalGP02CapMarkPatch x d G false).region),
          R.mark p hr = (actualCanonicalGP02CapMarkPatch x d G false).mark p hi) →
      ActualMarkPatchOverlapCompatible (actualOriginalGP02ThreePatches x d G R) := by
  let := actualTwoCapAttachment_t2Space x d G
  dsimp only
  intro R hout hin i j p hi hj
  have disj := Set.disjoint_left.mp (actualGP02CapPatches_disjoint x d G)
  have outh (h : p ∈ (actualCanonicalGP02CapMarkPatch x d G true).region) :
      p ∈ range (actualCapPosting x d G true) :=
    (actualCanonicalGP02CapMarkPatch_region x d G true) ▸ h
  have inh (h : p ∈ (actualCanonicalGP02CapMarkPatch x d G false).region) :
      p ∈ range (actualCapPosting x d G false) :=
    (actualCanonicalGP02CapMarkPatch_region x d G false) ▸ h
  fin_cases i <;> fin_cases j
  · rfl
  · exact hout p hi hj
  · exact hin p hi hj
  · exact (hout p hj hi).symm
  · rfl
  · exact False.elim (disj (outh hi) (inh hj))
  · exact (hin p hj hi).symm
  · exact False.elim (disj (outh hj) (inh hi))
  · rfl
end FixedCalibratedActual

#print axioms actualCanonicalGP02CapMarkPatch_region
#print axioms actualOriginalGP02ThreePatches_cover
#print axioms actualOriginalGP02ThreePatches_compatible
#print axioms actualUnitBallImageChart_source
#print axioms actualUnitBallImageChart_at_post
#print axioms actualCapPosting_open
#print axioms actualCapCalibratedGlobalChart_recenter
#print axioms actualGP02CapMarkPatch_region
#print axioms actualGP02CapPatches_disjoint
#print axioms actualGP02RetainedAndCaps_cover
#print axioms actual_GP02_core_in_retained
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualGP02CapPatches

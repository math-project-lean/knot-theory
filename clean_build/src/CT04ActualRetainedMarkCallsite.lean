import CT04ActualExtendedRetainedMarkPatch
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 90000
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualRetainedMarkCallsite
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
open CT04ActualOriginalAmbientSmoothMarks
set_option linter.unusedSectionVars false


open CT04ActualExtendedRetainedMarkPatch CT04ActualOriginalAmbientSmoothMarks
open CT01IntegralPhysicalChartCompatibility CT04ActualPhysicalSamePrimal

private theorem cast_actualNativeMark {Y : Type} [TopologicalSpace Y] [T1Space Y]
    (m : (p : Y) → integralLocalHomology 4 p) {p q : Y} (h : p = q) :
    castLocal 4 h (m p) = m q := by
  subst q
  simp [castLocal]

private theorem cast_actualNativeMark_injective {Y : Type} [TopologicalSpace Y] [T1Space Y]
    {p q : Y} (h : p = q) : Injective (castLocal 4 h) := by
  subst q
  intro a b e
  simpa [castLocal] using e

section Actual
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "XX" => ActualTwoCapAttachment x d G
local notation "WW" => GlobalBlowup d.disk
local notation "A" => Completion.Ambient d.disk
local notation "J" => AmbientBoundary d.disk
local notation "PP" => actualOriginalRetainedProjectionOpenChart x d G

theorem actual_original_posted_W_projection (w : WW) :
    let := actualAmbientTopology x d G
    PP (actualCT09WInX x d G w) = ambientCore d.disk w := by
  let := actualAmbientTopology x d G
  have hw : ambientCore d.disk w ∈ (capAttachmentOriginalPiece x d G : Set A) := by
    change (0 : ℝ) < (1 + capAttachmentWidth x d) + 1
    linarith [capAttachmentWidth_pos x d]
  let u : capAttachmentOriginalPiece x d G := ⟨ambientCore d.disk w,hw⟩
  have h := actualOriginalRetainedProjectionOpenChart_post x d G u
  exact h

theorem actual_original_posted_W_in_projection_source (w : WW) :
    let := actualAmbientTopology x d G
    actualCT09WInX x d G w ∈ (PP).source := by
  let := actualAmbientTopology x d G
  change (actual_CT01_retained_W_inclusion x d G w).val ∈ (PP).source
  rw [actualOriginalRetainedProjectionOpenChart_source]
  exact (actual_CT01_retained_W_inclusion x d G w).property

/-- This is only the pure actual W→Ret→X point transport. The supplied
point homology equality is read in the literal ambientCore germ; neither
an alternative W chart nor a second signed representative is used. -/
theorem actual_W_mark_eq_extended_retained_mark_of_original_core
    (R : E4 ≃L[ℝ] E4) (Rdet : R.toContinuousLinearMap.det = -1)
    (q : WW) (hq : (𝓡∂ 4).IsInteriorPoint q)
    (e : OpenPartialHomeomorph WW A) (qe : q ∈ e.source)
    (eh : EqOn e (ambientCore d.disk) e.source)
    (mark :
      let := G.ambientT2
      (integralLocalHomologyOpenPartialHomeomorphIso 4 e q qe).hom.hom
        (actualOriginalAmbientLocalFourClass d.disk q hq) =
          actualOriginalAmbientIndependentSmoothMark x d G R (e q)) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    (actualOriginalExtendedRetainedMarkPatch x d G R Rdet).mark (actualCT09WInX x d G q)
      (actual_original_posted_W_in_projection_source x d G q) =
    actualRetainedPositivePointMark x d G q hq := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  let := G.ambientT2
  let j := actualCT09WInX x d G
  let a := PP
  let S : Set WW := (J : Set WW)ᶜ
  have hS : IsOpen S :=
    ((𝓡∂ 4).isClosed_boundary (n := ∞) (M := WW) (by simp)).isOpen_compl
  have sq : q ∈ S :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint q).mp hq
  let ho : IsOpenEmbedding (fun w : S => j w.val) :=
    actual_CT04_retained_W_interior_openEmbedding x d G
  let b := pointGermOfOpenRestriction j S hS ho q
  have bj : EqOn b j b.source := fun z _ => rfl
  have qb : q ∈ b.source := sq
  have qa : b q ∈ a.source := actual_original_posted_W_in_projection_source x d G q
  let c := b.trans a
  have qc : q ∈ c.source := ⟨qb,qa⟩
  have eqC : EqOn c e (c.source ∩ e.source) := by
    intro w hw
    exact (actual_original_posted_W_projection x d G w).trans (eh hw.2).symm
  have byGerm := actualChart_localMap_germ_congr 4 c e q qc qe
    (c.source ∩ e.source) (c.open_source.inter e.open_source) ⟨qc,qe⟩
    inter_subset_left inter_subset_right eqC
  have byTrans := integralLocalHomologyOpenPartialHomeomorphIso_trans 4 b a q qb qa
  let mu := actualOriginalAmbientLocalFourClass d.disk q hq
  let m := actualOriginalAmbientIndependentSmoothMark x d G R
  let F := integralLocalHomologyOpenPartialHomeomorphIso 4 a (j q) qa
  let B := integralLocalHomologyOpenPartialHomeomorphIso 4 b q qb
  let C := integralLocalHomologyOpenPartialHomeomorphIso 4 c q qc
  have hm : C.hom.hom mu = m (c q) := by
    have t := LinearMap.congr_fun byGerm mu
    have u := cast_actualNativeMark m (eqC ⟨qc,qe⟩)
    exact (cast_actualNativeMark_injective (eqC ⟨qc,qe⟩)) (t.trans (mark.trans u.symm))
  have hb : B.hom.hom mu = actualRetainedPositivePointMark x d G q hq := by
    have hj : MapsTo j ({q}:Set WW)ᶜ ({b q}:Set XX)ᶜ := by
      intro z hz ze
      exact hz (actual_CT04_retained_W_injective x d G ze)
    exact LinearMap.congr_fun (actualPointMap_eq_germ 4 b j q qb bj hj) mu
  change F.toLinearEquiv.symm (m (a (j q))) = _
  apply F.toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply, ←hb]
  change m (c q) = F.hom.hom (B.hom.hom mu)
  exact hm.symm.trans (congrArg (fun e0 => e0.hom.hom mu) byTrans)

end Actual

#print axioms actual_original_posted_W_projection
#print axioms actual_W_mark_eq_extended_retained_mark_of_original_core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualRetainedMarkCallsite

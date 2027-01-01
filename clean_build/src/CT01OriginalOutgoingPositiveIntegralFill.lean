import CT01NativeFullFillFromGraphClass
import CT01OriginalNativeSeifertSignedArcs
import CT01ActualBoundaryReparam
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold
open scoped unitInterval ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalOutgoingPositiveIntegralFill
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryParameter SourceActualCapBoundaryTube
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01OriginalRetainedSignedSuppliers CT01OriginalClockPrismLocalization
open CT01OriginalSeifertTrimPush CT01OriginalSeifertIntegralBoundarySaturation
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup
open CT01ActualSeifertPositiveBoundaryFillReceiver


open CT01NativeFullFillFromGraphClass CT01ActualBouquetSignedCutLift
open CT01OriginalNativeSeifertSignedArcs CT01ActualBoundaryReparam

/-- The positive circle of the literal original compact Seifert carrier,
after its actual deformation retraction, is zero in integral singular H₁. -/
theorem originalBoundaryGraphClassZero (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    loopClassZ ((positiveLoop.map (actualFullSeifertBoundary x d).continuous).map
      (surfaceRho x.m (lt_of_lt_of_le (by decide : 0<(2:ℕ)) x.hm)).continuous) = 0 := by
  classical
  let hm : 0<x.m := lt_of_lt_of_le (by decide : 0<(2:ℕ)) x.hm
  let u : Fin 2 → unitInterval := fun _ => ⟨(1:ℝ)/2, by constructor <;> norm_num⟩
  have hu (e : Fin 2) : 0<(u e:ℝ) ∧ (u e:ℝ)<1 := by change 0<(1:ℝ)/2 ∧ (1:ℝ)/2<1; norm_num
  let D := fun e : Fin 2 => Classical.choice (original_actual_native_boundary_signed_arcs x.m hm e (u e) (hu e))
  obtain ⟨g,hg⟩ := original_boundary_factors_through_actual_native_circle x d
  have eq : (surfaceRho x.m hm).comp (actualFullSeifertBoundary x d) =
      (actualBoundaryGraph x.m hm).comp g := by
    apply ContinuousMap.ext
    intro z
    exact (congrArg (surfaceRho x.m hm) (hg z)).symm
  have H := actualGraphLoopZero_of_reparam_signed_arcs g (actualBoundaryGraph x.m hm) positiveLoop u hu D
  rw [←eq] at H
  exact H

/-- Actual positive integral fill on the original compact Seifert surface,
with the original generator, no auxiliary witness assumption and no ambient fill. -/
theorem originalFullPositiveIntegralFill (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    ∃ c : (chains (sourceCapSurface x).core.carrier).X 2,
      (chains (sourceCapSurface x).core.carrier).d 2 1 c =
        (push (actualFullSeifertBoundary x d)).f 1 originalPositiveCircleChain :=
  fullFillOfActualGraphLoopZero x d (originalBoundaryGraphClassZero x d)

/-- At each actual positive small attachment depth below the native collar
width, the literal positive outgoing generator bounds in the original trim. -/
theorem originalOutgoingTrimPositiveIntegralFill (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Geometry d.disk) (t : capAttachmentTimeOpen x d) (ht : t.val < capCollarWidth x d) :
    ∃ O1 : (chains (outgoingParameterOpen x d)).X 2,
      (chains (outgoingParameterOpen x d)).d 2 1 O1 =
        (push (outgoingSeam x d G t)).f 1 originalPositiveCircleChain :=
  trimFillOfActualGraphLoopZero x d G t ht (originalBoundaryGraphClassZero x d)

/-- Exhibits a positive eligible physical clock, ruling out vacuous
quantification over a nonexistent small outgoing slice. -/
theorem existsOriginalOutgoingTrimPositiveIntegralFill (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Geometry d.disk) :
    ∃ t : capAttachmentTimeOpen x d, t.val < capCollarWidth x d ∧
      ∃ O1 : (chains (outgoingParameterOpen x d)).X 2,
        (chains (outgoingParameterOpen x d)).d 2 1 O1 =
          (push (outgoingSeam x d G t)).f 1 originalPositiveCircleChain := by
  let r := min (capAttachmentWidth x d) (capCollarWidth x d) / 2
  have hp : 0<r := div_pos (lt_min (capAttachmentWidth_pos x d) (capCollarWidth_pos x d)) (by norm_num)
  have ha : r<capAttachmentWidth x d := by
    unfold r
    linarith [min_le_left (capAttachmentWidth x d) (capCollarWidth x d),capAttachmentWidth_pos x d]
  have hb : r<capCollarWidth x d := by
    unfold r
    linarith [min_le_right (capAttachmentWidth x d) (capCollarWidth x d),capCollarWidth_pos x d]
  let t : capAttachmentTimeOpen x d := ⟨r,hp,ha⟩
  exact ⟨t,hb,originalOutgoingTrimPositiveIntegralFill x d G t hb⟩
#print axioms originalBoundaryGraphClassZero
#print axioms originalFullPositiveIntegralFill
#print axioms originalOutgoingTrimPositiveIntegralFill
#print axioms existsOriginalOutgoingTrimPositiveIntegralFill
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalOutgoingPositiveIntegralFill

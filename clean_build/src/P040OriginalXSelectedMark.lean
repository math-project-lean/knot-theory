import P040OriginalXSelectedCorrection
import P040NativeMarkPullback

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold CategoryTheory Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261027 NativeActualAmbientRelativeFourClass
open Geometry.GP01 Geometry.GP02 P040FourOrientation
open CT04ActualRetainedSmoothMarkWindows CT04ActualOriginalAmbientSmoothMarks
open CT04ActualOriginalAmbientSmoothMarkCoherence CT04CanonicalActualReflectedCollar
open CT04ActualGP02MarkPatchGlue CT04ActualGP02CapPatches CT04ActualOriginalXGP02Positive
open CT04ActualExtendedRetainedMarkPatch CT04ActualRegisteredCapMarkJoin
attribute [local instance] GP031045V2.quotientTopology
local notation "I4" => 𝓘(ℝ,E4)
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n raw).hausdorff

lemma selected_outgoing_nativeMark (q : capAttachmentBall x d)
    (selected : chartAt E4 (outgoingInclusion x d raw.completion q) =
      (chartAt E4 q).lift_openEmbedding (outgoingInclusion_open x d raw.completion)) :
    actualSmoothNativeFourMark fourReferenceReflection (originalXPhysicalTopForm x d n raw)
      (outgoingInclusion x d raw.completion q) =
      actualOriginalGP02PhysicalNativeMark x d raw.completion
        (outgoingInclusion x d raw.completion q) := by
  let p := outgoingInclusion x d raw.completion q
  let e := fourPointChart (originalXPhysicalTopForm x d n raw) p
  let c := actualCapCalibratedGlobalChart x d raw.completion actualCollarCorrectionLinearEquiv true
  have hc : p ∈ c.source := by
    rw [actualCapCalibratedGlobalChart_source]
    exact ⟨q,rfl⟩
  have hcor := selected_outgoing_correction x d n raw q selected
  have same : (e : XX → E4) =ᶠ[𝓝 p] c := by
    filter_upwards [(outgoingInclusion_open x d raw.completion).isOpen_range.mem_nhds
      (mem_range_self q)] with y hy
    obtain ⟨r,rfl⟩ := hy
    change (fourPointCorrection (originalXPhysicalTopForm x d n raw) p)
      (chartAt E4 p (outgoingInclusion x d raw.completion r)) = _
    rw [hcor,selected,OpenPartialHomeomorph.lift_openEmbedding_apply]
    have ht := actualCapCalibratedGlobalChart_at_post x d raw.completion actualCollarCorrectionLinearEquiv true r
    exact ht.symm
  have hg := gluedActualNativeMark_eq_of_mem
    (actualOriginalGP02PhysicalPatchFamily x d raw.completion)
    (actualOriginalGP02PhysicalPatchFamily_cover x d raw.completion)
    (actual_CT04_original_GP02_open_piece_marks_compatible x d raw.completion (GP031044Record.buildGP01 x d raw.completion))
    (1 : Fin 3) p hc
  change actualOriginalGP02PhysicalNativeMark x d raw.completion p =
    (actualNativeChartAtPointEquiv c p hc).symm actualOriginalCubeFourLocalClass at hg
  exact (nativeMark_eq_of_chart_germ e c p (fourPointChart_source _ _) hc same
    actualOriginalCubeFourLocalClass).trans hg.symm

lemma selected_incoming_nativeMark (q : incomingCapBall)
    (selected : chartAt E4 (incomingInclusion x d raw.completion q) =
      (chartAt E4 q).lift_openEmbedding (incomingInclusion_open x d raw.completion)) :
    actualSmoothNativeFourMark fourReferenceReflection (originalXPhysicalTopForm x d n raw)
      (incomingInclusion x d raw.completion q) =
      actualOriginalGP02PhysicalNativeMark x d raw.completion
        (incomingInclusion x d raw.completion q) := by
  let p := incomingInclusion x d raw.completion q
  let e := fourPointChart (originalXPhysicalTopForm x d n raw) p
  let c := actualCapCalibratedGlobalChart x d raw.completion actualCollarCorrectionLinearEquiv false
  have hc : p ∈ c.source := by
    rw [actualCapCalibratedGlobalChart_source]
    exact ⟨q,rfl⟩
  have hcor := selected_incoming_correction x d n raw q selected
  have same : (e : XX → E4) =ᶠ[𝓝 p] c := by
    filter_upwards [(incomingInclusion_open x d raw.completion).isOpen_range.mem_nhds
      (mem_range_self q)] with y hy
    obtain ⟨r,rfl⟩ := hy
    change (fourPointCorrection (originalXPhysicalTopForm x d n raw) p)
      (chartAt E4 p (incomingInclusion x d raw.completion r)) = _
    rw [hcor,selected,OpenPartialHomeomorph.lift_openEmbedding_apply]
    have ht := actualCapCalibratedGlobalChart_at_post x d raw.completion actualCollarCorrectionLinearEquiv false r
    exact ht.symm
  have hg := gluedActualNativeMark_eq_of_mem
    (actualOriginalGP02PhysicalPatchFamily x d raw.completion)
    (actualOriginalGP02PhysicalPatchFamily_cover x d raw.completion)
    (actual_CT04_original_GP02_open_piece_marks_compatible x d raw.completion (GP031044Record.buildGP01 x d raw.completion))
    (2 : Fin 3) p hc
  change actualOriginalGP02PhysicalNativeMark x d raw.completion p =
    (actualNativeChartAtPointEquiv c p hc).symm actualOriginalCubeFourLocalClass at hg
  exact (nativeMark_eq_of_chart_germ e c p (fourPointChart_source _ _) hc same
    actualOriginalCubeFourLocalClass).trans hg.symm

lemma selected_retained_nativeMark (q : capAttachmentOriginalPiece x d raw.completion) :
    letI := raw.completion.ambientCharts
    ∀ (selected : chartAt E4 (rightInclusion (actualTwoCapOverlap x d raw.completion) q) =
      (chartAt E4 q).lift_openEmbedding (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d raw.completion))),
    actualSmoothNativeFourMark fourReferenceReflection (originalXPhysicalTopForm x d n raw)
      (rightInclusion (actualTwoCapOverlap x d raw.completion) q) =
      actualOriginalGP02PhysicalNativeMark x d raw.completion
        (rightInclusion (actualTwoCapOverlap x d raw.completion) q) := by
  letI := raw.completion.ambientCharts
  letI := raw.completion.ambientManifold
  letI := raw.completion.ambientT2
  intro selected
  let p := rightInclusion (actualTwoCapOverlap x d raw.completion) q
  let e := fourPointChart (originalXPhysicalTopForm x d n raw) p
  let a := actualOriginalRetainedProjectionOpenChart x d raw.completion
  let f := fourPointChart raw.completion.ambientOrientation (a p)
  let c := a.trans f
  let m := actualOriginalAmbientIndependentSmoothMark x d raw.completion fourReferenceReflection
  have ha : p ∈ a.source := by
    rw [actualOriginalRetainedProjectionOpenChart_source]
    exact mem_range_self q
  have hf : a p ∈ f.source := fourPointChart_source _ _
  have hc : p ∈ c.source := ⟨ha,hf⟩
  have hcor := selected_retained_correction x d n raw q selected
  have same : (e : XX → E4) =ᶠ[𝓝 p] c := by
    filter_upwards [(rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d raw.completion)).isOpen_range.mem_nhds
      (mem_range_self q)] with y hy
    obtain ⟨r,rfl⟩ := hy
    change (fourPointCorrection (originalXPhysicalTopForm x d n raw) p)
      (chartAt E4 p (rightInclusion (actualTwoCapOverlap x d raw.completion) r)) =
        (fourPointCorrection raw.completion.ambientOrientation (a p))
          (chartAt E4 (a p) (a (rightInclusion (actualTwoCapOverlap x d raw.completion) r)))
    rw [hcor,selected,OpenPartialHomeomorph.lift_openEmbedding_apply]
    have ap : a p = q.val := actualOriginalRetainedProjectionOpenChart_post x d raw.completion q
    have ar : a (rightInclusion (actualTwoCapOverlap x d raw.completion) r) = r.val :=
      actualOriginalRetainedProjectionOpenChart_post x d raw.completion r
    rw [ap,ar]
    rfl
  have hg := gluedActualNativeMark_eq_of_mem
    (actualOriginalGP02PhysicalPatchFamily x d raw.completion)
    (actualOriginalGP02PhysicalPatchFamily_cover x d raw.completion)
    (actual_CT04_original_GP02_open_piece_marks_compatible x d raw.completion (GP031044Record.buildGP01 x d raw.completion))
    (0 : Fin 3) p ha
  change actualOriginalGP02PhysicalNativeMark x d raw.completion p =
    pullNativePointMark a m p ha at hg
  have hcomp := pullNativeMark_eq_composite a f m p ha hf actualOriginalCubeFourLocalClass rfl
  exact (nativeMark_eq_of_chart_germ e c p (fourPointChart_source _ _) hc same
    actualOriginalCubeFourLocalClass).trans (hg.trans hcomp).symm

#print axioms selected_outgoing_nativeMark
#print axioms selected_incoming_nativeMark
#print axioms selected_retained_nativeMark
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry

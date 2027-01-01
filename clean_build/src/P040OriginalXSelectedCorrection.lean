import P040SelectedPieceTangent
import P040NativeMarkGerm

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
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
open SourceActualIncomingUnknotCollar001
open SourceActualCapAttachment SourceActualIncomingAttachment001 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
open Geometry.GP01 Geometry.GP02 P040FourOrientation
open CT04ActualRetainedSmoothMarkWindows CT04ActualOriginalAmbientSmoothMarkCoherence
open CT04CanonicalActualReflectedCollar
attribute [local instance] GP031045V2.quotientTopology
local notation "I4" => 𝓘(ℝ,E4)
local notation "b4" => (fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i)

lemma transportedPositive_id (A : E4 [⋀^Fin 4]→L[ℝ] ℝ) (w : Fin 4 → E4) :
    transportedPositive (ContinuousLinearMap.id ℝ E4) A w ↔ 0 < A w := by
  constructor
  · rintro ⟨v,hv,h⟩
    have he : v = w := funext hv
    simpa only [he] using h
  · intro h
    exact ⟨w,fun _ => rfl,h⟩

lemma physicalVolume_basis (s : Bool) : physicalCalibratedVolume s b4 = if s then -1 else 1 := by
  have hu : physicalFourVolume b4 = 1 := by
    rw [physicalFourVolume_apply]
    have H : (fun i j : Fin 4 => (EuclideanSpace.basisFun (Fin 4) ℝ j).ofLp i) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      simp [Matrix.one_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
    rw [H,Matrix.det_one]
  cases s
  · change (1 : ℝ) * physicalFourVolume b4 = 1
    rw [hu]; norm_num
  · change (-1 : ℝ) * physicalFourVolume b4 = -1
    rw [hu]; norm_num

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n raw).hausdorff

lemma selected_outgoing_correction (q : capAttachmentBall x d)
    (selected : chartAt E4 (outgoingInclusion x d raw.completion q) =
      (chartAt E4 q).lift_openEmbedding (outgoingInclusion_open x d raw.completion)) :
    fourPointCorrection (originalXPhysicalTopForm x d n raw)
      (outgoingInclusion x d raw.completion q) = fourReferenceReflection := by
  have hs : ContMDiff I4 I4 ∞ (outgoingInclusion x d raw.completion) := by
    exact contMDiff_subtype_val.comp (outgoingPieceDiffeomorph x d raw.completion (actualGP01 x d n raw)).contMDiff
  have hd := selectedPiece_mfderiv (outgoingInclusion_open x d raw.completion) hs q selected
  have hray := (originalXPhysicalTopForm_positive x d n raw
    (outgoingInclusion x d raw.completion q) b4).trans
    (positiveQuotientFrame_piece x d raw.completion (actualGP01 x d n raw) (Sum.inl (Sum.inl q)) b4)
  change (0 < _ ↔ transportedPositive (mfderiv I4 I4 (outgoingInclusion x d raw.completion) q)
    (physicalCalibratedVolume true) b4) at hray
  rw [hd,transportedPositive_id,physicalVolume_basis] at hray
  have hn : ¬ 0 < actualSmoothFourCoefficient (originalXPhysicalTopForm x d n raw)
      (outgoingInclusion x d raw.completion q) (outgoingInclusion x d raw.completion q) := by
    rw [actualSmoothFourCoefficient_at_own_chart]
    exact fun h => (by norm_num : ¬(0:ℝ) < -1) (hray.mp h)
  exact if_neg hn

lemma selected_incoming_correction (q : incomingCapBall)
    (selected : chartAt E4 (incomingInclusion x d raw.completion q) =
      (chartAt E4 q).lift_openEmbedding (incomingInclusion_open x d raw.completion)) :
    fourPointCorrection (originalXPhysicalTopForm x d n raw)
      (incomingInclusion x d raw.completion q) = ContinuousLinearEquiv.refl ℝ E4 := by
  have hs : ContMDiff I4 I4 ∞ (incomingInclusion x d raw.completion) := by
    exact contMDiff_subtype_val.comp (incomingPieceDiffeomorph x d raw.completion (actualGP01 x d n raw)).contMDiff
  have hd := selectedPiece_mfderiv (incomingInclusion_open x d raw.completion) hs q selected
  have hray := (originalXPhysicalTopForm_positive x d n raw
    (incomingInclusion x d raw.completion q) b4).trans
    (positiveQuotientFrame_piece x d raw.completion (actualGP01 x d n raw) (Sum.inl (Sum.inr q)) b4)
  change (0 < _ ↔ transportedPositive (mfderiv I4 I4 (incomingInclusion x d raw.completion) q)
    (physicalCalibratedVolume false) b4) at hray
  rw [hd,transportedPositive_id,physicalVolume_basis] at hray
  have hp : 0 < actualSmoothFourCoefficient (originalXPhysicalTopForm x d n raw)
      (incomingInclusion x d raw.completion q) (incomingInclusion x d raw.completion q) := by
    rw [actualSmoothFourCoefficient_at_own_chart]
    exact hray.mpr (by norm_num)
  exact if_pos hp

lemma selected_retained_correction (q : capAttachmentOriginalPiece x d raw.completion) :
    letI := raw.completion.ambientCharts
    ∀ (selected : chartAt E4 (rightInclusion (actualTwoCapOverlap x d raw.completion) q) =
      (chartAt E4 q).lift_openEmbedding (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d raw.completion))),
    fourPointCorrection (originalXPhysicalTopForm x d n raw)
      (rightInclusion (actualTwoCapOverlap x d raw.completion) q) =
      @fourPointCorrection (Completion.Ambient d.disk) _ raw.completion.ambientCharts
        raw.completion.ambientOrientation q.val := by
  letI := raw.completion.ambientCharts
  letI := raw.completion.ambientManifold
  letI := raw.completion.ambientT2
  intro selected
  have hs : ContMDiff I4 I4 ∞ (rightInclusion (actualTwoCapOverlap x d raw.completion)) := by
    exact contMDiff_subtype_val.comp (originalPieceDiffeomorph x d raw.completion (actualGP01 x d n raw)).contMDiff
  have hd := selectedPiece_mfderiv (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d raw.completion)) hs q selected
  have hray := (originalXPhysicalTopForm_positive x d n raw
    (rightInclusion (actualTwoCapOverlap x d raw.completion) q) b4).trans
    (positiveQuotientFrame_piece x d raw.completion (actualGP01 x d n raw) (Sum.inr q) b4)
  change (0 < _ ↔ transportedPositive (mfderiv I4 I4 (rightInclusion (actualTwoCapOverlap x d raw.completion)) q)
    (raw.completion.ambientOrientation.topForm q.val) b4) at hray
  rw [hd,transportedPositive_id] at hray
  change (if 0 < actualSmoothFourCoefficient _ _ _ then _ else _) =
    (if 0 < actualSmoothFourCoefficient _ _ _ then _ else _)
  rw [actualSmoothFourCoefficient_at_own_chart,actualSmoothFourCoefficient_at_own_chart]
  exact if_congr hray rfl rfl

#print axioms selected_outgoing_correction
#print axioms selected_incoming_correction
#print axioms selected_retained_correction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry

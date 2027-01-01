import CT01SameAmbientClockSourceRetraction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01SameClockSignedSourceSeams
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceOriginalSurfaceSeamOrientation
open SourceOriginalSurfaceCollarFrame
open KnotHolonomy.Dots.Development.FlatCorrespondence

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.SameAmbientClockSourceRetraction
local notation "T" => capAttachmentTimeOpen x d
local notation "M" => SurfaceAngleTimeModel
local notation "I2" => 𝓡 2

private def ct01OutgoingRetainedAngleParam (p : ℝ × capAttachmentTimeOpen x d) : Completion.Surface d.disk :=
  originalOutgoingSurfaceAngleEnd d.disk (p.1,capAttachmentShift x d p.2)
private theorem ct01OutgoingRetainedAngle_positive (p : ℝ × capAttachmentTimeOpen x d) :
    letI := G.surfaceCharts
    0 < G.surfaceOrientation.topForm (ct01OutgoingRetainedAngleParam x d p)
      (fun i => mfderiv SurfaceAngleTimeModel (𝓡 2) (ct01OutgoingRetainedAngleParam x d) p
        (originalSurfaceTimeAngularFrame i)) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let j : ℝ × capAttachmentTimeOpen x d → ℝ × Completion.PositiveTime := Prod.map id (capAttachmentShift x d)
  have hj : ContMDiff SurfaceAngleTimeModel SurfaceAngleTimeModel ∞ j :=
    contMDiff_id.prodMap (actualAttachmentShift_smooth x d)
  have hF : ContMDiff SurfaceAngleTimeModel (𝓡 2) ∞ (originalOutgoingSurfaceAngleEnd d.disk) :=
    (actualOpenSurfaceEnd_contMDiff G true).comp ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)
  have hd (v : ℝ × ℝ) : mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j p v = v := by
    change mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel (Prod.map id (capAttachmentShift x d)) p v = v
    rw [mfderiv_prodMap mdifferentiableAt_id ((actualAttachmentShift_smooth x d p.2).mdifferentiableAt (by simp)),mfderiv_id]
    change (v.1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (capAttachmentShift x d) p.2 v.2) = v
    rw [actualAttachmentShift_mfderiv]; rfl
  have h (v : ℝ × ℝ) : mfderiv SurfaceAngleTimeModel (𝓡 2) (ct01OutgoingRetainedAngleParam x d) p v =
      mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleEnd d.disk) (j p) v := by
    change mfderiv _ _ (originalOutgoingSurfaceAngleEnd d.disk ∘ j) p v = _
    rw [mfderiv_comp p ((hF _).mdifferentiableAt (by simp)) ((hj p).mdifferentiableAt (by simp))]
    change (mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleEnd d.disk) (j p)) (mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j p v) = _
    rw [hd]
  simp_rw [h]
  exact originalOutgoingSurfaceAngleEnd_orientation d.disk G (j p)

def ct01SourceRawRetainedOutward : Fin 2 → ℝ × ℝ := ![(0,1),(1,0)]
def ct01SourceRawCapOutward : Fin 2 → ℝ × ℝ := ![(0,-1),(1,0)]

private theorem ct01SourceIncomingNativeFrame_neg_angle :
    Geometry.GG01.IncomingSign.originalSurfaceTimeAngularFrame =
      Function.update ct01SourceRawRetainedOutward 1 (-(ct01SourceRawRetainedOutward 1)) := by
  funext i
  fin_cases i <;> norm_num [Geometry.GG01.IncomingSign.originalSurfaceTimeAngularFrame,
    ct01SourceRawRetainedOutward]

private theorem ct01SourceCapFrame_neg_clock :
    ct01SourceRawCapOutward =
      Function.update ct01SourceRawRetainedOutward 0 (-(ct01SourceRawRetainedOutward 0)) := by
  funext i
  fin_cases i <;> norm_num [ct01SourceRawCapOutward,ct01SourceRawRetainedOutward]

private theorem ct01Source_eval_negative_slot (A : (ℝ×ℝ) [⋀^Fin 2]→L[ℝ] ℝ) (i : Fin 2) :
    A (Function.update ct01SourceRawRetainedOutward i (-ct01SourceRawRetainedOutward i)) =
      -A ct01SourceRawRetainedOutward := by
  have h := A.toAlternatingMap.map_update_neg ct01SourceRawRetainedOutward i
    (ct01SourceRawRetainedOutward i)
  change A (Function.update ct01SourceRawRetainedOutward i (-ct01SourceRawRetainedOutward i)) =
    -A (Function.update ct01SourceRawRetainedOutward i (ct01SourceRawRetainedOutward i)) at h
  rwa [Function.update_eq_self] at h

/-- On the actual open retained surface, using the SAME increasing raw
angle on both physical seams, outward-first gives incoming −, outgoing +.
The opposite clock normal, outward from the cap, reverses both signs.
The two native positive frame definitions are compared explicitly. -/
theorem actual_CT01_sameClock_source_outward_signs (p : ℝ × T) :
    letI := G.surfaceCharts
    let i := incomingRetainedAngleParam x d G
    let o := ct01OutgoingRetainedAngleParam x d
    let I : (ℝ×ℝ) [⋀^Fin 2]→L[ℝ] ℝ := (G.surfaceOrientation.topForm (i p)).compContinuousLinearMap (mfderiv M I2 i p)
    let O : (ℝ×ℝ) [⋀^Fin 2]→L[ℝ] ℝ := (G.surfaceOrientation.topForm (o p)).compContinuousLinearMap (mfderiv M I2 o p)
    I ct01SourceRawRetainedOutward < 0 ∧ 0 < O ct01SourceRawRetainedOutward ∧
      0 < I ct01SourceRawCapOutward ∧ O ct01SourceRawCapOutward < 0 := by
  let := G.surfaceCharts
  let i := incomingRetainedAngleParam x d G
  let o := ct01OutgoingRetainedAngleParam x d
  let I : (ℝ×ℝ) [⋀^Fin 2]→L[ℝ] ℝ := (G.surfaceOrientation.topForm (i p)).compContinuousLinearMap (mfderiv M I2 i p)
  let O : (ℝ×ℝ) [⋀^Fin 2]→L[ℝ] ℝ := (G.surfaceOrientation.topForm (o p)).compContinuousLinearMap (mfderiv M I2 o p)
  have hi : 0 < I Geometry.GG01.IncomingSign.originalSurfaceTimeAngularFrame :=
    incomingRetainedAngle_positive x d G p
  rw [ct01SourceIncomingNativeFrame_neg_angle,ct01Source_eval_negative_slot] at hi
  have hi' := neg_pos.mp hi
  have ho : 0 < O ct01SourceRawRetainedOutward := ct01OutgoingRetainedAngle_positive x d G p
  have ci : 0 < I ct01SourceRawCapOutward := by
    rw [ct01SourceCapFrame_neg_clock,ct01Source_eval_negative_slot]
    exact hi
  have co : O ct01SourceRawCapOutward < 0 := by
    rw [ct01SourceCapFrame_neg_clock,ct01Source_eval_negative_slot]
    exact neg_lt_zero.mpr ho
  exact ⟨hi',ho,ci,co⟩


/-- The actual retained maps used in the sign table post to exactly the
sections of the two same-clock retractions. Their physical representatives
are unchanged, on both literal source/cap inclusions. -/
theorem actual_CT01_sameClock_signBases_commute (a : ℝ) (t : T) :
    surfaceMap d.disk (incomingRetainedAngleParam x d G (a,t)) =
      (incomingAttachmentOriginalPoint x d G (unknotRepresentative (Circle.exp a),t)).val ∧
    surfaceMap d.disk (ct01OutgoingRetainedAngleParam x d (a,t)) =
      (capAttachmentOriginalPoint x d G (d.representative (Circle.exp a),t)).val ∧
    (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerCover.actual_CT01_incoming_sigma_intersection
      x d G (Circle.exp a,t)).val.val = rightInclusion (actualTwoCapOverlap x d G)
      (incomingAttachmentOriginalPoint x d G (unknotRepresentative (Circle.exp a),t)) ∧
    (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03.OriginalEulerCover.actual_CT01_outgoing_sigma_intersection
      x d G (Circle.exp a,t)).val.val = rightInclusion (actualTwoCapOverlap x d G)
      (capAttachmentOriginalPoint x d G (d.representative (Circle.exp a),t)) := by
  have incoming := congrArg Subtype.val (incomingRetainedSeam_raw x d G (Circle.exp a,t))
  have outgoing : surfaceMap d.disk (ct01OutgoingRetainedAngleParam x d (a,t)) =
      (capAttachmentOriginalPoint x d G (d.representative (Circle.exp a),t)).val := by
    change surfaceMap d.disk (actualOpenSurfaceEnd d.disk true (Circle.exp a,capAttachmentShift x d t)) = _
    rw [actualOpenSurfaceEnd_ambient]
    rfl
  obtain ⟨_,_,hi,ho⟩ := actual_CT01_source_overlap_retracts_at_same_ambient_cut x d G t
  exact ⟨incoming,outgoing,(hi (Circle.exp a)).trans (actualTwoCapAttachment_incoming_identification x d G _),
    (ho (Circle.exp a)).trans (actualTwoCapAttachment_outgoing_identification x d G _)⟩

#print axioms actual_CT01_sameClock_source_outward_signs
#print axioms actual_CT01_sameClock_signBases_commute
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01SameClockSignedSourceSeams

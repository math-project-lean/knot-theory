import CT01OriginalSignedCT08SameCutCycle
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingNativeRetSign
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
def outgoingRetainedAngleParam (p : ℝ × capAttachmentTimeOpen x d) : Completion.Surface d.disk :=
  originalOutgoingSurfaceAngleEnd d.disk (p.1,capAttachmentShift x d p.2)
theorem outgoingRetainedAngle_positive (p : ℝ × capAttachmentTimeOpen x d) :
    letI := G.surfaceCharts
    0 < G.surfaceOrientation.topForm (outgoingRetainedAngleParam x d p)
      (fun i => mfderiv SurfaceAngleTimeModel (𝓡 2) (outgoingRetainedAngleParam x d) p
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
  have h (v : ℝ × ℝ) : mfderiv SurfaceAngleTimeModel (𝓡 2) (outgoingRetainedAngleParam x d) p v =
      mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleEnd d.disk) (j p) v := by
    change mfderiv _ _ (originalOutgoingSurfaceAngleEnd d.disk ∘ j) p v = _
    rw [mfderiv_comp p ((hF _).mdifferentiableAt (by simp)) ((hj p).mdifferentiableAt (by simp))]
    change (mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleEnd d.disk) (j p)) (mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j p v) = _
    rw [hd]
  simp_rw [h]
  exact originalOutgoingSurfaceAngleEnd_orientation d.disk G (j p)
#print axioms outgoingRetainedAngle_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingNativeRetSign

import CT01ActualOutgoingNativeRetSign
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingRetRay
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
open GP031058 CT01ActualOutgoingNativeRetSign CT01CurrentOutgoingPhysicalProductCollar
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
local notation "T" => capAttachmentTimeOpen x d
local notation "J" => SurfaceAngleTimeModel
local notation "I2" => 𝓡 2

def actualOutgoingRetainedAngle (p : ℝ × T) : originalSurfacePortion x d G :=
  ⟨outgoingRetainedAngleParam x d p,by
    change Completion.surfaceMap d.disk _ ∈ (capAttachmentOriginalPiece x d G : Set _)
    change surfaceMap d.disk (actualOpenSurfaceEnd d.disk true (Circle.exp p.1,capAttachmentShift x d p.2)) ∈
      (capAttachmentOriginalPiece x d G : Set _)
    rw [actualOpenSurfaceEnd_ambient]
    exact (capAttachmentOriginalPoint x d G (d.representative (Circle.exp p.1),p.2)).property⟩

theorem actualOutgoingRetainedAngle_post (p : ℝ × T) :
    retainedInDivisor x d G (actualOutgoingRetainedAngle x d G p) =
      ct01CurrentOutgoingPhysicalProduct x d G (Circle.exp p.1,p.2) := by
  symm
  apply Subtype.ext
  change leftInclusion _ (Sum.inl (pushedOutgoing x d _).val) =
    rightInclusion _ (originalSurfacePointInPiece _ _ _ _)
  have hr : originalSurfacePointInPiece x d G (actualOutgoingRetainedAngle x d G p) =
      capAttachmentOriginalPoint x d G (d.representative (Circle.exp p.1),p.2) :=
    Subtype.ext (actualOpenSurfaceEnd_ambient d.disk true _)
  change leftInclusion _ (Sum.inl (pushedOutgoing x d
    (physicalOutgoingOverlapParam x d G (Circle.exp p.1,p.2)).val).val) =
    rightInclusion _ (originalSurfacePointInPiece x d G (actualOutgoingRetainedAngle x d G p))
  rw [left_right_eq_iff,physicalOutgoingOverlapParam_point,hr]
  let v : actualTwoCapParameters x d := .inl (d.representative (Circle.exp p.1),p.2)
  exact ⟨(actualTwoCapOverlap_source x d G ▸ mem_range_self v),actualTwoCapOverlap_on x d G v⟩

theorem actualOutgoingRetainedAngle_smooth :
    letI := G.surfaceCharts
    ContMDiff J I2 ∞ (actualOutgoingRetainedAngle x d G) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact (actualOpenSurfaceEnd_contMDiff G true).comp
    ((contMDiff_circleExp.comp contMDiff_fst).prodMk ((actualAttachmentShift_smooth x d).comp contMDiff_snd))

theorem actualOutgoingRetainedAngle_derivative (p : ℝ × T) (v : ℝ × ℝ) :
    letI := G.surfaceCharts
    mfderiv J I2 (actualOutgoingRetainedAngle x d G) p v =
      mfderiv J I2 (outgoingRetainedAngleParam x d) p v := by
  let := G.surfaceCharts; let := G.surfaceManifold
  change _ = mfderiv J I2 (Subtype.val ∘ actualOutgoingRetainedAngle x d G) p v
  rw [mfderiv_comp p ((contMDiff_subtype_val (n:=∞) _).mdifferentiableAt (by simp))
    ((actualOutgoingRetainedAngle_smooth x d G _).mdifferentiableAt (by simp)),openModelInclusion_mfderiv_eq_id]
  rfl

def actualOutgoingRetainedSigmaFrame (p : ℝ × T) : SigmaFrame :=
  letI := G.surfaceCharts
  letI := originalSigmaChartedSpace x d G
  let r := actualOutgoingRetainedAngle x d G p
  fun i => mfderiv I2 I2 (retainedInDivisor x d G) r
    (mfderiv J I2 (actualOutgoingRetainedAngle x d G) p (originalSurfaceTimeAngularFrame i))

theorem actualOutgoingRetainedSigmaFrame_ray (p : ℝ × T) :
    retNativeRay x d G (actualOutgoingRetainedAngle x d G p)
      (actualOutgoingRetainedSigmaFrame x d G p) := by
  let := G.surfaceCharts
  let v : SigmaFrame := fun i => mfderiv J I2 (actualOutgoingRetainedAngle x d G) p
    (originalSurfaceTimeAngularFrame i)
  refine ⟨v,fun _ => rfl,?_⟩
  change 0 < G.surfaceOrientation.topForm (outgoingRetainedAngleParam x d p) v
  simp_rw [v, actualOutgoingRetainedAngle_derivative]
  exact outgoingRetainedAngle_positive x d G p
#print axioms actualOutgoingRetainedAngle_post
#print axioms actualOutgoingRetainedAngle_smooth
#print axioms actualOutgoingRetainedAngle_derivative
#print axioms actualOutgoingRetainedSigmaFrame_ray
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingRetRay

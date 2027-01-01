import CT01ActualOutgoingPostedFrame
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingCapPolarFrame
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


open SourceActualCapAttachment

open KnotHolonomy.Geometry.SurfaceLocalGeometry
open Manifold
open scoped Manifold ContDiff
local notation "IP" => 𝓘(ℝ,Plane)

local notation "I4" => 𝓘(ℝ,V4)

local notation "I2" => 𝓡 2

local notation "T" => capAttachmentTimeOpen x d
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031058 CT01ActualOutgoingNativeRetSign CT01ActualOutgoingRetRay CT01ActualOutgoingPostedFrame
open SourceOriginalSurfaceCollarFrame
local notation "J" => SurfaceAngleTimeModel
local notation "V2" => EuclideanSpace ℝ (Fin 2)

theorem physicalOutgoingOverlapParam_smooth :
    ContMDiff Completion.surfaceEndModel boundaryModel ∞ (physicalOutgoingOverlapParam x d G) := by
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  intro q
  apply outgoingSmoothRecognition x d Completion.surfaceEndModel (fun u=>(physicalOutgoingOverlapParam x d G u).val) q
    (continuous_subtype_val.comp (physicalOutgoingOverlapParam_cont x d G)).continuousAt
  have eq : (fun u=>(sourceCap x d).map (physicalOutgoingOverlapParam x d G u).val.val) =
      (fun u : Circle × T=>(capAttachmentCapPoint x d (d.representative u.1,u.2)).val) :=
    funext (fun u=>congrArg Subtype.val (physicalOutgoingOverlapParam_point x d G u))
  rw [eq]
  exact ((contMDiff_subtype_val.comp (actualOutgoingCapPoint_smooth x d)).comp
    ((d.representative.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) q
def literalOuterAngleCap (p : ℝ × T) : outgoingParameterOpen x d :=
  (physicalOutgoingOverlapParam x d G (Circle.exp p.1,p.2)).val

theorem literalOuterAngleCap_smooth : ContMDiff J boundaryModel ∞ (literalOuterAngleCap x d G) :=
  (contMDiff_subtype_val.comp (physicalOutgoingOverlapParam_smooth x d G)).comp
    ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)

theorem literalOuterAngleCap_post (p : ℝ × T) :
    pushedOutgoingToFull x d G (literalOuterAngleCap x d G p) = actualPostedOutgoingAngle x d G p := rfl

theorem literalOuterSigma_chain (P : GP01Data x d G) (p : ℝ × T) :
    letI := G.surfaceCharts; letI := originalSigmaChartedSpace x d G
    ∀ v : ℝ × ℝ,
    mfderiv boundaryModel I2 (pushedOutgoingToFull x d G) (literalOuterAngleCap x d G p) (mfderiv J boundaryModel (literalOuterAngleCap x d G) p v) =
    mfderiv I2 I2 (retainedInDivisor x d G) (actualOutgoingRetainedAngle x d G p) (mfderiv J I2 (actualOutgoingRetainedAngle x d G) p v) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  have he : pushedOutgoingToFull x d G ∘ literalOuterAngleCap x d G = retainedInDivisor x d G ∘ actualOutgoingRetainedAngle x d G :=
    funext (fun q => (literalOuterAngleCap_post x d G q).trans (actualOutgoingRetainedAngle_post x d G q).symm)
  have e : (mfderiv J I2 (pushedOutgoingToFull x d G ∘ literalOuterAngleCap x d G) p : (ℝ×ℝ) →L[ℝ] V2) = mfderiv J I2 (retainedInDivisor x d G ∘ actualOutgoingRetainedAngle x d G) p := by rw [he]
  rw [mfderiv_comp p ((outgoingInSigma_smooth x d G P _).mdifferentiableAt (by simp))
    ((literalOuterAngleCap_smooth x d G _).mdifferentiableAt (by simp)), mfderiv_comp p
    ((retainedInSigma_smooth x d G P _).mdifferentiableAt (by simp)) ((actualOutgoingRetainedAngle_smooth x d G _).mdifferentiableAt (by simp))] at e
  exact fun v => congrArg (fun L : (ℝ×ℝ) →L[ℝ] V2 => L v) e

theorem realAngleCylinder_preconnected : PreconnectedSpace (ℝ × capAttachmentTimeOpen x d) := by
  let : PreconnectedSpace (capAttachmentTimeOpen x d) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  infer_instance
theorem literalOuterAngleCap_bijective (P : GP01Data x d G) (p : ℝ × capAttachmentTimeOpen x d) :
    Bijective (mfderiv J boundaryModel (literalOuterAngleCap x d G) p) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  let := actualPieceChartedSpace x d G; let := actualOrdinaryIsManifold x d G P
  have onto : Surjective (mfderiv J I2 (outgoingRetainedAngleParam x d) p) := by
    apply ontoOfPositivePlaneFrame (W:=V2) (by simp) _ SourceOriginalSurfaceCollarFrame.originalSurfaceTimeAngularFrame (G.surfaceOrientation.topForm _).toAlternatingMap
    exact outgoingRetainedAngle_positive x d G p
  have rank : Module.finrank ℝ (ℝ×ℝ)=Module.finrank ℝ V2 := by simp
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(mfderiv J I2 (outgoingRetainedAngleParam x d) p).toLinearMap) rank).mpr onto
  let y := actualOutgoingRetainedAngle x d G p
  let j := (Subtype.val : OriginalSigma x d G → ActualTwoCapAttachment x d G)
  have hi' := originalSurfacePointInX_tangent_injective x d G P y
  change Injective (mfderiv I2 (𝓡 4) (j ∘ retainedInDivisor x d G) y) at hi'
  rw [mfderiv_comp y ((originalSigma_inclusion_smooth x d G P _).mdifferentiableAt (by simp))
    ((retainedInSigma_smooth x d G P _).mdifferentiableAt (by simp))] at hi'
  have ir : Injective (mfderiv I2 I2 (retainedInDivisor x d G) y) := fun a b h=>hi' (congrArg (mfderiv I2 (𝓡 4) j (retainedInDivisor x d G y)) h)
  have eq := literalOuterSigma_chain x d G P p
  have ic : Injective (mfderiv J boundaryModel (literalOuterAngleCap x d G) p) := by
    intro a b hab
    apply hi
    change mfderiv J I2 (outgoingRetainedAngleParam x d) p a = mfderiv J I2 (outgoingRetainedAngleParam x d) p b
    rw [←actualOutgoingRetainedAngle_derivative x d G p,←actualOutgoingRetainedAngle_derivative x d G p]
    apply ir
    rw [←eq,←eq,hab]
  exact ⟨ic,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(mfderiv J boundaryModel (literalOuterAngleCap x d G) p).toLinearMap) rank).mp ic⟩
#print axioms physicalOutgoingOverlapParam_smooth
#print axioms literalOuterAngleCap_post
#print axioms literalOuterSigma_chain
#print axioms literalOuterAngleCap_bijective
#print axioms realAngleCylinder_preconnected
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingCapPolarFrame

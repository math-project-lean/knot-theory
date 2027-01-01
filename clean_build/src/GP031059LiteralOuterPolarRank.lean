import GP031058LiteralOuterSigmaChain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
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

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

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
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)


local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
open KnotHolonomy.Geometry.SurfaceLocalGeometry
theorem literalOuterRetDifferential (p : ℝ × capAttachmentTimeOpen x d) (v : ℝ×ℝ) :
    letI := G.surfaceCharts
    mfderiv J I2 (literalOuterAngleRet x d G) p v = mfderiv J I2 (outgoingRetainedAngleParam x d) p v := by
  let := G.surfaceCharts; let := G.surfaceManifold
  change _ = mfderiv J I2 (Subtype.val ∘ literalOuterAngleRet x d G) p v
  rw [mfderiv_comp p ((contMDiff_subtype_val (n:=∞) _).mdifferentiableAt (by simp))
    ((literalOuterAngleRet_smooth x d G _).mdifferentiableAt (by simp)),openModelInclusion_mfderiv_eq_id]
  rfl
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
  let y := literalOuterAngleRet x d G p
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
    rw [←literalOuterRetDifferential x d G p,←literalOuterRetDifferential x d G p]
    apply ir
    rw [←eq,←eq,hab]
  exact ⟨ic,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(mfderiv J boundaryModel (literalOuterAngleCap x d G) p).toLinearMap) rank).mp ic⟩
#print axioms literalOuterAngleCap_bijective
#print axioms realAngleCylinder_preconnected
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059

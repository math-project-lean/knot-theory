import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03TrueOutgoingSmoothCollarPair
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03ActualSigmaEmbeddedRank
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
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
open Geometry.GP01 Geometry.GP02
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
def literalOuterAngleCap (p : ℝ × capAttachmentTimeOpen x d) : outgoingParameterOpen x d :=
  (physicalOutgoingOverlapParam x d G (Circle.exp p.1,p.2)).val
def literalOuterAngleRet (p : ℝ × capAttachmentTimeOpen x d) : originalSurfacePortion x d G :=
  physicalOuterRet x d G (Circle.exp p.1,p.2)
theorem literalOuterAngleCap_smooth : ContMDiff J boundaryModel ∞ (literalOuterAngleCap x d G) :=
  (contMDiff_subtype_val.comp (physicalOutgoingOverlapParam_smooth x d G)).comp
    ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)
theorem literalOuterAngleRet_smooth :
    letI := G.surfaceCharts; ContMDiff J I2 ∞ (literalOuterAngleRet x d G) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  exact (physicalOuterRet_smooth x d G).comp ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)
theorem literalOuterSigma_chain (P : GP01Data x d G) (p : ℝ × capAttachmentTimeOpen x d) :
    letI := G.surfaceCharts; letI := originalSigmaChartedSpace x d G
    ∀ v : ℝ × ℝ,
    mfderiv boundaryModel I2 (pushedOutgoingToFull x d G) (literalOuterAngleCap x d G p) (mfderiv J boundaryModel (literalOuterAngleCap x d G) p v) =
    mfderiv I2 I2 (retainedInDivisor x d G) (literalOuterAngleRet x d G p) (mfderiv J I2 (literalOuterAngleRet x d G) p v) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := originalSigmaChartedSpace x d G; letI := originalSigmaIsManifold x d G P
  have he : pushedOutgoingToFull x d G ∘ literalOuterAngleCap x d G = retainedInDivisor x d G ∘ literalOuterAngleRet x d G :=
    funext (fun q => physicalOuter_exact x d G (Circle.exp q.1,q.2))
  have e : (mfderiv J I2 (pushedOutgoingToFull x d G ∘ literalOuterAngleCap x d G) p : (ℝ×ℝ) →L[ℝ] V2) = mfderiv J I2 (retainedInDivisor x d G ∘ literalOuterAngleRet x d G) p := by rw [he]
  rw [mfderiv_comp p ((outgoingInSigma_smooth x d G P _).mdifferentiableAt (by simp))
    ((literalOuterAngleCap_smooth x d G _).mdifferentiableAt (by simp)), mfderiv_comp p
    ((retainedInSigma_smooth x d G P _).mdifferentiableAt (by simp)) ((literalOuterAngleRet_smooth x d G _).mdifferentiableAt (by simp))] at e
  exact fun v => congrArg (fun L : (ℝ×ℝ) →L[ℝ] V2 => L v) e
#print axioms literalOuterSigma_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

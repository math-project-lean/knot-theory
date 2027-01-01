import GP031061OriginalThreeSurfacePatchesV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061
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

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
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
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4


abbrev inSigmaBranchImage := pieceImage (incomingDiskInDivisor_isOpenEmbedding x d G)
abbrev retSigmaBranchImage := pieceImage (retainedInDivisor_open x d G)
abbrev outSigmaBranchImage := pieceImage (pushedOutgoingToFull_isOpenEmbedding x d G)
def inSigmaBranchDiffeomorph (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    Diffeomorph I2 I2 physicalIncomingDisk (inSigmaBranchImage x d G) ∞ := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  let := actualPieceChartedSpace x d G
  let j := incomingDiskInDivisor x d G
  let H : physicalIncomingDisk ≃ₜ inSigmaBranchImage x d G := (incomingDiskInDivisor_isOpenEmbedding x d G).isEmbedding.toHomeomorph
  refine { H.toEquiv with
    contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp (incomingInSigma_smooth x d G P)
    contMDiff_invFun := ?_ }
  apply incomingSigmaAmbient_recognition x d G I2 P H.symm
  have eq : incomingDiskPointInX x d G ∘ H.symm = fun q : inSigmaBranchImage x d G => q.val.val :=
    funext (fun q => congrArg (fun s : inSigmaBranchImage x d G => s.val.val) (H.apply_symm_apply q))
  rw [eq]
  exact (originalSigma_inclusion_smooth x d G P).comp contMDiff_subtype_val
def retSigmaBranchDiffeomorph (P : GP01Data x d G) :
    letI := G.surfaceCharts; let := originalSigmaChartedSpace x d G
    Diffeomorph I2 I2 (originalSurfacePortion x d G) (retSigmaBranchImage x d G) ∞ := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  let := actualPieceChartedSpace x d G
  let H : originalSurfacePortion x d G ≃ₜ retSigmaBranchImage x d G := (retainedInDivisor_open x d G).isEmbedding.toHomeomorph
  refine { H.toEquiv with
    contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp (retainedInSigma_smooth x d G P)
    contMDiff_invFun := ?_ }
  intro q
  apply retainedSmoothRecognitionAt x d G I2 P H.symm q H.symm.continuous.continuousAt
  have eq : originalSurfacePointInX x d G ∘ H.symm = fun q : retSigmaBranchImage x d G => q.val.val :=
    funext (fun q => congrArg (fun s : retSigmaBranchImage x d G => s.val.val) (H.apply_symm_apply q))
  rw [eq]
  exact ((originalSigma_inclusion_smooth x d G P).comp contMDiff_subtype_val) q
def outSigmaBranchDiffeomorph (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    Diffeomorph boundaryModel I2 (outgoingParameterOpen x d) (outSigmaBranchImage x d G) ∞ := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  let := actualPieceChartedSpace x d G
  let H : outgoingParameterOpen x d ≃ₜ outSigmaBranchImage x d G := (pushedOutgoingToFull_isOpenEmbedding x d G).isEmbedding.toHomeomorph
  refine { H.toEquiv with
    contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp (outgoingInSigma_smooth x d G P)
    contMDiff_invFun := ?_ }
  apply outgoingOriginalXRecognition x d G I2 P H.symm H.symm.continuous
  have eq : (fun q => (pushedOutgoingToFull x d G (H.symm q)).val) = fun q : outSigmaBranchImage x d G => q.val.val :=
    funext (fun q => congrArg (fun s : outSigmaBranchImage x d G => s.val.val) (H.apply_symm_apply q))
  rw [eq]
  exact (originalSigma_inclusion_smooth x d G P).comp contMDiff_subtype_val
#print axioms inSigmaBranchDiffeomorph
#print axioms retSigmaBranchDiffeomorph
#print axioms outSigmaBranchDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061
